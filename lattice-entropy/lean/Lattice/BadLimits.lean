module

public import Lattice.BadUniversal

/-!
# From sampling discrepancies to two limits of the logarithmically corrected trace
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical Pointwise
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.ShiftTrace (mean)
open Lattice.ColdComparison (model)
open Lattice.Sampling (volumeLoss)
open Lattice.BadDisk (horizontal horizontalSecond)
open Lattice.BadResidual (Available Periodic)
open Lattice.BadTranslate
open Lattice.ColdVariance (halfArea)
open Lattice.BadAlternation (osc Z X)
open Lattice.InsertionLimit (exhaust exhaust_eventually)
open Lattice.BadTwo (Scales)
open Lattice.Sampling (crossingDefect)
open Lattice.SamplingFloor (error)
open Lattice.LayerTransfer (variance)
open Lattice.BadLower (real_large)
open Lattice.LocalRule (Rule)
open Lattice.BadUniversal (Split gap discrepancy Universal Statistic)
open Lattice.BadDisk (disk origin)
namespace Lattice.BadLimits

variable {D Γ : Set X} {bd : Bornology.IsBounded D} {N M : ℕ → ℕ}
    (hn : StrictMono N) (hm : StrictMono M) (h : Universal bd N M)

def corrected (bd : Bornology.IsBounded D) (q : Statistic) (s : ℝ) (n : ℕ) :=
  q (sites bd (n:ℝ) 0) / (n:ℝ) - s * Real.log (n:ℝ)

theorem plane (q : Statistic) (n : ℕ) :
    q (sites bd (n:ℝ) 0) / (n:ℝ) =
      areaInv (Fin 2) (n:ℝ) * q (sites bd (n:ℝ) 0) := by
  rcases eq_or_ne n 0 with rfl|p
  · simp [areaInv]
  simp only [areaInv,Fintype.card_fin]
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast p
  field_simp

include hn hm h
theorem transfer {E : BadUniversal.Sea} (m : MeasurableSet E) {q : Statistic}
    (t : BadUniversal.Test m q) (s a : ℝ)
    (limit : Tendsto (fun L : ℝ => areaInv (Fin 2) L * mean q (sites bd L) -
      (s*Real.log L + a)) atTop (𝓝 0)) :
    Split N M (corrected bd q s) a (gap E) := by
  have z := (limit.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).add_const a
  have r : Tendsto (fun n => corrected bd q s n - discrepancy bd q n) atTop (𝓝 a) := by
    rw [zero_add] at z
    apply z.congr
    intro n
    simp only [Function.comp_apply,corrected,plane,discrepancy,error]
    ring
  simpa only [zero_add] using (h m t).add hn hm r

variable {S : Finset (Patch (region D))} {T : Finset (Patch (region Γ))}
    (A : Partition S) (G : Partition T) (op : IsOpen D) (sm : Smooth (region D))
    {b : X} {r : ℝ} (i : Momentum.Interior b Γ r) (p : 0 < r)
    (o : IsOpen Γ) (d : Bornology.IsBounded Γ) (g : Smooth (region Γ))

def leading (A : Partition S) (G : Partition T) : ℝ :=
  (1/Real.pi^2)*Continuum.CauchyPair.slope (halfArea A) (halfArea G)

def constantTerm (A : Partition S) (G : Partition T) (b : X) : ℝ :=
  VarianceArea.coefficient D (Wrapped.block b Γ) (halfArea A)
    (TubeSea.angularNormals (halfArea G))

include op sm i p d g

theorem variance_split :
    Split N M (corrected bd (SiteTrace.trace (sea (Wrapped.measurable b o.measurableSet))
      variance) (leading A G)) (constantTerm A G b) (gap (Wrapped.block b Γ)) := by
  apply transfer hn hm h (Wrapped.measurable b o.measurableSet) (Or.inl rfl)
  have t := ColdVariance.mean_limit A G op bd sm i p o d g
  simp_rw [ColdVariance.prediction_cycles] at t
  exact t

theorem entropy_split {α : ℝ} (ha : 0 < α) :
    Split N M (corrected bd (ColdEntropy.statistic b o.measurableSet α)
      (weight α * leading A G))
      (weight α * constantTerm A G b + ColdConstant.prediction A G α)
      (gap (Wrapped.block b Γ)) := by
  apply transfer hn hm h (Wrapped.measurable b o.measurableSet) (Or.inr ⟨α,ha,rfl⟩)
  apply (ColdEntropy.two_terms A G op bd sm i p o d g ha).congr
  intro L
  rw [ColdEntropy.prediction,ColdVariance.prediction_cycles]
  unfold constantTerm leading ColdEntropy.statistic
  ring

#print axioms variance_split
#print axioms entropy_split

end Lattice.BadLimits
