module

public import Lattice.BadLimits

/-!
# Failure of the constant term at a fixed lattice phase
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
open Lattice.BadLimits (leading constantTerm corrected)
namespace Lattice.Failure

def occupied := Wrapped.block origin disk

def varianceTrace : Statistic :=
  SiteTrace.trace (sea (Wrapped.measurable origin BadDisk.opened.measurableSet)) variance

def entropyTrace (α : ℝ) : Statistic :=
  ColdEntropy.statistic origin BadDisk.opened.measurableSet α

theorem gap_pos : 0 < gap occupied := by
  have h : 0 < Complex.normSq (coeff (filled occupied) horizontal) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun e =>
      BadDisk.horizontal_nonzero (Complex.normSq_eq_zero.mp e)))
  exact div_pos h (by norm_num)

/-- The gap is explicit. A single pair of strictly increasing sequences
is chosen before the Rényi order. -/
def Separated (N M : ℕ → ℕ) (y : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (y ∘ N) atTop (𝓝 a) ∧
  (∃ b : ℝ, a + gap occupied ≤ b ∧ Tendsto (y ∘ M) atTop (𝓝 b)) ∧
  ¬ ∃ c : ℝ, Tendsto y atTop (𝓝 c)

theorem separated {N M : ℕ → ℕ} (hn : StrictMono N) (hm : StrictMono M)
    {y : ℕ → ℝ} {a : ℝ} (h : Split N M y a (gap occupied)) :
    Separated N M y a := ⟨h.1,h.2,h.no_limit hn hm gap_pos⟩

/-- Theorem 3. The disk has angular radius one. After division by the
side length and subtraction of the predicted logarithm, the two limits
are separated by at least the squared first horizontal Fourier
coefficient divided by twenty. -/
theorem theorem_three :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Smooth (region D) ∧ BadWindow.SmoothInfinite (region D) ∧
      ∃ N M : ℕ → ℕ, StrictMono N ∧ StrictMono M ∧ 0 < gap occupied ∧
      ∃ S : Finset (Patch (region D)), ∃ T : Finset (Patch (region disk)),
      ∃ A : Partition S, ∃ G : Partition T,
      Separated N M (corrected bd varianceTrace (leading A G)) (constantTerm A G origin) ∧
      ∀ α : ℝ, 0 < α →
        Separated N M (corrected bd (entropyTrace α) (weight α * leading A G))
          (weight α * constantTerm A G origin + ColdConstant.prediction A G α) := by
  obtain ⟨D,bd,op,conn,sm,si,N,M,hn,hm,h⟩ := BadUniversal.universal
  obtain ⟨S,⟨A⟩⟩ := Continuum.GraphVariance.chart
    (D:=ColdFrame.window op.measurableSet bd) sm
  obtain ⟨T,⟨G⟩⟩ := Continuum.GraphVariance.chart
    (D:=ColdFrame.window BadDisk.opened.measurableSet BadDisk.bounded) BadDisk.smooth
  refine ⟨D,bd,op,conn,sm,si,N,M,hn,hm,gap_pos,S,T,A,G,separated hn hm ?_,
    fun α p => separated hn hm ?_⟩
  · exact BadLimits.variance_split hn hm h A G op sm BadDisk.interior
      (by norm_num) BadDisk.opened BadDisk.bounded BadDisk.smooth
  exact BadLimits.entropy_split hn hm h A G op sm BadDisk.interior
    (by norm_num) BadDisk.opened BadDisk.bounded BadDisk.smooth p

#print axioms gap_pos
#print axioms theorem_three

end Lattice.Failure
