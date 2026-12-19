module

public import Lattice.BoxApprox

/-!
# Uniform bounds for the two cutoffs, the tilt and the probes
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
open Lattice.WaveAverage (int)
open Lattice.WaveMoments (mass size first second Mixed)
open Lattice.LevelCooling (tail tail_range)
open Lattice.FlowLogistic (p)
open Lattice.WaveThermal (Modulus step Profile)
open Lattice.WaveCone (Transverse near)
open scoped ContDiff
open Lattice.WaveDisjoint (residual envelope penalty)
open Lattice.WavePacket (On poly)
open scoped Pointwise
open Lattice.BoxSeries (block multiplier)
open Lattice.BoxSmooth (smooth wave cover)
open Lattice.PropagationSmooth (cube)
open Continuum.WavePrice (logWeight)
open Continuum.RealResolvent (price)
open Continuum.SquareFTC (unit)
open Lattice.TiltInputs (tag Separator Smoothed)
open Lattice.TiltProfile (Level logProfile)
open Lattice.WaveData (Cut Approx)
open Lattice.BoxProfiles (field)
open Lattice.BoxScreen (Gap screen width)
open Lattice.BoxQuiet (Stable Same)
open Lattice.BoxApprox (constant Rates make)
open Lattice.WaveData (scale)
open Lattice.WaveEdge (rowCost)
namespace Lattice.BoxMetrics

universe v
variable {d : Type v} [Fintype d] {S X Y Z : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H r n R : ℕ} {z A C : ℝ}
variable {u t : ℝ} {E : Finset (Grid d)}
variable {L : ℝ}

theorem count (d : Type v) [Fintype d] {x : ℝ} (hx : 0 ≤ x) :
    (17*x)^Fintype.card d ≤ constant d * x^Fintype.card d := by
  rw [mul_pow,BoxApprox.constant]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17) (by norm_num : (17:ℝ) ≤ 2048) _).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem separator (hr : 1 ≤ r) (gap : Gap X Y r) : Rates (screen hr gap).F r r 1 := by
  have a := BoxScreen.bounds hr
  exact BoxApprox.rates hr a.1 (by omega : 5*r ≤ 26*r) _ (by positivity)
    (by linarith [a.2.2]) (BoxProfiles.abs_unit (BoxScreen.range X r))

theorem edge_bound {A : ℝ} (p : 0 < A) (m : Rates F A A 1) (l : 0 ≤ L) :
    rowCost L F ≤ (constant d)^2*L/A := by
  have k := zero_le_one.trans (BoxApprox.large d)
  have u : size F ≤ constant d := by
    refine m.l1.trans_eq ?_
    field_simp
  have v : first F ≤ constant d/A := by
    refine m.first_le.trans_eq ?_
    field_simp
  have a : 0 ≤ first F := integral_nonneg (fun _ => by positivity)
  exact (mul_le_mul u (mul_le_mul_of_nonneg_left v l) (mul_nonneg l a) k).trans_eq (by ring)

theorem current {R H : ℝ} (hr : 0 < H) (h : H ≤ R) (a : 1 ≤ A) :
    constant d/H ≤ constant d * R^Fintype.card d * A/H^Fintype.card d/H := by
  have k := zero_le_one.trans (BoxApprox.large d)
  have := hr.trans_le h
  apply div_le_div_of_nonneg_right _ hr.le
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h _) k).trans
    (le_mul_of_one_le_right (by positivity) a)

structure Summary {q : Cut X Y} (f : Approx q w z) (R H p : ℝ) : Prop where
  tilt : Rates f.F R H p
  outer : Rates f.G R R 1
  radius : ∀ i ∈ f.H, ‖i‖ ≤ 29*R
  probes : ∀ G ∈ ({f.F,q.F,f.M,f.U,f.V} : Set (UnitAddTorus d → ℂ)),
    first G ≤ constant d * R^Fintype.card d * p/H^Fintype.card d/H

theorem summary (hr : 1 ≤ r) (gap : Gap X Y r) (hp : 0 < H) (h : H ≤ r) (p : r ≤ R)
    (e : Stable X Y Z H R E) (hz : -1 < z) (hu : u ∈ unit) (ht : t ∈ unit) :
    Summary (make hr gap hp h p e hz hu ht) R H (price z) := by
  have pp : 1 ≤ price z := by linarith [TiltResolve.pair hz]
  have c := zero_le_one.trans (BoxApprox.large d)
  have a : 1 ≤ R := hr.trans p
  have b : (0:ℝ) < H := by positivity
  have s : (H:ℝ) ≤ r := by exact_mod_cast h
  have l : (r:ℝ) ≤ R := by exact_mod_cast p
  have t' := BoxApprox.rates a hp (le_refl (26*R)) _ b (by linarith)
    (w:=logProfile X Y Z u t z) (A:=price z) (fun i =>
    (TiltProfile.level_bound (TiltProfile.level _ _ _ hu ht z) hz i).trans
      (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le pp)]))
  have all {n : ℕ} (hn : n ≤ 26*R) {w : Grid d → ℝ} (hw : ∀ i, w i ∈ unit) :=
    BoxApprox.rates a hp hn _ b (by linarith)
      (w:=w) (A:=price z) (fun i => (BoxProfiles.abs_unit hw i).trans pp)
  refine ⟨t',?_,BoxApprox.radius hr gap hp h p e hz hu ht,?_⟩
  · have q : (0:ℝ) < R := b.trans_le (s.trans l)
    exact BoxApprox.rates a a (by omega : 12*R ≤ 26*R) _ q (by linarith)
      (w:=fun _ => 1) (fun _ => by simp)
  · intro G hg
    simp only [mem_insert_iff,mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl
    · exact t'.first_le
    · refine (separator hr gap).first_le.trans ?_
      have pos := b.trans_le s
      have u : constant d * (r:ℝ)^Fintype.card d * 1/(r:ℝ)^Fintype.card d/r =
          constant d/r := by field_simp
      rw [u]
      exact (div_le_div_of_nonneg_left c b s).trans (current b (s.trans l) pp)
    · exact (all (by omega : 20*R ≤ 26*R) (BoxQuiet.good_unit X Y Z H)).first_le
    · exact (all (le_refl _) (BoxProfiles.tag_unit X)).first_le
    · exact (all (le_refl _) (BoxProfiles.tag_unit Y)).first_le

#print axioms summary

end Lattice.BoxMetrics
