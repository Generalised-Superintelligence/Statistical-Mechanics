module

public import Continuum.PowerEnvelope

/-!
# Power savings for compression to a small subset
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
open Continuum.PowerEnvelope (moment)
namespace Continuum.SmallWindow

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

theorem cost (p : 0 < q) (X Γ : Window E) :
    Cost (kernel Γ X) q (moment Γ X q) :=
  RankBound.positive (SignedDuality.spec X Γ) ((data Γ X).powers _ p) le_rfl

theorem bound {T : ℝ} (p : 0 < q)
    (v : ∀ i, (data Γ X).level i ≤ T) :
    moment Γ X q ≤ T^(q/2)*moment Γ X (q/2) := by
  unfold moment
  rw [← tsum_mul_left]
  refine ((data Γ X).powers q p).tsum_le_tsum (fun i => ?_)
    (((data Γ X).powers _ (half_pos p)).mul_left _)
  have o := ((data Γ X).interval i).1
  calc
    _ = (data Γ X).level i^(q/2)*(data Γ X).level i^(q/2) := by
      rw [← Real.rpow_add_of_nonneg o (by positivity) (by positivity),add_halves]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow o (v i) (half_pos p).le)
      (Real.rpow_nonneg o _)

theorem uniform (D Γ : Window E) (p : q ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {X : Window E} {r t : ℝ}, X.region ⊆ D.region →
      1 ≤ r → volume.real X.region ≤ t →
      Cost (kernel (scale Γ r) X) q
        (A * (r^Module.finrank ℝ E)^2 * t^(q/2)) := by
  obtain ⟨M,z,h⟩ := PowerEnvelope.uniform D Γ (q := q/2) ⟨half_pos p.1,by linarith [p.2]⟩
  let B := volume.real Γ.region * unitMass E
  have b : 0 ≤ B := by unfold B unitMass; positivity
  refine ⟨B^(q/2)*M,by positivity,?_⟩
  intro X r t x a v
  have e : 0 ≤ t := measureReal_nonneg.trans v
  have i := zero_lt_one.trans_le a
  let n := r^Module.finrank ℝ E
  have l : 1 ≤ n := one_le_pow₀ a
  have o : 0 < n := zero_lt_one.trans_le l
  have j (u) : (data (scale Γ r) X).level u ≤ n * B * t := by
    refine (PowerEnvelope.maximum Γ X i u).trans ?_
    change n * _ * _ ≤ _
    rw [← mul_assoc, mul_assoc n _ (unitMass E)]
    exact mul_le_mul_of_nonneg_left v (mul_nonneg o.le b)
  refine RankBound.mono (cost p.1 _ _)
    ((bound p.1 j).trans ?_)
  rw [Real.mul_rpow (by positivity) e,Real.mul_rpow o.le b]
  have k : n ^ (q/2) ≤ n := Real.rpow_le_self_of_one_le l (by linarith [p.2])
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (by positivity)) (by positivity))
    (h x a) (PowerEnvelope.nonneg _ _ _) (by positivity)).trans_eq (by unfold n; ring)

theorem difference (D Γ : Window E) (p : q ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {X Y : Window E} {r t : ℝ}, X.region ⊆ D.region →
      Y.region ⊆ D.region → 1 ≤ r → volume.real (symmDiff X.region Y.region) ≤ t →
      Cost (kernel (scale Γ r) X - kernel (scale Γ r) Y) q
        (A * (r^Module.finrank ℝ E)^2 * t^(q/2)) := by
  obtain ⟨M,w,h⟩ := uniform D Γ p
  refine ⟨2*M,by positivity,?_⟩
  intro X Y r t x y a v
  have z : volume (symmDiff X.region Y.region) ≠ ∞ :=
    (((X.bounded.union Y.bounded).subset symmDiff_subset_union).measure_lt_top).ne
  have l := h (X := Band.diff X Y) (sdiff_subset.trans x) a ((measureReal_mono
    (fun _ i => mem_symmDiff.mpr (Or.inl i)) z).trans v)
  have j := h (X := Band.diff Y X) (sdiff_subset.trans y) a ((measureReal_mono
    (fun _ i => mem_symmDiff.mpr (Or.inr i)) z).trans v)
  rw [Band.subtract,two_mul,add_mul,add_mul]
  exact RankBound.sub l j

end Continuum.SmallWindow
