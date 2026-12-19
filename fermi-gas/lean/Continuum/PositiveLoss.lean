module

public import Continuum.FirstMoment
public import Continuum.ConvexSpectrum

/-!
# A lower bound on translation losses

A bounded set of positive volume loses at least a constant times
the translation distance at small scales. Iterating the translation
until the sets are disjoint suffices. Convexity is unnecessary here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Set Continuum.Dilation Continuum.SpectralBody Continuum.FirstMoment
namespace Continuum.PositiveLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Set E}

theorem multiples (fin : volume D < ⊤) (n : ℕ) (x : E) :
    loss volume D (n • x) ≤ n * loss volume D x := by
  induction n with
  | zero => simp [leave,loss]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (ConvexSpectrum.subadditive fin _ _).trans (add_le_add_left ih _)

theorem separation (D : Set E) {A : ℝ} (b : ∀ x ∈ D, ‖x‖ ≤ A) {x : E}
    (p : 2*A < ‖x‖) : loss volume D x = volume.real D := by
  have e : leave D x = D := by
    refine Set.Subset.antisymm sdiff_subset fun y z => ⟨z,fun q => ?_⟩
    change x+y ∈ D at q
    have t := norm_sub_le (x+y) y
    rw [add_sub_cancel_right] at t
    linarith only [t,b _ q,b _ z,p]
  rw [loss,e]

theorem coercive (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) :
    ∃ K, lower (angular D) K 1 := by
  have fin : volume D < ⊤ := bd.measure_lt_top
  have q : 0 < volume.real D := ENNReal.toReal_pos (op.measure_pos _ ne).ne' fin.ne
  obtain ⟨A,a,b⟩ := bd.exists_pos_norm_le
  refine ⟨(2*A+2)/volume.real D,by positivity,zero_lt_one,fun x u => ?_⟩
  rw [deficit_eq op.measurableSet fin]
  have w : 0 ≤ loss volume D x := measureReal_nonneg
  by_cases e : x = 0
  · rw [norm_eq_zero.mpr e]
    exact mul_nonneg (by positivity) w
  have p := norm_pos_iff.mpr e
  let n := ⌈(2*A+1)/‖x‖⌉₊
  have m : 2*A+1 ≤ n * ‖x‖ := (div_le_iff₀ p).mp (Nat.le_ceil _)
  have t : (n:ℝ)*‖x‖ ≤ 2*A+2 := by
    have y := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2*A+1)/‖x‖)).le p.le
    rw [add_mul,div_mul_cancel₀ _ p.ne',one_mul] at y
    unfold n
    linarith only [y,u]
  have v : 2*A < ‖n • x‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
    linarith only [m]
  have z := multiples fin n x
  rw [separation D b v] at z
  rw [div_mul_eq_mul_div,le_div_iff₀ q]
  refine (mul_le_mul_of_nonneg_left z p.le).trans ?_
  rw [← mul_assoc,mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_right t w

end Continuum.PositiveLoss
