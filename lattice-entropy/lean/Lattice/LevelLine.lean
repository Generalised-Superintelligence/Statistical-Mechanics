module

public import Lattice.LevelLineBase
public import Lattice.LevelTaylor

/-!
# The shifted energy is uniformly affine to first order
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal
open Lattice.LevelBand
open scoped ENNReal RealInnerProductSpace
open Lattice.LevelDefs Continuum.ThresholdBand Continuum.ThresholdChart
open Continuum.SinhWindow (Surface)
open Lattice.LevelLineBase
namespace Lattice.LevelLine

variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ} {ε : ℝ}
  {H : E d × ℝ → E d × ℝ}
  {S : Continuum.SinhWindow.Surface (carrier (g ∘ Angular.wrap) ε) (EuclideanSpace ℝ d)}

theorem lines (hf : ContDiff ℝ ∞ (g ∘ Angular.wrap)) (h : Swap (g ∘ Angular.wrap) ε H)
    (e : ∀ x y, slope S y x = fderiv ℝ (g ∘ Angular.wrap) (H (x.val,0)).1 (Angular.turn y))
    {V : ℝ} (b : 2 ≤ V) (bound : ∀ x, (S.speed x)⁻¹ ≤ V) :
    ∃ K : ℝ, 2 ≤ K ∧ 2/ε ≤ K ∧
      (∀ y z, |g z - ThresholdVariance.shift g y z| ≤ K*‖y‖) ∧
      ∀ y x, Line K ‖y‖ (slope S y x) (S.speed x)⁻¹
        (jac H S.speed x) (ThresholdVariance.shift g y ∘ LevelDefs.point H x) := by
  obtain ⟨A,a,u⟩ := LevelBounds.uniform h hf.continuous
  obtain ⟨C,c,lip,taylor,n⟩ := LevelTaylor.estimates hf h.periodic
  have ep := h.positive
  have ap : 0 < A := by linarith
  have vp : 0 < V := by linarith
  have cp : 0 < C := by linarith
  have t₁ : 0 ≤ C*A := by positivity
  have t₂ : 0 ≤ A*A*V := by positivity
  have t₃ : 0 ≤ A*A*V*ε + V := by positivity
  have t₄ : 0 ≤ V/ε := by positivity
  have t₅ : 0 ≤ 2/ε := by positivity
  let K := C + C*A + A*A*V + (A*A*V*ε + V) + V/ε + 2/ε
  have ck : C ≤ K := by unfold K; linarith only [cp,t₁,t₂,t₃,t₄,t₅]
  have cap : C*A ≤ K := by unfold K; linarith only [cp,t₁,t₂,t₃,t₄,t₅]
  have q := jac_estimate h hf.continuous S.speed S.positive a b bound
    (fun x s hs => ⟨(u x s hs).2.1,(u x s hs).2.2.1⟩)
    (K:=K) (by unfold K; linarith only [cp,t₁,t₂,t₃,t₄,t₅]) (by unfold K; linarith only [cp,t₁,t₂,t₃,t₄,t₅]) (by unfold K; linarith only [cp,t₁,t₂,t₃,t₄,t₅])
  have shift (y z) : |g z - ThresholdVariance.shift g y z| ≤ K*‖y‖ := by
    obtain ⟨x,rfl⟩ : ∃ x, Angular.wrap x = z :=
      ⟨Wrapped.lift 0 z,(measurableEquivPiIoc (0:d→ℝ)).symm_apply_apply z⟩
    rw [abs_sub_comm]
    exact (lip x (Angular.turn y)).trans (mul_le_mul ck (turn_le y)
      (norm_nonneg _) (cp.le.trans ck))
  refine ⟨K,c.trans ck,by unfold K; linarith only [cp,t₁,t₂,t₃,t₄,t₅],shift,fun y x => ⟨?_,fun s => (q x s).1,
      fun s => (q x s).2,?_,?_⟩⟩
  · rw [e,← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((n _).trans ck) (turn_le y) (norm_nonneg _) (cp.le.trans ck))
  · intro s z
    rw [Function.comp_apply,abs_sub_comm]
    have t := shift y (LevelDefs.point H x s)
    rwa [level h S.speed x s z] at t
  · intro s z
    have t := support z
    have w := (u x s t.le).1
    have v := taylor (H (x.val,s)).1 (H (x.val,0)).1 (Angular.turn y)
    rw [h.first _ (in_band h x t)] at v
    rw [Function.comp_apply,e]
    unfold LevelDefs.point
    rw [ite_eq_left t]
    refine v.trans ?_
    calc
      _ ≤ C*‖y‖*(A*|s| + A*‖y‖) := by
        have d1 := turn_le y
        have d2 : ‖Angular.turn y‖ ≤ A*‖y‖ :=
          d1.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
        gcongr
      _ = C*A*‖y‖*(|s|+‖y‖) := by ring
      _ ≤ _ := by gcongr

theorem stable {a b K t : ℝ} (p : 0 < ε) (k : 2/ε ≤ K)
    (ha : ε ≤ |a|) (close : |a-b| ≤ t) (small : t ≤ ε/2) :
    0 < a*b ∧ 1 ≤ K*min |a| |b| := by
  have hk := (div_le_iff₀ p).mp k
  have kp : 0 ≤ K := le_trans (by positivity) k
  have hb : ε/2 ≤ |b| := by linarith [abs_sub_abs_le_abs_sub a b]
  constructor
  · obtain ⟨l,u⟩ := abs_le.mp close
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h] at ha
      exact mul_pos (by linarith) (by linarith)
    · rw [abs_of_nonpos h] at ha
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact le_trans (show 1 ≤ K*(ε/2) by linarith)
      (mul_le_mul_of_nonneg_left (le_min (by linarith) hb) kp)

theorem away (hg : Measurable g) {K r : ℝ} (p : 0 < ε) (k : 2/ε ≤ K)
    (small : K*r ≤ ε/2) (lip : ∀ y z, |g z - ThresholdVariance.shift g y z| ≤ K*‖y‖)
    (y : EuclideanSpace ℝ d) (hy : ‖y‖ ≤ r) :
    ∀ᵐ z ∂outside g ε, 0 < g z*ThresholdVariance.shift g y z ∧
      1 ≤ K*min |g z| |ThresholdVariance.shift g y z| ∧
      |g z - ThresholdVariance.shift g y z| ≤ K*‖y‖ := by
  have kp : 0 ≤ K := le_trans (by positivity) k
  have m : MeasurableSet {z | ε ≤ |g z|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hg)
  unfold outside
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem m] with z hz
  obtain ⟨u,v⟩ := stable p k hz (lip y z) ((mul_le_mul_of_nonneg_left hy kp).trans small)
  exact ⟨u,v,lip y z⟩

end Lattice.LevelLine
