module

public import Lattice.HyperbolicLine

/-!
# Vanishing of every four-point cycle sum characterizes a thermal window

Only continuity and normalization at zero are needed. The initial
function may have zeros and need not be a characteristic function.
The proof excludes zeros before using the reciprocal addition law.
-/

@[expose] public section
noncomputable section
open Real Filter Set Topology
open Lattice.FourPoint Lattice.Progression Lattice.HyperbolicLine
namespace Lattice.CycleRigidity

theorem continuous (k : ℝ) : Continuous (model k) := by
  unfold model
  by_cases p : k = 0 <;> simp only [p,ite_true,ite_false] <;> fun_prop

variable {φ s : ℝ → ℝ} {k x : ℝ}

theorem extend (u : Solution s) (c : ContinuousAt s x) (l : 0 < x)
    (a : 0 ≤ k) (h : ratio s 1 = cosh k) :
    s x*model k 1 = model k x*s 1 := by
  let q := fun n : ℕ => (⌊x*(n:ℝ)⌋₊:ℝ)/(n:ℝ)
  have t : Tendsto q atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop l.le).comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique_of_eventuallyEq ((c.tendsto.comp t).mul_const (model k 1))
    ((((continuous k).tendsto x).comp t).mul_const (s 1)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
  exact fraction u a h _ n p

theorem normalized (c : Continuous φ) (z : φ 0 = 1) :
    Tendsto (fun x => x⁻¹ * reciprocal φ x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have w : Tendsto (fun x => (φ x)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [z,inv_one] using ((c.tendsto 0).inv₀ (by simp [z])).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y p
  have q : 0 < y := p
  rw [reciprocal,div_eq_mul_inv,inv_mul_cancel_left₀ q.ne']

theorem unique_scale (c : Continuous φ) (z : φ 0 = 1) (u : Solution (reciprocal φ))
    (a : 0 ≤ k) (h : ratio (reciprocal φ) 1 = cosh k) :
    model k 1 = reciprocal φ 1 := by
  have t : Tendsto (fun x => x⁻¹ * model k x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add,(solution a).zero,sub_zero,smul_eq_mul] using
      (derivative k).tendsto_slope_zero_right
  suffices 1*model k 1 = 1*reciprocal φ 1 by simpa using this
  refine tendsto_nhds_unique_of_eventuallyEq ((normalized c z).mul_const (model k 1))
    (t.mul_const (reciprocal φ 1)) ?_
  filter_upwards [self_mem_nhdsWithin] with y p
  have l : 0 < y := p
  have v : φ y ≠ 0 := by
    intro f
    have e := u.pos y l
    simp [reciprocal,f] at e
  have g : ContinuousAt (reciprocal φ) y := continuousAt_id.div c.continuousAt v
  rw [mul_assoc,extend u g l a h,mul_assoc]

theorem classify (c : Continuous φ) (z : φ 0 = 1) (w : Cancels φ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x : ℝ, 0 < x → φ x = x/model k x := by
  have u : Solution (reciprocal φ) :=
    ⟨by simp [reciprocal],fun _ p => div_pos p (FourPoint.positive w c z p),
      FourPoint.addition w c z⟩
  obtain ⟨k,a,h⟩ := choose u zero_lt_one
  rw [mul_one] at h
  have b := unique_scale c z u a h
  refine ⟨k,a,fun x p => ?_⟩
  have i : ContinuousAt (reciprocal φ) x :=
    continuousAt_id.div c.continuousAt (no_zeros w c z p)
  have e := extend u i p a h
  rw [b] at e
  have j := mul_right_cancel₀ (u.pos _ zero_lt_one).ne' e
  rw [← j,reciprocal,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ p.ne']

theorem characterization (c : Continuous φ) (z : φ 0 = 1) :
    Cancels φ ↔ ∃ k : ℝ, 0 ≤ k ∧ ∀ x : ℝ, 0 < x → φ x = x/model k x := by
  refine ⟨classify c z,?_⟩
  rintro ⟨k,p,h⟩ a b d u v w
  have y := solution p
  have m : ∀ t, 0 < t → φ t ≠ 0 := fun t q =>
    (h t q).symm ▸ (div_pos q (y.pos _ q)).ne'
  have j : ∀ t, 0 < t → reciprocal φ t = model k t := by
    intro t q
    rw [reciprocal,h t q,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ q.ne']
  rw [relation u v w m,j _ u,j _ v,j _ w,j _ (show 0 < a+b by positivity),
    j _ (show 0 < b+d by positivity),j _ (show 0 < a+b+d by positivity)]
  exact y.add _ _ _ u v w

end Lattice.CycleRigidity
