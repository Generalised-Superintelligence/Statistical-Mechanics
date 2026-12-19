module

public import Thermal.ExponentialTransfer

/-!
# Exponential comparison on the positive half-line
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real
namespace Thermal.ExpClose

abbrev Scalar := ℝ → ℝ

def Close (f g : Scalar) := ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
  ∀ᶠ x in atTop, |f x - g x| ≤ C * exp (-(x*r))

def Bounded (f : Scalar) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, |f x| ≤ C

variable {f g h k : Scalar} {x y a b : ℝ}

theorem same (p : ∀ᶠ x in atTop, f x = g x) : Close f g := by
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  filter_upwards [p] with x e
  rw [e, sub_self, abs_zero]
  positivity

theorem decay (q : b ≤ a) (u : 0 ≤ x) : exp (-(x*a)) ≤ exp (-(x*b)) :=
  exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left q u))

theorem Close.symm (p : Close f g) : Close g f := by
  obtain ⟨a,C,i,j,q⟩ := p
  exact ⟨a,C,i,j,q.mono fun x k => by rwa [abs_sub_comm]⟩

theorem sum_bound {P Q : Scalar} (u : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ᶠ x in atTop, P x ≤ C * exp (-(x*a))) (v : ∃ b D : ℝ, 0 < b ∧ 0 < D ∧
    ∀ᶠ x in atTop, Q x ≤ D * exp (-(x*b)))
    (p : ∀ᶠ x in atTop, |f x-g x| ≤ P x + Q x) : Close f g := by
  obtain ⟨a,C,i,j,s⟩ := u
  obtain ⟨b,D,l,m,t⟩ := v
  have h := lt_min i l
  refine ⟨min a b,C+D,h,add_pos j m,?_⟩
  filter_upwards [s,t,p,eventually_ge_atTop (0:ℝ)] with x d e k w
  rw [add_mul]
  exact k.trans (add_le_add (d.trans (mul_le_mul_of_nonneg_left (decay (min_le_left ..) w) j.le))
    (e.trans (mul_le_mul_of_nonneg_left (decay (min_le_right ..) w) m.le)))

theorem Close.trans (p : Close f g) (q : Close g h) : Close f h :=
  sum_bound (P := fun x => |f x-g x|) (Q := fun x => |g x-h x|) p q
    (Eventually.of_forall fun _ => abs_sub_le ..)

theorem Close.sub (p : Close f g) (q : Close h k) :
    Close (fun x => f x - h x) (fun x => g x - k x) := by
  refine sum_bound (P := fun x => |f x-g x|) (Q := fun x => |h x-k x|) p q
    (Eventually.of_forall fun x => ?_)
  rw [sub_sub_sub_comm]
  exact abs_sub ..

theorem Close.mul (p : Close f g) (q : Bounded h) :
    Close (fun x => f x * h x) (fun x => g x * h x) := by
  obtain ⟨C,u,s⟩ := q
  obtain ⟨a,D,i,j,t⟩ := p
  refine ⟨a,D*C,i,mul_pos j u,?_⟩
  filter_upwards [s,t] with x l k
  rw [← sub_mul, abs_mul, mul_right_comm D]
  exact mul_le_mul k l (abs_nonneg _) (by positivity)

theorem Bounded.const (a : ℝ) : Bounded (fun _ => a) :=
  ⟨|a|+1,by positivity,Eventually.of_forall fun _ => le_add_of_nonneg_right zero_le_one⟩

theorem Bounded.inv : Bounded fun x => x⁻¹ := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x e
  rw [abs_inv,abs_of_pos (zero_lt_one.trans_le e)]
  exact inv_le_one_of_one_le₀ e

theorem Close.bound (p : Close f g) (q : Bounded g) : Bounded f := by
  obtain ⟨C,u,s⟩ := q
  obtain ⟨a,D,i,j,t⟩ := p
  refine ⟨C+D,add_pos u j,?_⟩
  filter_upwards [s,t,eventually_ge_atTop (0:ℝ)] with x l k b
  have z := k.trans (mul_le_of_le_one_right j.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg b i.le))))
  linarith only [l,(abs_sub_abs_le_abs_sub ..).trans z]

theorem Close.tends (p : Close f (fun _ => a)) : Tendsto f atTop (𝓝 a) := by
  obtain ⟨b,C,i,_,s⟩ := p
  have t : Tendsto (fun x => x*b) atTop atTop := tendsto_id.atTop_mul_const i
  have u : Tendsto (fun x => C * exp (-(x*b))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using s) u

theorem Close.multiply (p : Close f g) (q : Close h k) (l : Bounded g) (m : Bounded k) :
    Close (fun x => f x * h x) (fun x => g x * k x) := by
  apply (p.mul (q.bound m)).trans
  simpa only [mul_comm (g _)] using q.mul l

theorem Close.scaled (p : Close f g) (s : ℝ) :
    Close (fun x => f x*s) (fun x => g x*s) := p.mul (Bounded.const s)

def wave (B : ℝ) (f : Scalar) (x : ℝ) := exp (x*B)*f x

theorem normalize {B : ℝ}
    (p : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ x in atTop,
      |exp (x*B) * (f x - g x)| ≤ C * exp (-(x*r))) :
    Close (wave B f) (wave B g) := by
  simpa only [Close, wave, mul_sub] using p

theorem Close.congr (p : Close f g) (l : ∀ᶠ x in atTop, h x = f x)
    (r : ∀ᶠ x in atTop, g x = k x) : Close h k :=
  (same l).trans (p.trans (same r))

end Thermal.ExpClose
