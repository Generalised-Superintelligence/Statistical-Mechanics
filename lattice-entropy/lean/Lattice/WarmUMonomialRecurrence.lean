module

public import Lattice.WarmUBase
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Monomial recurrence for the scalar two-point functional
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Lattice.WarmU

theorem blend_continuous (a b : ℝ) : Continuous (blend a b) := by
  unfold blend
  fun_prop

theorem blend_derivative (a b t : ℝ) : HasDerivAt (blend a b) (b-a) t := by
  have h := (((hasDerivAt_id' t).const_sub 1).mul_const a).add
    ((hasDerivAt_id' t).mul_const b)
  change HasDerivAt ((fun y : ℝ => (1-y)*a) + (fun y => y*b)) (b-a) t
  convert h using 1
  ring

theorem power_integrable (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (integrand (fun x => x^n) a b) volume 0 1 :=
  integrable (u:=min a b) (v:=max a b) (fun t _ => by fun_prop)
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

theorem blend_moment (a b : ℝ) (k : ℕ) :
    (b-a)*(∫ t in (0:ℝ)..1, blend a b t ^ k) =
      ((b^(k+1)-a^(k+1))/((k:ℝ)+1)) := by
  have d (t : ℝ) : HasDerivAt
      (fun t => blend a b t ^ (k+1) / ((k:ℝ)+1))
      ((b-a)*blend a b t ^ k) t := by
    have h := ((blend_derivative a b t).pow (k+1)).div_const ((k:ℝ)+1)
    convert h using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
  have c : Continuous (fun t => (b-a)*blend a b t ^ k) :=
    continuous_const.mul ((blend_continuous a b).pow k)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => d t) (c.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simpa only [blend,sub_self,zero_mul,one_mul,zero_add,sub_zero,mul_one,add_zero,
    ← sub_div] using h

theorem power_recurrence_point (a b : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    integrand (fun x => x^(n+1)) a b t - a*integrand (fun x => x^n) a b t =
      (b-a)*(a-b)*∑ j ∈ Finset.range n, blend a b t ^ j*b^(n-1-j) := by
  let c := blend a b t
  have e₁ : c-a = t*(b-a) := by dsimp [c,blend]; ring
  have e₂ : c-b = (1-t)*(a-b) := by dsimp [c,blend]; ring
  have eq : c^(n+1)-(1-t)*a^(n+1)-t*b^(n+1) -
      a*(c^n-(1-t)*a^n-t*b^n) = t*(b-a)*(c^n-b^n) := by
    simp only [pow_succ]
    calc
      _ = (c-a)*c^n-t*(b-a)*b^n := by ring
      _ = _ := by rw [e₁]; ring
  have ht₀ : t ≠ 0 := ht.1.ne'
  have ht₁ : 1-t ≠ 0 := (sub_pos.mpr ht.2).ne'
  unfold integrand
  rw [← mul_div_assoc,← sub_div]
  change (c^(n+1)-(1-t)*a^(n+1)-t*b^(n+1) -
      a*(c^n-(1-t)*a^n-t*b^n))/(t*(1-t)) = _
  rw [eq,← geom_sum₂_mul c b n,e₂]
  field_simp
  ring

theorem power_recurrence (a b : ℝ) (n : ℕ) :
    U (fun x => x^(n+1)) a b - a*U (fun x => x^n) a b =
      -(a-b)*∑ j ∈ Finset.range n,
        ((j:ℝ)+1)⁻¹*(a^(j+1)-b^(j+1))*b^(n-1-j) := by
  have e : U (fun x => x^(n+1)) a b - a*U (fun x => x^n) a b =
      ∫ t in (0:ℝ)..1, (b-a)*(a-b)*∑ j ∈ Finset.range n,
        blend a b t ^ j*b^(n-1-j) := by
    rw [U,U,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (power_integrable (n+1) a b)
        ((power_integrable n a b).const_mul a)]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      (fun _ ht => power_recurrence_point a b n ht)
  rw [e,intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const]
    have m := blend_moment a b j
    calc
      _ = (a-b)*((b-a)*(∫ t in (0:ℝ)..1, blend a b t ^ j))*b^(n-1-j) := by ring
      _ = _ := by rw [m]; ring
  · intro j hj
    exact (((blend_continuous a b).pow j).mul continuous_const).intervalIntegrable _ _

end Lattice.WarmU
#print axioms Lattice.WarmU.power_recurrence
