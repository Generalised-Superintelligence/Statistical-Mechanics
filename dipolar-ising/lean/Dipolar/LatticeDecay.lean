module

public import Dipolar.LocalTaylor

/-!
# Weighted decay under lattice translations

The length used in the estimates counts unit steps, plus one to
include the origin. Cubic weighting of the Taylor error still gives
an absolutely convergent series.
-/

@[expose] public section
noncomputable section
open Filter Set Real Dipolar.PlaneKernel Dipolar.LocalTaylor
namespace Dipolar.LatticeDecay

def size (a : Site) := a.1.natAbs + a.2.natAbs

def scale (a : Site) := (size a : ℝ) + 1

def change (a z : Site) := (radiusSq (a+z) - radiusSq a) / radiusSq a

def price (z : Site) := 9 * (2 * |(z.1:ℝ)| + 2 * |(z.2:ℝ)| + radiusSq z)

def model (a z : Site) := interaction a * poly (change a z)

def Fast (d : ℕ) (g : Site → ℝ) := Summable fun a => scale a ^ d * |g a|

theorem formula (a : Site) : scale a = |(a.1:ℝ)| + |(a.2:ℝ)| + 1 := by
  simp [scale,size]

theorem one (a : Site) : 1 ≤ scale a := by unfold scale; simp

theorem positive (a : Site) : 0 < scale a := zero_lt_one.trans_le (one a)

theorem eventually_large (c : ℝ) : ∀ᶠ a in cofinite, c ≤ scale a := by
  obtain ⟨n,p⟩ := exists_nat_gt c
  rw [eventually_cofinite]
  apply ((Set.finite_Icc (-(n:ℤ)) n).prod (Set.finite_Icc (-(n:ℤ)) n)).subset
  intro a h
  have s : scale a < n := (lt_of_not_ge h).trans p
  rw [scale] at s
  have r : size a < n := by exact_mod_cast (show (size a:ℝ) < n by linarith)
  unfold size at r
  simp only [mem_prod,mem_Icc]
  omega

theorem long {a : Site} (z : a ≠ 0) : scale a ^ 2 ≤ 9 * radiusSq a := by
  have l : 1 ≤ radiusSq a := by
    have h : (1:ℤ) ≤ a.1 ^ 2 + a.2 ^ 2 := by
      have t : 0 < a.1 ^ 2 + a.2 ^ 2 := by
        have r := radius_pos z
        unfold radiusSq at r
        exact_mod_cast r
      omega
    unfold radiusSq
    exact_mod_cast h
  rw [formula]
  unfold radiusSq at *
  nlinarith only [l,sq_abs (a.1:ℝ),sq_abs (a.2:ℝ),
    sq_nonneg (|(a.1:ℝ)|-|(a.2:ℝ)|),sq_nonneg (|(a.1:ℝ)|-1),sq_nonneg (|(a.2:ℝ)|-1)]

theorem change_bound {a : Site} (h : a ≠ 0) (z : Site) :
    scale a * |change a z| ≤ price z := by
  have l : |(a.1:ℝ)| ≤ scale a := by rw [formula]; linarith [abs_nonneg (a.2:ℝ)]
  have r : |(a.2:ℝ)| ≤ scale a := by rw [formula]; linarith [abs_nonneg (a.1:ℝ)]
  have e : radiusSq (a+z) - radiusSq a =
      2*(z.1:ℝ)*a.1 + 2*(z.2:ℝ)*a.2 + radiusSq z := by
    simp [radiusSq]
    ring
  have n : 0 ≤ radiusSq z := by unfold radiusSq; positivity
  let C := 2 * |(z.1:ℝ)| + 2 * |(z.2:ℝ)| + radiusSq z
  have u : |radiusSq (a+z) - radiusSq a| ≤ C * scale a := by
    rw [e]
    apply (abs_add_le ..).trans
    apply (add_le_add_left (abs_add_le ..) _).trans
    simp only [abs_mul,abs_of_nonneg n,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold C
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left l (by positivity))
      (mul_le_mul_of_nonneg_left r (by positivity))) (le_mul_of_one_le_right n (one a))
  have s := radius_pos h
  rw [change,abs_div,abs_of_pos s,← mul_div_assoc,div_le_iff₀ s]
  have v : 0 ≤ C := by unfold C; positivity
  change _ ≤ 9 * C * _
  exact (mul_le_mul_of_nonneg_left u (positive a).le).trans (by
    linarith only [mul_le_mul_of_nonneg_left (long h) v])

theorem small (z : Site) :
    ∀ᶠ a in cofinite, a ≠ 0 ∧ |change a z| ≤ 1/2 := by
  filter_upwards [eventually_large (2 * price z),eventually_large 2] with a h r
  have n : a ≠ 0 := by
    rintro rfl
    norm_num [formula] at r
  refine ⟨n,le_of_mul_le_mul_left ?_ (positive a)⟩
  linarith only [change_bound n z,h]

theorem exact {a z : Site} (h : a ≠ 0) :
    interaction (a+z) = interaction a * (1+change a z)^(-(3/2:ℝ)) := by
  have p := radius_pos h
  have r : 1 + change a z = radiusSq (a+z) / radiusSq a := by
    unfold change
    field_simp
    ring
  rw [interaction,interaction,r,← Real.mul_rpow p.le (div_nonneg (by unfold radiusSq; positivity) p.le),
    mul_div_cancel₀ _ p.ne']

theorem third (z : Site) : Fast 3 (fun a => interaction (a+z) - model a z) := by
  refine (PlaneKernel.summable.mul_right (480 * (price z)^3)).of_norm_bounded_eventually ?_
  filter_upwards [small z] with a s
  have n := positive a
  have p := nonnegative a
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ scale a ^ 3 * |interaction (a+z)-model a z|),
    model,exact s.1,← mul_sub,abs_mul,abs_of_nonneg p]
  have v := mul_le_mul_of_nonneg_left (error s.2)
    (show 0 ≤ scale a ^ 3 * interaction a by positivity)
  have r := pow_le_pow_left₀ (mul_nonneg n.le (abs_nonneg _)) (change_bound s.1 z) 3
  rw [mul_pow] at r
  linarith only [v,mul_le_mul_of_nonneg_left r p]

theorem increment (z : Site) : Fast 1 (fun a => interaction (a+z) - interaction a) := by
  refine (PlaneKernel.summable.mul_right (484 * price z)).of_norm_bounded_eventually ?_
  filter_upwards [small z] with a s
  have n := positive a
  have p := nonnegative a
  have r : |(1+change a z)^(-(3/2:ℝ)) - 1| ≤ 484 * |change a z| := by
    let x := change a z
    have h : |x| ≤ 1 := s.2.trans (by norm_num)
    have v : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
    have w : |x|^3 ≤ |x| := by
      rw [pow_succ,sq_abs]
      exact mul_le_of_le_one_left (abs_nonneg x) (v.trans h)
    have b := abs_le.mp (show |(1+x)^(-(3/2:ℝ)) - poly x| ≤ 480*|x|^3 from error s.2)
    unfold poly at b
    change |(1+x)^(-(3/2:ℝ)) - 1| ≤ 484*|x|
    rw [abs_le]
    constructor <;> linarith only [b,v,w,le_abs_self x,neg_le_abs x,sq_nonneg x]
  rw [Real.norm_eq_abs,pow_one,abs_of_nonneg (by positivity : 0 ≤ scale a * |interaction (a+z)-interaction a|),
    exact s.1,← mul_sub_one,abs_mul,abs_of_nonneg p]
  have v := mul_le_mul_of_nonneg_left r (mul_nonneg n.le p)
  linarith only [v,mul_le_mul_of_nonneg_left (change_bound s.1 z) p]

end Dipolar.LatticeDecay
