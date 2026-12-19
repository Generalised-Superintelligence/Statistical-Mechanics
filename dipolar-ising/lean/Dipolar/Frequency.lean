module

public import Dipolar.TaylorControl
public import Dipolar.NodeLocation

/-!
# The mixed radial difference

The cosine is one-half Lipschitz as a function of the squared phase.
After two derivatives in the jump length, this gives a bound with
both squared frequencies as factors. Integrating twice keeps the
factors all the way to the axes.
-/

@[expose] public section
noncomputable section
open Real Dipolar.TaylorControl

namespace Dipolar.Frequency

def drop (x t : ℝ) := 1-cos (x*t)
def vel (x t : ℝ) := x*sin (x*t)
def acc (x t : ℝ) := x^2*cos (x*t)
def z (x y : ℝ) := √(x^2+y^2)
def area (x y : ℝ) := x^2*y^2
def gap (x y t : ℝ) := drop x t + drop y t - drop (z x y) t
def speed (x y t : ℝ) := vel x t + vel y t - vel (z x y) t
def change (x y t : ℝ) := acc x t + acc y t - acc (z x y) t

variable {x y t : ℝ}

theorem area_nn (x y : ℝ) : 0 ≤ area x y := by unfold area;positivity
theorem radius (x y : ℝ) : z x y ^ 2 = x^2+y^2 := Real.sq_sqrt (by positivity)

theorem derivative (x t : ℝ) : Jet (drop x) (vel x) (acc x) t := by
  have u : HasDerivAt (fun v => x*v) x t := by simpa using (hasDerivAt_id' t).const_mul x
  constructor
  · convert u.cos.const_sub 1 using 1
    · rfl
    · unfold vel;ring
  · convert u.sin.const_mul x using 1
    · rfl
    · unfold acc;ring

theorem second (x y t : ℝ) : Jet (gap x y) (speed x y) (change x y) t :=
  ((derivative x t).add (derivative y t)).sub (derivative _ _)

theorem lipschitz (x y : ℝ) : |cos x - cos y| ≤ |x^2-y^2|/2 := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num : (0:ℝ)≤2))
    abs_sin_le_abs (abs_nonneg _) (by positivity))
  rw [mul_assoc,← abs_mul,show (x+y)/2*((x-y)/2)=(x^2-y^2)/4 by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact le_of_eq (by ring)

theorem radial (x y t : ℝ) : |cos (x*t) - cos (z x y*t)| ≤ y^2*t^2/2 := by
  apply le_trans (lipschitz _ _)
  rw [mul_pow,mul_pow,radius,show x^2*t^2 - (x^2+y^2)*t^2 = -(y^2*t^2) by ring,
    abs_neg,abs_of_nonneg (by positivity : 0 ≤ y^2*t^2)]

theorem drop_nn (x t : ℝ) : 0 ≤ drop x t := sub_nonneg.mpr (cos_le_one _)

theorem drop_le (x t : ℝ) : |drop x t| ≤ t^2/2*x^2 := by
  rw [abs_of_nonneg (drop_nn _ _),drop]
  linarith only [one_sub_sq_div_two_le_cos (x:=x*t)]

theorem velocity (x : ℝ) (p : 0 ≤ t) : |vel x t| ≤ t*x^2 := by
  rw [vel,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _))
  rw [abs_mul,abs_of_nonneg p,← mul_assoc,← sq,sq_abs]
  exact le_of_eq (mul_comm _ _)

theorem acceleration (x t : ℝ) : |acc x t| ≤ x^2 := by
  rw [acc,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _)

theorem curvature (x y t : ℝ) : |change x y t| ≤ t^2*area x y := by
  have u := radial x y t
  have v := radial y x t
  rw [show z y x = z x y by unfold z;rw [add_comm]] at v
  rw [area,change,acc,acc,acc,radius]
  apply abs_le.mpr
  obtain ⟨a,b⟩ := abs_le.mp u
  obtain ⟨c,d⟩ := abs_le.mp v
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg x),
      mul_le_mul_of_nonneg_left c (sq_nonneg y)]
  · linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg x),
      mul_le_mul_of_nonneg_left d (sq_nonneg y)]

theorem primitive {f g p q : ℝ → ℝ} (i : ∀ t, HasDerivAt f (g t) t)
    (j : ∀ t, HasDerivAt p (q t) t) (a : f 0 = 0) (b : p 0 = 0)
    (e : ∀ t, 0 ≤ t → |g t| ≤ q t) (h : 0 ≤ t) : |f t| ≤ p t := by
  have u := NodeLocation.growth (fun t => (j t).sub (i t))
    (fun t l => sub_nonneg.mpr (abs_le.mp (e t l)).2) h
  have v := NodeLocation.growth (fun t => (j t).add (i t))
    (fun t l => by linarith only [(abs_le.mp (e t l)).1]) h
  simp only [Pi.sub_apply,Pi.add_apply,a,b] at u v
  exact abs_le.mpr ⟨by linarith only [v],by linarith only [u]⟩

theorem slope (x y : ℝ) (p : 0 ≤ t) : |speed x y t| ≤ t^3/3 * area x y := by
  have j (r : ℝ) : HasDerivAt (fun t => t^3/3 * area x y) (r^2*area x y) r := by
    convert (((hasDerivAt_id' r).fun_pow 3).div_const 3).mul_const (area x y) using 1
    norm_num only [Nat.cast_ofNat];ring
  exact primitive (fun t => (second x y t).2) j (by simp [speed,vel]) (by norm_num)
    (fun t _ => curvature x y t) p

theorem cancellation (x y : ℝ) (p : 0 ≤ t) : |gap x y t| ≤ t^4/12 * area x y := by
  have j (r : ℝ) : HasDerivAt (fun t => t^4/12 * area x y) (r^3/3*area x y) r := by
    convert (((hasDerivAt_id' r).fun_pow 4).div_const 12).mul_const (area x y) using 1
    norm_num only [Nat.cast_ofNat];ring
  exact primitive (fun t => (second x y t).1) j (by simp [gap,drop]) (by norm_num)
    (fun _ => slope x y) p

theorem directional (x y t : ℝ) : |gap x y t| ≤ t^2*y^2 := by
  have d := radial x y t
  have p := drop_le y t
  rw [drop] at p
  unfold gap drop
  obtain ⟨a,b⟩ := abs_le.mp d
  obtain ⟨i,j⟩ := abs_le.mp p
  exact abs_le.mpr ⟨by linarith only [b,i],by linarith only [a,j]⟩

end Dipolar.Frequency
