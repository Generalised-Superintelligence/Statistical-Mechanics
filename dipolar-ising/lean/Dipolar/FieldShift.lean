module

public import Dipolar.FieldAmplitude

/-!
# Moving a double zero

The product of two consecutive binomials is the square of a signed
cosine sum. Estimating the signed function before squaring preserves
quadratic vanishing at both contact sets.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.Diagonal Dipolar.HermiteEdge
open Dipolar.FieldAmplitude Dipolar.NodeComparison Dipolar.NodeWindow
open Dipolar.SecondPolynomial (X)

namespace Dipolar.FieldShift

def signed (h : ℕ) (x : ℝ) := cos (mid h*x) + cos (x/2)
def loss (h : ℕ) : ℝ := if h < 32 then 6/5 else 26/25

variable {h : ℕ} {x y z : ℝ}

theorem square (h : ℕ) (x : ℝ) : nodes h x = (signed h x)^2 := by
  have f (t : ℝ) : 1+cos t = 2*cos (t/2)^2 := by
    rw [cos_sq,show 2*(t/2) = t by ring]
    ring
  rw [nodes,EdgeSeries.cosine,EdgeSeries.cosine,f,f,signed,cos_add_cos]
  push_cast
  rw [show (mid h*x+x/2)/2 = ((h:ℝ)+1)*x/2 by unfold mid;ring,
    show (mid h*x-x/2)/2 = h*x/2 by unfold mid;ring]
  ring

theorem cap (h : ℕ) (x : ℝ) : nodes h x ≤ 4 := by
  have a := (abs_add_le (cos (mid h*x)) (cos (x/2))).trans
    (add_le_add (abs_cos_le_one _) (abs_cos_le_one _))
  rw [square,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) a 2).trans (by norm_num)

theorem multiple (n : ℕ) (x : ℝ) : |sin (n*x)| ≤ n*|sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem difference (n : ℕ) (x y : ℝ) :
    |cos (n*x)-cos (n*y)| ≤ (n:ℝ)^2*|cos x - cos y| := by
  rw [cos_sub_cos,cos_sub_cos,show (n*x+n*y)/2=n*((x+y)/2) by ring,
    show (n*x-n*y)/2=n*((x-y)/2) by ring]
  simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have v := mul_le_mul (multiple n ((x+y)/2)) (multiple n ((x-y)/2))
    (abs_nonneg _) (by positivity)
  linarith only [v]

theorem signed_difference (h : ℕ) (x z : ℝ) :
    |signed h x - signed h z| ≤ (4*(mid h)^2+1)*|cos (x/2)-cos (z/2)| := by
  have a := difference (2*h+1) (x/2) (z/2)
  push_cast at a
  rw [show (2*h+1)*(x/2)=mid h*x by unfold mid;ring,
    show (2*h+1)*(z/2)=mid h*z by unfold mid;ring,
    show ((2:ℝ)*h+1)^2=4*(mid h)^2 by unfold mid;ring] at a
  unfold signed
  rw [add_sub_add_comm,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add_left a _)

theorem half (i : x ∈ Icc 0 π) (a : scaled h x ≤ 50) (w : 10 ≤ h) :
    2 + 1/(2*(mid h)^2) ≤ 2*loss h*cos (x/2) := by
  have p := FieldTests.positive h
  have c := cos_nonneg_of_mem_Icc (x:=x/2) ⟨by linarith [i.1,pi_pos],by linarith [i.2]⟩
  have b := cos_sq (x/2)
  rw [show 2*(x/2) = x by ring] at b
  have t : (10:ℝ) ≤ mid h :=
    le_trans (by exact_mod_cast w : (10:ℝ) ≤ h) (by unfold mid;linarith)
  have d : 1/(2*(mid h)^2) ≤ 1/200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [t]
  unfold scaled at a
  unfold loss
  split
  · have l : X x ≤ 1/2 := by
      nlinarith only [a,mul_le_mul_of_nonneg_right
        (show 100 ≤ (mid h)^2 by nlinarith only [t]) (SecondPolynomial.range x).1]
    unfold X at l
    have : 86/100 ≤ cos (x/2) := by nlinarith only [b,l,c]
    linarith only [d,this]
  · rename_i m
    have u : (32:ℝ) ≤ mid h :=
      le_trans (by exact_mod_cast not_lt.mp m : (32:ℝ) ≤ h) (by unfold mid;linarith)
    have l : X x ≤ 1/20 := by
      nlinarith only [a,mul_le_mul_of_nonneg_right
        (show 1000 ≤ (mid h)^2 by nlinarith only [u]) (SecondPolynomial.range x).1]
    unfold X at l
    have : 98/100 ≤ cos (x/2) := by nlinarith only [b,l,c]
    linarith only [d,this]

theorem radial_difference (i : x ∈ Icc 0 π) (a : scaled h x ≤ 50)
    (j : z ∈ Icc 0 π) (b : scaled h z ≤ 50) (e : X z = X x + X y) (w : 10 ≤ h) :
    |signed h x - signed h z| ≤ loss h * scaled h y := by
  have p := FieldTests.positive h
  have u := add_le_add (half i a w) (half j b w)
  have v := mul_le_mul_of_nonneg_right u (sq_nonneg (mid h))
  have l : 4 * (mid h)^2 + 1 ≤ 2 * loss h * (cos (x/2)+cos (z/2)) * (mid h)^2 := by
    have g : 1/(2*(mid h)^2) * (2*(mid h)^2) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [v,g]
  have q : 0 ≤ cos (x/2)+cos (z/2) := add_nonneg
    (cos_nonneg_of_mem_Icc ⟨by linarith [i.1,pi_pos],by linarith [i.2]⟩)
    (cos_nonneg_of_mem_Icc ⟨by linarith [j.1,pi_pos],by linarith [j.2]⟩)
  have k : 2*(cos (x/2)+cos (z/2))*|cos (x/2)-cos (z/2)| = X y := by
    rw [← abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q),← abs_mul]
    have c (t : ℝ) : cos (t/2)^2 = 1-X t/2 := by
      rw [cos_sq,show 2*(t/2)=t by ring,X]
      ring
    rw [show 2*(cos (x/2)+cos (z/2))*(cos (x/2)-cos (z/2)) = X y by
      linarith only [c x,c z,e],abs_of_nonneg (SecondPolynomial.range _).1]
  apply (signed_difference h x z).trans
  apply (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans
  unfold scaled
  rw [← k]
  exact le_of_eq (by ring)

theorem transport (w : 10 ≤ h) (i : x ∈ Icc 0 (third h)) (j : y ∈ Icc 0 (first h))
    (s : y ≤ x) :
    nodes h x ≤ 17/5 * nodes h (radial x y) + 400*FieldTests.extra h * (scaled h x * scaled h y) := by
  let z := radial x y
  have a : X z = X x + X y := radius (by omega : 5 ≤ h) i j
  have t := (location (by omega : 2 ≤ h)).2.2
  obtain ⟨m,n⟩ := small w i j
  have b : scaled h z ≤ 50 := by
    unfold scaled at *
    rw [a,mul_add]
    linarith only [m,n]
  have d := radial_difference (z:=z) ⟨i.1,i.2.trans t⟩ (m.trans (by norm_num))
    ⟨arccos_nonneg _,arccos_le_pi _⟩ b a w
  have u := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs,mul_pow] at u
  have v : (17/12:ℝ)*(loss h)^2 ≤ 400*FieldTests.extra h := by
    unfold loss FieldTests.extra
    split <;> norm_num
  have l : scaled h y ≤ scaled h x :=
    mul_le_mul_of_nonneg_left (increasing j.1 s (i.2.trans t)) (sq_nonneg _)
  have f : scaled h y ^ 2 ≤ scaled h x * scaled h y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right l (FieldAmplitude.positive h y)
  have p := mul_le_mul v f (sq_nonneg _) (by unfold FieldTests.extra;split <;> norm_num)
  rw [square,square]
  change signed h x ^ 2 ≤ 17/5 * signed h z ^ 2 + _
  linarith only [u,p,sq_nonneg (5*signed h x - 17*signed h z)]

end Dipolar.FieldShift
