module

public import Dipolar.Majorants

/-!
# Uniform curvature bounds for both radial terms

In the short-jump term the inverse powers from the differentiated
weight cancel against the powers of the jump length from the mixed
cosine difference. All bounds retain the product of squared angles.
-/

@[expose] public section
noncomputable section
open Set Dipolar.JumpCurve Dipolar.Frequency Dipolar.ProfileCurve
open Dipolar.Majorants Dipolar.WindowProfile
open Dipolar.WideProfile (F B)
open Dipolar.WideEnclosure (A)

namespace Dipolar.RadialCurve

variable {s t : ℝ}

theorem small (p : s ∈ Ioc (0:ℝ) 1) :
    Bound low s (2/s^2) ((23/5)/s^3) (12/s^4) := by
  obtain ⟨l,r⟩ := p
  have E : 1/5 ≤ F s ∧ F s ≤ 3/2 := by
    rcases r.eq_or_lt with j|j
    · subst s;norm_num [F,WideProfile.f,Reciprocal.eval]
    · exact ⟨(ProfileBounds.size l.le j).1,(ProfileBounds.size l.le j).2.1⟩
  have z (k : ℕ) (v : ℝ) (h : 0 ≤ v) : v ≤ v/s^k := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right h (pow_le_one₀ l.le r)
  refine ⟨jetA l,?_,?_,?_⟩
  · change |2/s^2-F s| ≤ 2/s^2
    rw [abs_le];constructor <;> linarith only [E.1,E.2,z 2 2 (by norm_num)]
  · change |-4/s^3-F1 s| ≤ (23/5)/s^3
    rw [neg_div,show (23/5:ℝ)/s^3=23/20*(4/s^3) by ring,abs_le];constructor <;>
      linarith only [F1_low l.le r,F1_high l.le r,z 3 4 (by norm_num)]
  · change |12/s^4-F2 s| ≤ 12/s^4
    rw [abs_le];constructor <;>
      linarith only [F2_low l.le r,F2_high l.le r,z 4 12 (by norm_num)]

theorem upper (p : s ∈ Icc (0:ℝ) 1) : Bound high s (B s) (B1 s) (D s) := by
  obtain ⟨l,r⟩ := p
  have e : 0 ≤ B s := by
    rcases r.eq_or_lt with j|j
    · subst s;norm_num [B,WideProfile.b,Reciprocal.eval]
    · exact (ProfileBounds.size l j).2.2.1
  refine ⟨jetB _,(abs_of_nonneg e).le,(abs_of_nonneg (B1_low l r)).le,?_⟩
  change |B2 s| ≤ B2 s + 1/16
  rw [abs_le]
  constructor <;> linarith only [B2_low l r]

theorem nonnegative (p : s ∈ Icc (0:ℝ) 1) : 0 ≤ B s :=
  (abs_nonneg _).trans (upper p).value

theorem linear (p : s ∈ Icc (0:ℝ) 1) : B s ≤ 1001/1000*s := by
  rcases p.2.eq_or_lt with j|j
  · subst s;norm_num [B,WideProfile.b,Reciprocal.eval]
  · exact (ProfileBounds.size p.1 j).2.2.2

def plain (x y : ℝ) : Curve := ⟨gap x y,speed x y,change x y⟩
def reverse (x y : ℝ) : Curve :=
  ⟨fun s => gap x y (n s),fun s => -1*speed x y (n s),fun s => (-1)^2*change x y (n s)⟩

theorem direct (x y : ℝ) (p : 0 ≤ s) :
    Bound (plain x y) s (s^4/12*area x y) (s^3/3*area x y) (s^2*area x y) :=
  ⟨second x y s,cancellation _ _ p,slope _ _ p,curvature _ _ _⟩

theorem dn (s : ℝ) : HasDerivAt n (-1) s := (hasDerivAt_id' s).const_sub 2

theorem back (x y : ℝ) (p : 0 ≤ n s) :
    Bound (reverse x y) s ((n s)^4/12*area x y) ((n s)^3/3*area x y) ((n s)^2*area x y) := by
  refine ⟨(second x y (n s)).affine (dn s),cancellation _ _ p,?_,?_⟩
  · simpa [reverse] using slope x y p
  · simpa [reverse] using curvature x y (n s)

def core (x y : ℝ) : Curve := (low.mul (plain x y)).add (high.mul (reverse x y))

theorem estimate (x y : ℝ) (p : s ∈ Ioc (0:ℝ) 1) :
    Smooth (core x y) s ∧ |(core x y).dd s| ≤ (51/5)*area x y := by
  have l := (small p).mul (direct x y p.1.le)
  have u := (upper (Ioc_subset_Icc_self p)).mul (back x y (s:=s) (by unfold n;linarith only [p.2]))
  refine ⟨(l.add u).smooth,(l.add u).second.trans ?_⟩
  have a := area_nn x y
  have d := mul_le_mul_of_nonneg_right (long_cost p.1.le p.2) a
  have b : 12/s^4 * (s^4/12*area x y) + 2*(23/5/s^3)*(s^3/3*area x y) +
      2/s^2*(s^2*area x y) = 91/15*area x y := by
    have := p.1
    field_simp;ring
  linarith only [b,a,d]

theorem initial (x y : ℝ) (p : s ∈ Ioc (0:ℝ) (1/64)) :
    |(core x y).fn s| ≤ (3/4)*area x y*s := by
  have i : s ∈ Ioc (0:ℝ) 1 := ⟨p.1,p.2.trans (by norm_num)⟩
  have l := (small i).mul (direct x y p.1.le)
  have g := Ioc_subset_Icc_self i
  have u := (upper g).mul (back x y (s:=s) (by unfold n;linarith only [i.2]))
  apply le_trans (l.add u).value
  have a := area_nn x y
  have b : 2/s^2 * (s^4/12*area x y) = s^2/6*area x y := by
    have := p.1
    field_simp;ring
  have e := lengths g (d:=0) (by norm_num)
  have r := pow_le_pow_left₀ (zero_le_one.trans e.2.2.1) e.2.2.2 4
  have c := mul_le_mul (small_B p.1.le p.2) r (by positivity) (by have := p.1;positivity)
  rw [b]
  linarith only [mul_le_mul_of_nonneg_right c a,
    mul_le_mul_of_nonneg_right p.2 (mul_nonneg p.1.le a),mul_nonneg p.1.le a]

theorem side_initial {x y : ℝ} (u : Inside .side x y) (p : s ∈ Ioc (0:ℝ) (1/64)) :
    |(core x y).fn s| ≤ area x y*s/32 := by
  have i : s ∈ Ioc (0:ℝ) 1 := ⟨p.1,p.2.trans (by norm_num)⟩
  have l := (small i).mul (direct x y p.1.le)
  have g := Ioc_subset_Icc_self i
  have v := small_B p.1.le p.2
  have h := times ((upper g).value.trans v) (directional x y (n s))
  apply le_trans (plus l.value h)
  have a := area_nn x y
  have b : 2/s^2 * (s^4/12*area x y) = s^2/6*area x y := by
    have := p.1
    field_simp;ring
  have e := lengths g (d:=0) (by norm_num)
  have r := pow_le_pow_left₀ (zero_le_one.trans e.2.2.1) e.2.2.2 2
  rw [b]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r (sq_nonneg y)) p.1.le,
    mul_le_mul_of_nonneg_right u.side p.1.le,
    mul_le_mul_of_nonneg_right p.2 (mul_nonneg p.1.le a),mul_nonneg p.1.le a]

end Dipolar.RadialCurve
