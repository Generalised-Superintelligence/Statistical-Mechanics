module

public import Dipolar.CentralProduct

/-!
# Truncating a difference of angular products

Each omitted odd factor preserves the old difference multiplied
by the smaller product and adds a nonnegative term. We pay for
the omitted even and odd factors by a single geometric sum.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.AngularProduct
open scoped Classical
open Dipolar.CentralProduct
namespace Dipolar.AngularTail

def delta (q x y u v : ℝ) (n : ℕ) := raw q n x * raw q n y - raw q n u * raw q n v
def mass (q x y u v : ℝ) (m k : ℕ) := evenPart q k ^ 2 * delta q x y u v m
def toll (q a : ℝ) (m k : ℕ) := 2*q*factor q k + a*factor q m

variable {q x y u v a e : ℝ} {m k : ℕ}

theorem step (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v) (n : ℕ) :
    multiplier (factor q n) u * multiplier (factor q n) v * delta q x y u v n ≤
      delta q x y u v (n+1) := by
  have r (z : ℝ) : 0 ≤ raw q n z :=
    (finite_minimum p l n z).1.trans (finite_minimum p l n z).2
  have t : 0 ≤ multiplier (factor q n) x * multiplier (factor q n) y -
      multiplier (factor q n) u * multiplier (factor q n) v := by
    rw [slope b]
    positivity
  simp only [delta,product_step p l]
  linarith only [mul_nonneg t (mul_nonneg (r x) (r y))]

theorem pay {D t s w r z : ℝ} (d : 0 < D) (i : 0 ≤ t) (j : s ≤ D) (ep : 0 ≤ e)
    (f : 0 ≤ w) (g : 1-t ≤ w) (a : 0 ≤ r) (b : w*r ≤ z)
    (c : s*e ≤ D*r) : (s-D*t)*e ≤ D*z := by
  rcases le_total s 0 with q|q
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [q,mul_nonneg d.le i]) ep).trans
      (mul_nonneg d.le ((mul_nonneg f a).trans b))
  have u := mul_le_mul_of_nonneg_right (show s-D*t ≤ w*s from by
    linarith only [mul_le_mul_of_nonneg_right g q,mul_le_mul_of_nonneg_right j i]) ep
  linarith only [u,mul_le_mul_of_nonneg_left c f,mul_le_mul_of_nonneg_left b d.le]

theorem next (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v)
    (aa : 0 ≤ a) (price : 1 - a * factor q m ≤ multiplier (factor q m) u * multiplier (factor q m) v)
    (k : ℕ) :
    ∃ w : ℝ, 0 ≤ w ∧ 1 - toll q a m k ≤ w ∧
      w * mass q x y u v m k ≤ mass q x y u v (m+1) (k+1) := by
  let M := multiplier (factor q m) u * multiplier (factor q m) v
  let t := q * factor q k
  have i : 0 ≤ M := (by positivity : 0 ≤ (1-factor q m)^4).trans
    (pair_lower (factor_pos p m).le _ _)
  have j : 0 ≤ t := (mul_pos p (factor_pos p _)).le
  have r : (1-t)^2 ≤ 1 := pow_le_one₀ (between p l k).1.le (by linarith only [j])
  refine ⟨(1-t)^2*M,mul_nonneg (sq_nonneg _) i,?_,?_⟩
  · have c : 0 ≤ a * factor q m := by
      exact mul_nonneg aa (factor_pos p _).le
    unfold toll
    change 1-a*factor q m ≤ M at price
    change 1 - (2*q*factor q k + a*factor q m) ≤ (1-t)^2*M
    rw [mul_assoc]
    change 1 - (2*t + a*factor q m) ≤ (1-t)^2*M
    linarith only [mul_le_mul_of_nonneg_left price (sq_nonneg (1-t)),
      mul_le_mul_of_nonneg_right r c,sq_nonneg t]
  simp only [mass,evenPart]
  dsimp [M,t]
  linarith only [mul_le_mul_of_nonneg_left (step p l b h m)
    (sq_nonneg ((1-q*factor q k)*evenPart q k))]

theorem geometric (q a : ℝ) (m k n : ℕ) :
    toll q a (m+n) (k+n) = (q^2)^n*toll q a m k := by
  simp only [toll,factor,pow_add]
  ring

theorem partial_bound (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v)
    (aa : 0 ≤ a) (price : ∀ r, 0 < r → r ≤ factor q m →
      1 - a*r ≤ multiplier r u * multiplier r v)
    (ep : 0 ≤ e) (start : (1-q^2)*e ≤ mass q x y u v m k) (n : ℕ) :
    0 ≤ mass q x y u v (m+n) (k+n) ∧
    (1-q^2-toll q a m k + (q^2)^n*toll q a m k)*e ≤ mass q x y u v (m+n) (k+n) := by
  have d : 0 < 1-q^2 := by nlinarith
  have t : 0 ≤ toll q a m k := by unfold toll factor; positivity
  induction n with
  | zero => simpa using And.intro ((mul_nonneg d.le ep).trans start) start
  | succ n ih =>
    have j : factor q (m+n) ≤ factor q m := by
      rw [factor,pow_add,← mul_assoc]
      exact mul_le_of_le_one_right (factor_pos p _).le (pow_le_one₀ (sq_nonneg _) (by linarith))
    obtain ⟨w,w0,w1,w2⟩ := next p l b h aa (price _ (factor_pos p _) j) (k+n)
    rw [geometric] at w1
    refine ⟨(mul_nonneg w0 ih.1).trans w2,?_⟩
    let R := 1-q^2-toll q a m k + (q^2)^n*toll q a m k
    have j' : R ≤ 1-q^2 := by
      have r : (q^2)^n ≤ 1 := pow_le_one₀ (sq_nonneg _) (by linarith)
      dsimp [R]
      linarith only [mul_le_mul_of_nonneg_right r t]
    have c : R*((1-q^2)*e) ≤ (1-q^2)*mass q x y u v (m+n) (k+n) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih.2 d.le
    have z := pay d (mul_nonneg (by positivity : 0 ≤ (q^2)^n) t)
      j' (mul_nonneg d.le ep) w0 w1 ih.1 w2 c
    dsimp [R] at z
    rw [pow_succ (q^2) n,Nat.add_succ,Nat.add_succ k]
    apply le_of_mul_le_mul_left _ d
    linarith only [z]

theorem truncation (p : 0 < q) (l : q < 1)
    (b : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v)
    (aa : 0 ≤ a) (price : ∀ r, 0 < r → r ≤ factor q m →
      1 - a*r ≤ multiplier r u * multiplier r v)
    (mk : m ≤ k) (ep : 0 ≤ e) (start : (1-q^2)*e ≤ mass q x y u v m k) :
    (1-q^2-toll q a m k)*e ≤ theta q x * theta q y - theta q u * theta q v := by
  refine ge_of_tendsto (((converges p l x).mul (converges p l y)).sub
    ((converges p l u).mul (converges p l v))) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨f,g⟩ := partial_bound p l b h aa price ep start r
  have z : 0 ≤ (q^2)^r*toll q a m k * e := by unfold toll factor; positivity
  refine le_trans (b := mass q x y u v (m+r) (k+r)) (by linarith only [g,z]) ?_
  have d := central p (m+r)
  have t := pow_le_one₀ (mul_pos d (pos p l (k+r))).le (control p l (Nat.add_le_add_right mk r)) (n := 2)
  unfold mass at f
  have v0 := nonneg_of_mul_nonneg_right f (sq_pos_of_pos (pos p l (k+r)))
  simp only [stage,div_mul_div_comm,← sub_div,← sq]
  rw [le_div_iff₀ (sq_pos_of_pos d),mass]
  change evenPart q (k+r) ^ 2 * delta q x y u v (m+r) * coeff q (m+r) 0 ^ 2 ≤ delta q x y u v (m+r)
  rw [mul_pow] at t
  linarith only [mul_le_mul_of_nonneg_right t v0]

end Dipolar.AngularTail
