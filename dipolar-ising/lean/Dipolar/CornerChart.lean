module

public import Dipolar.CornerCode

/-!
# Covering the square by closed regions

Use the sum t of the two coordinates, reflected at two in the far
half, and the fraction w = min(X,Y)/t. The chart covers the interior
and the lower sides. Continuity supplies both upper sides.
-/

@[expose] public section
noncomputable section
open Set Real Dipolar.Homogeneous Dipolar.Packed Dipolar.EdgeIntervals
open Dipolar.CornerCode Dipolar.CornerCore
open Dipolar.SecondPolynomial (X)
open Dipolar.EdgeSeries Dipolar.StripeContact Dipolar.HermiteEdge

namespace Dipolar.CornerChart

def tile (k h l r a g f : ℕ) (z : Table) (o : Bool) :=
  let m := 4*h+3
  let u := left k
  let v := right k m
  let d := lit a*(1+u)*(2*(1+v))
  let p := (lit l+lit r*u)*v
  let q := (lit l+lit r*u)*(2+v)
  if o then test k m d (2*d-p) (2*d-q) (2*d) true h g f z
  else test k m d p q (p+q) false h g f z

def reflect (outer : Bool) (t : ℝ) := if outer then 2-t else t
def radius (outer : Bool) (t : ℝ) := if outer then 2 else t
def angle (t : ℝ) := arccos (1-t)

variable {k h l r a g f b : ℕ} {z : Table} {o : Bool} {x y u t w : ℝ}

theorem interior (check : tile k h l r a g f z o = true) (d : Verified h z b)
    (v : 0 < a) (i : l/a ≤ t) (j : t < r/a) (c : 0 ≤ w) (e : w < 1/2)
    (m : X x = reflect o (t*w)) (n : X y = reflect o (t*(1-w)))
    (p : X u = radius o t) : Enough h g f o x y u := by
  have aa : (0:ℝ) < a := by exact_mod_cast v
  rw [div_le_iff₀ aa] at i
  rw [lt_div_iff₀ aa] at j
  let U := (t*a-l)/(r-t*a)
  let V := 2*w/(1-2*w)
  have j₁ := sub_pos.mpr j
  have j₂ : 0 < 1-2*w := by linarith
  have u₁ : 0 ≤ U := div_nonneg (sub_nonneg.mpr i) j₁.le
  have v₁ : 0 ≤ V := by unfold V;positivity
  let M := 4*h+3
  let B := left k
  let C := right k M
  let D := lit a*(1+B)*(2*(1+C))
  let F := (lit l+lit r*B)*C
  let G := (lit l+lit r*B)*(2+C)
  let E := (a:ℝ)*(1+U)*(2*(1+V))
  have e₁ : Gives k M U V B U := first
  have e₂ : Gives k M U V C V := second
  have R (j : ℕ) : Gives k M U V (lit j) j := constant _
  have one : Gives k M U V 1 1 := by
    have g := R 1
    rw [Nat.cast_one] at g
    exact g
  have two : Gives k M U V 2 2 := by
    have g := R 2
    rw [Nat.cast_ofNat] at g
    exact g
  have dd : Gives k M U V D E :=
    ((R a).mul (one.add e₁)).mul (two.mul (one.add e₂))
  let s : Chart := ⟨k,M,U,V,E,D,u₁,v₁,by unfold E;positivity,dd⟩
  have t₀ : l+(r:ℝ)*U = (a:ℝ)*(1+U)*t := by unfold U;field_simp;ring
  have w₀ : V = 2*(1+V)*w := by unfold V;field_simp;ring
  have o₀ := (R l).add ((R r).mul e₁)
  have o₁ : At s 1 F (t*w) := by
    have z₁ := o₀.mul e₂
    rw [t₀,show (a:ℝ)*(1+U)*t*V = E^1*(t*w) by
      unfold E;linear_combination (a:ℝ)*(1+U)*t*w₀] at z₁
    exact z₁
  have o₂ : At s 1 G (t*(1-w)) := by
    have z₂ := o₀.mul (two.add e₂)
    rw [t₀,show (a:ℝ)*(1+U)*t*(2+V) = E^1*(t*(1-w)) by
      unfold E;linear_combination -(a:ℝ)*(1+U)*t*w₀] at z₂
    exact z₂
  cases o with
  | false =>
    simp only [reflect,radius,Bool.false_eq_true,ite_false] at m n p
    have ix : At s 1 F (X x) := m.symm ▸ o₁
    have iy : At s 1 G (X y) := n.symm ▸ o₂
    have iz : At s 1 (F+G) (X u) := by rw [p];simpa only [show t*w+t*(1-w) = t by ring] using o₁.add o₂
    exact sound ix iy iz d check
  | true =>
    simp only [reflect,radius,ite_true] at m n p
    have ix : At s 1 (2*D-F) (X x) := by rw [m];exact (CornerCode.two s).sub o₁
    have iy : At s 1 (2*D-G) (X y) := by rw [n];exact (CornerCode.two s).sub o₂
    have iz : At s 1 (2*D) (X u) := by rw [p];exact CornerCode.two s
    exact sound ix iy iz d check

theorem same {x' : ℝ} (e : X x = X x') (n : ℕ) : cosine x n = cosine x' n := by
  have h : cos x = cos x' := by unfold X at e;linarith
  suffices f : ∀ n, cosine x n = cosine x' n ∧ cosine x (n+1) = cosine x' (n+1) from (f n).1
  intro j
  induction j with
  | zero => simp [cosine_zero,cosine_one,h]
  | succ j ih => exact ⟨ih.2,by rw [cosine_step,cosine_step,h,ih.1,ih.2]⟩

theorem change_angles {x' y' u' : ℝ} (i : X x = X x') (j : X y = X y') (q : X u = X u')
    (e : Enough h g f o x y u) : Enough h g f o x' y' u' := by
  unfold Enough fixed CornerRows.sum polynomial TriangleSymbol.P TriangleSymbol.price nodes drop at *
  simpa only [i,j,same i,same j,same q] using e

theorem close {a b : ℝ} {F : ℝ → ℝ} (c : Continuous F) (l : a < b)
    (p : ∀ x ∈ Ico a b, 0 ≤ F x) {x : ℝ} (t : x ∈ Icc a b) : 0 ≤ F x := by
  have r := (isClosed_le (continuous_const (y:=(0:ℝ))) c).closure_subset_iff.mpr
    (show Ico a b ⊆ {x | 0 ≤ F x} from fun z e => p z e)
  rw [closure_Ico l.ne] at r
  exact r t

theorem axis (i : 0 ≤ t) (j : t ≤ 2) : X (angle t) = t := by
  rw [X,angle,cos_arccos (by linarith) (by linarith)]
  ring

theorem flip (o : Bool) (i : 0 ≤ t) (j : t ≤ 2) :
    X (angle (reflect o t)) = reflect o t := by
  apply axis <;> cases o <;> simp [reflect] <;> linarith

def score (h g f : ℕ) (o : Bool) (t w : ℝ) :=
  let x := angle (reflect o (t*w))
  let y := angle (reflect o (t*(1-w)))
  let z := angle (radius o t)
  fixed h o g f x y z + unit * CornerRows.sum h x y z

theorem continuity (h g f : ℕ) (o : Bool) {e l : ℝ → ℝ}
    (p : Continuous e) (q : Continuous l) : Continuous fun x => score h g f o (e x) (l x) := by
  unfold score fixed CornerRows.sum polynomial TriangleSymbol.P TriangleSymbol.price nodes drop
    cosine X angular reflect radius angle
  cases o <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

def Strip (h g f : ℕ) (o : Bool) (l r : ℝ) :=
  ∀ t ∈ Icc l r, ∀ w ∈ Icc (0:ℝ) (1/2), ∀ x y u,
    X x = reflect o (t*w) → X y = reflect o (t*(1-w)) → X u = radius o t →
      Enough h g f o x y u

theorem strip (check : tile k h l r a g f z o = true) (d : Verified h z b)
    (v : 0 < a) (i : l < r) (j : r ≤ 2*a) : Strip h g f o (l/a) (r/a) := by
  have aa : (0:ℝ) < a := by exact_mod_cast v
  have e : (l:ℝ)/a < r/a := by gcongr
  have q : (r:ℝ)/a ≤ 2 := by rw [div_le_iff₀ aa];exact_mod_cast j
  have range (t : ℝ) (ht : t ∈ Icc ((l:ℝ)/a) (r/a)) (w : ℝ) (hw : w ∈ Icc (0:ℝ) (1/2)) :
      X (angle (reflect o (t*w))) = reflect o (t*w) ∧
      X (angle (reflect o (t*(1-w)))) = reflect o (t*(1-w)) ∧
      X (angle (radius o t)) = radius o t := by
    have u : 0 ≤ t := le_trans (by positivity) ht.1
    have x := ht.2.trans q
    obtain ⟨y,z⟩ := hw
    refine ⟨flip _ (by positivity) (by nlinarith),
      flip _ (mul_nonneg u (by linarith)) (by nlinarith),?_⟩
    apply axis <;> cases o <;> simp [radius] <;> linarith
  intro t ht w hw x y u i₁ i₂ i₃
  obtain ⟨g₁,g₂,g₃⟩ := range t ht w hw
  apply change_angles (g₁.trans i₁.symm) (g₂.trans i₂.symm) (g₃.trans i₃.symm)
  change 0 ≤ score h g f o t w
  refine close (F:=fun z => score h g f o z w)
    (continuity _ _ _ _ continuous_id continuous_const) e ?_ ht
  intro t ht
  refine close (F:=score h g f o t) (continuity _ _ _ _ continuous_const continuous_id)
    (by norm_num : (0:ℝ) < 1/2) ?_ hw
  intro w hw
  obtain ⟨p₁,p₂,p₃⟩ := range t (Ico_subset_Icc_self ht) w (Ico_subset_Icc_self hw)
  exact interior check d v ht.1 ht.2 hw.1 hw.2 p₁ p₂ p₃

end Dipolar.CornerChart
