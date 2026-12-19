module

public import Dipolar.StencilChart

/-!
# Closed boxes in the radial and directional coordinates
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.EdgeIntervals
open Dipolar.MixedBudget (Weights Pays)
open Dipolar.StripeContact (drop)
open Dipolar.SecondPolynomial (X)
open Dipolar.TriangleSymbol (Z)
open scoped Classical
open Dipolar.Stencil (Data F)
open Dipolar.Packed Dipolar.Homogeneous
open Dipolar.CornerRows (deg)
open Dipolar.FourierSquare (dipole)
open Dipolar.HermiteEdge (nodes)
open Dipolar.StencilAngle (Part price good)
open Dipolar.CornerChart (reflect radius angle axis flip close)
open Dipolar.StencilCode (test)
open Dipolar.StencilChart (part tile interior)
open Dipolar.EdgeSeries (cosine)
namespace Dipolar.StencilCover

def score (h g : ℕ) (A : Data) (q : Part) (o : Bool) (t w : ℝ) :=
  let x := angle (reflect o (t*w))
  let y := angle (reflect o (t*(1-w)))
  let z := angle (radius o t)
  good h g A q x y z

theorem smooth (h g : ℕ) (A : Data) (q : Part) {x y z : ℝ → ℝ}
    (a : Continuous x) (b : Continuous y) (c : Continuous z) :
    Continuous (fun u => good h g A q (x u) (y u) (z u)) := by
  have k : Continuous (fun u => price q (X (x u)) (X (y u))) := by
    cases q <;> simp only [price,X] <;> fun_prop
  have v : Continuous (fun u => F A (x u) (y u)) := by unfold F X drop cosine;fun_prop
  have m : Continuous (fun u => nodes h (z u)) := by unfold nodes cosine;fun_prop
  have t : Continuous (fun u => CornerRows.sum h (x u) (y u) (z u)) := by
    unfold CornerRows.sum StripeContact.polynomial TriangleSymbol.P TriangleSymbol.price
      drop cosine
    fun_prop
  exact ((k.add (continuous_const.mul m)).sub v).add (continuous_const.mul t)

theorem continuity (h g : ℕ) (A : Data) (q : Part) (o : Bool) {e l : ℝ → ℝ}
    (p : Continuous e) (s : Continuous l) : Continuous fun x => score h g A q o (e x) (l x) := by
  let x := fun u => angle (reflect o (e u*l u))
  let y := fun u => angle (reflect o (e u*(1-l u)))
  let z := fun u => angle (radius o (e u))
  have a : Continuous x := by cases o <;> simp [x,reflect,angle] <;> fun_prop
  have b : Continuous y := by cases o <;> simp [y,reflect,angle] <;> fun_prop
  have c : Continuous z := by cases o <;> simp [z,radius,angle] <;> fun_prop
  exact smooth _ _ _ _ a b c

def Paid (h : ℕ) (A : Data) (x y : ℝ) :=
  F A x y ≤ unit * Z h (TriangleLift.split h) x y

def Box (h : ℕ) (A : Data) (o : Bool) (l r a b : ℝ) :=
  ∀ t ∈ Set.Icc l r, ∀ w ∈ Set.Icc a b, ∀ x y,
    X x = reflect o (t*w) → X y = reflect o (t*(1-w)) → Paid h A x y

variable {k h l r a i m g b : ℕ} {A : Data} {z : Table} {o tight : Bool} {x y u t w : ℝ}

theorem point (d : Verified h z b) (v : g ≤ b) (p : t ≤ r/a) (j : (r:ℝ)/a ≤ 2)
    (s : 0 < (a:ℝ)) (u₁ : X x = reflect o (t*w)) (u₂ : X y = reflect o (t*(1-w)))
    (u₃ : X u = radius o t) (f : 0 ≤ good h g A (part o r a tight) x y u) :
    Paid h A x y := by
  cases o with
  | false =>
    simp only [radius,reflect,Bool.false_eq_true,ite_false] at u₁ u₂ u₃
    have e : X u = X x+X y := by rw [u₁,u₂,u₃];ring
    refine StencilAngle.transfer d v (StencilAngle.inside e ?_ ?_) f
    · unfold part;simp only [Bool.false_eq_true,ite_false];split <;> try decide
      split <;> decide
    simp only [part,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq]
    split_ifs with i j₁ <;> simp only [StencilAngle.region,← e,u₃]
    · have t : (4:ℝ)*r ≤ 5*a := by exact_mod_cast i.2
      exact p.trans (by field_simp;linarith)
    · have t : (2:ℝ)*r ≤ 3*a := by exact_mod_cast j₁
      exact p.trans (by field_simp;linarith)
    exact p.trans j
  | true =>
    simp only [radius,reflect,ite_true] at u₁ u₂ u₃
    have e : 2 ≤ X x+X y := by rw [u₁,u₂];linarith only [p,j]
    have t : X u = X π := by rw [u₃];norm_num [X]
    have q : 0 ≤ good h g A .outer x y π := by
      simpa only [part,ite_true,good,nodes,CornerRows.sum,StripeContact.polynomial,drop,
        CornerChart.same t] using f
    exact StencilAngle.transfer d v (StencilAngle.outside e) q

theorem box (d : Verified h z b) (n : A.n ≤ h) (v : g ≤ b)
    (check : tile k h l r a i m g A z o tight = true)
    (p : 0 < a) (e : l < r) (j : r ≤ 2*a) (t₁ : i < m) :
    Box h A o (l/a) (r/a) (i/(2*m)) ((i+1:ℝ)/(2*m)) := by
  have aa : (0:ℝ) < a := by exact_mod_cast p
  have mm : (0:ℝ) < 2*m := by
    have : 0 < m := by omega
    positivity
  have y₁ : (l:ℝ)/a < r/a := by gcongr
  have y₂ : (i:ℝ)/(2*m) < (i+1:ℝ)/(2*m) := by gcongr;linarith
  have y₃ : (i+1:ℝ)/(2*m) ≤ 1/2 := by
    rw [div_le_div_iff₀ mm (by norm_num : (0:ℝ)<2)]
    linarith only [show (i+1:ℝ) ≤ m by exact_mod_cast t₁]
  have q : (r:ℝ)/a ≤ 2 := by rw [div_le_iff₀ aa];exact_mod_cast j
  have range (t : ℝ) (ht : t ∈ Set.Icc ((l:ℝ)/a) (r/a)) (w : ℝ)
      (hw : w ∈ Set.Icc ((i:ℝ)/(2*m)) ((i+1:ℝ)/(2*m))) :
      X (angle (reflect o (t*w))) = reflect o (t*w) ∧
      X (angle (reflect o (t*(1-w)))) = reflect o (t*(1-w)) ∧
      X (angle (radius o t)) = radius o t := by
    have u : 0 ≤ t := le_trans (by positivity) ht.1
    have x := ht.2.trans q
    have y : 0 ≤ w := le_trans (by positivity) hw.1
    have z := hw.2.trans y₃
    refine ⟨flip _ (by positivity) (by nlinarith),
      flip _ (mul_nonneg u (by linarith)) (by nlinarith),?_⟩
    apply axis <;> cases o <;> simp [radius] <;> linarith
  intro t ht w hw x y hx hy
  obtain ⟨u₁,u₂,u₃⟩ := range t ht w hw
  have c : 0 ≤ score h g A (part o r a tight) o t w := by
    refine close (F:=fun z => score h g A (part o r a tight) o z w)
      (continuity _ _ _ _ _ continuous_id continuous_const) y₁ ?_ ht
    intro t ht
    refine close (F:=score h g A (part o r a tight) o t)
      (continuity _ _ _ _ _ continuous_const continuous_id) y₂ ?_ hw
    intro w hw
    obtain ⟨p₁,p₂,p₃⟩ := range t (Set.Ico_subset_Icc_self ht) w (Set.Ico_subset_Icc_self hw)
    exact interior check d n p t₁ ht.1 ht.2 hw.1 hw.2 p₁ p₂ p₃
  change F A x y ≤ unit * Z h (TriangleLift.split h) x y
  rw [Stencil.canonical A (hx.trans u₁.symm) (hy.trans u₂.symm),
    NodeComparison.canonical (hx.trans u₁.symm) (hy.trans u₂.symm)]
  exact point d v ht.2 q aa u₁ u₂ u₃ c

theorem Box.join {l r t v w : ℝ} (a : Box h A o l t v w) (e : Box h A o t r v w) :
    Box h A o l r v w := by
  intro u f
  rcases le_total u t with p|p
  · exact a u ⟨f.1,p⟩
  exact e u ⟨p,f.2⟩

theorem Box.split {l r t v w : ℝ} (a : Box h A o l r v t) (e : Box h A o l r t w) :
    Box h A o l r v w := by
  intro u f z j
  rcases le_total z t with p|p
  · exact a u f z ⟨j.1,p⟩
  exact e u f z ⟨p,j.2⟩

theorem swap (p : Stencil.symmetric A = true) (b : Paid h A x y) : Paid h A y x := by
  rwa [Paid,Stencil.swap A p,TriangleSymbol.symmetric]

theorem close_left (v : Box h A false 0 2 0 (1/2))
    (i : X x ≤ X y) (j : X x + X y ≤ 2) : Paid h A x y := by
  have l := (SecondPolynomial.range x).1
  have r := (SecondPolynomial.range y).1
  obtain ⟨w,t,a,e⟩ := FourierCover.fraction l i
  exact v _ ⟨add_nonneg l r,j⟩ _ t _ _ a e

theorem close_right (v : Box h A true 0 2 0 (1/2))
    (i : X y ≤ X x) (j : 2 ≤ X x + X y) : Paid h A x y := by
  have l := sub_nonneg.mpr (SecondPolynomial.range x).2
  have r := sub_nonneg.mpr (SecondPolynomial.range y).2
  obtain ⟨w,t,a,e⟩ := FourierCover.fraction l (sub_le_sub_left i 2)
  exact v _ ⟨add_nonneg l r,by linarith⟩ _ t _ _
    (by simp [reflect];linarith only [a]) (by simp [reflect];linarith only [e])

theorem verified (p : Stencil.symmetric A = true)
    (a : Box h A false 0 2 0 (1/2)) (b : Box h A true 0 2 0 (1/2)) :
    Pays h (Stencil.weights A) := by
  apply Stencil.test
  intro x y
  rcases le_total (X x+X y) 2 with j|j
  · rcases le_total (X x) (X y) with i|i
    · exact close_left a i j
    exact swap p (close_left a i (by linarith))
  rcases le_total (X y) (X x) with i|i
  · exact close_right b i j
  exact swap p (close_right b i (by linarith))

end Dipolar.StencilCover
