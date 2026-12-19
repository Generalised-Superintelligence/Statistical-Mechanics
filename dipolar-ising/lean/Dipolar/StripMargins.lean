module

public import Dipolar.StripCost

/-!
# Uniform costs independent of horizontal span

Read up to any marked column from the left and from the right.
The state bounds telescope, starting at two empty columns on
both sides of the window.
-/

@[expose] public section
open Finset Dipolar.StripeStencil Dipolar.StripeStrip
open scoped Classical
open Dipolar.StripCost
namespace Dipolar.StripMargins

theorem split {l k r : ℤ} (a : l ≤ k) (b : k ≤ r) (f : ℤ → ℕ) :
    ∑ i ∈ Ico l r, f i = (∑ i ∈ Ico l k, f i) + ∑ i ∈ Ico k r, f i := by
  have t : Disjoint (Ico l k) (Ico k r) := by
    rw [disjoint_left]
    simp only [mem_Ico]
    omega
  simpa only [Ico_union_Ico_eq_Ico a b] using sum_union t (f:=f)

theorem last {l r : ℤ} (a : l ≤ r) (f : ℤ → ℕ) :
    ∑ i ∈ Ico l (r+1), f i = (∑ i ∈ Ico l r, f i) + f r := by
  rw [split a (by omega),show Ico r (r+1) = {r} by ext; simp only [mem_Ico,mem_singleton];omega,
    sum_singleton]

theorem telescope (f g d : ℤ → ℕ)
    (h : ∀ i, f (i+1) ≤ f i + d i ∧ g i ≤ d i + g (i+1)) {l r : ℤ} (a : l ≤ r) :
    f r ≤ f l + ∑ i ∈ Ico l r, d i ∧ g l ≤ (∑ i ∈ Ico l r, d i) + g r := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = l+n := ⟨(r-l).toNat,by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,last (by omega)]
    have t := h (l+n)
    have u := ih (by omega)
    omega

variable {W : Window} {a b : Mask}

theorem outside (p : fits W a) (i : ℤ) (e : i ≤ W.lo ∨ W.hi ≤ i) : a i = false := by
  by_contra! k
  have := p i (by simpa using k)
  omega

def marks (a b : Mask) (i : ℤ) : Letter := (a i,b i)

theorem payment (p : fits W a) (q : fits W b) (jump : Bool) {k : ℤ}
    (r : W.lo ≤ k) (s : k ≤ W.hi) (h : hit jump (marks a b k) = true) :
    StripCost.floor jump ≤ ∑ i ∈ Icc W.lo W.hi,
      bill jump (W.phase i) (marks a b (i-1)) (marks a b i) (marks a b (i+1)) := by
  let f := fun i => weight jump (W.phase i) (marks a b (i-1)) (marks a b i)
  let g := fun i => weight jump (W.phase i) (marks a b i) (marks a b (i-1))
  let d := fun i => bill jump (W.phase i) (marks a b (i-1)) (marks a b i) (marks a b (i+1))
  have e (i : ℤ) : f (i+1) ≤ f i + d i ∧ g i ≤ d i + g (i+1) ∧
      (hit jump (marks a b i) = true → StripCost.floor jump ≤ f i + g i) := by
    dsimp [f,g,d]
    rw [W.step,add_sub_cancel_right]
    exact inequalities _ _ (W.bound i) _ _ _
  have m (i : ℤ) (t : i ≤ W.lo ∨ W.hi ≤ i) : marks a b i = origin := by
    rw [marks,outside p i t,outside q i t]; rfl
  have u : f W.lo = 0 := by
    dsimp [f]
    rw [m _ (by omega),m _ (by omega)]
    exact (certified jump _ (W.bound _)).1
  have v : g (W.hi+1) = 0 := by
    dsimp [g]
    rw [m _ (by omega),m _ (by omega)]
    exact (certified jump _ (W.bound _)).1
  have t (i : ℤ) := And.intro (e i).1 (e i).2.1
  have l := (telescope f g d t r).1
  have o : k ≤ W.hi+1 := by omega
  have z := (telescope f g d t o).2
  have bnd := (e k).2.2 h
  change StripCost.floor jump ≤ ∑ i ∈ Icc W.lo W.hi, d i
  rw [show Icc W.lo W.hi = Ico W.lo (W.hi+1) by ext; simp only [mem_Ico,mem_Icc];omega,
    split r o]
  omega

def outer (W : Window) (a b : Mask) :=
  stepCost W StripeStrip.empty StripeStrip.empty a + stepCost W StripeStrip.empty a b

theorem boundary (p : fits W a) (q : fits W b) (e : a ≠ StripeStrip.empty) :
    740 ≤ outer W a b := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  have t : a i = true := by simpa [StripeStrip.empty] using h
  have r := p _ t
  rw [outer,step_sum,step_sum,← sum_add_distrib]
  exact payment p q false r.1.le r.2.le t

theorem transition (p : fits W a) (q : fits W b) (e : a ≠ b) : 240 ≤ joint W a b := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  have r : W.lo < i ∧ i < W.hi := by
    by_cases t : a i = true
    · exact p _ t
    exact q i (by cases u : a i <;> cases v : b i <;> simp_all)
  have v : hit true (marks a b i) = true := by simp [hit,marks,h]
  exact payment p q true r.1.le r.2.le v

end Dipolar.StripMargins
