module

public import Dipolar.SmallWord

/-!
# Geometric classification before evaluating the remaining interactions
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (reversal)
open Dipolar.SecondLevels (Span height flag encodes positive bounded)
open Dipolar.SecondReading (residue signed residue_lt)
open Dipolar.SmallScan Dipolar.SmallCounting
open Dipolar.SmallCompression (reduce embed)
open scoped Classical
open Dipolar.SecondStencils (turn agree mixed testing)
open Dipolar.SmallPrice (line pair squares total price)
open Dipolar.SmallMarks (Candidate)
open Dipolar.SmallReading (hist)
open Dipolar.SmallSpin (local_value)
open Dipolar.SecondWord (word ends)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.SecondScan (bar lo hi)
namespace Dipolar.SmallShapes

def block (x y : ℤ) (r w : ℕ) :=
  (range w).biUnion fun i => boxAt (x+i,y) 1 r

def full (w : ℕ) (A : Finset Site) :=
  ∃ (x y : ℤ) (r : ℕ), residue w x = 0 ∧ 0 < r ∧ A = block x y r w

def neighbors (w : ℕ) (A : Finset Site) :=
  ∃ (x y z : ℤ) (r t : ℕ), 0 < r ∧ 0 < t ∧
    (residue w x = 0 ∨ residue w x + 2 = w ∨
      (residue w x+1 = w ∧ (y+r ≤ z ∨ z+t ≤ y))) ∧
    A = boxAt (x,y) 1 r ∪ boxAt (x+1,z) 1 t

variable {n : Span} {h w : ℕ} {l x : ℤ} {f : ℤ → ℕ} {A : Finset Site}

theorem order (h : ℕ) (u : positive n) (z v : ℕ) :
    hi (reduce h n) z ≤ lo (reduce h n) v ↔ hi n z ≤ lo n v := by
  have t := SmallCompression.scale h
  unfold SecondLevels.positive at u
  simp only [hi,lo,height,reduce]
  split_ifs <;> omega

theorem two (u : positive n) (b : bounded f) (a : encodes n l f A)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+(↑(1:ℕ):ℤ), f i = 0)
    (g : allowed (reduce h n) w (residue w x) [f x,f (x+1)] = true) : neighbors w A := by
  simp only [allowed,adjacent,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  obtain ⟨⟨t,s⟩,m⟩ := g
  rw [order h u,order h u] at m
  have v := (SecondBars.interval u (b x) t 0).1
  have q := (SecondBars.interval u (b (x+1)) s 0).1
  refine ⟨x,l+lo n (f x),l+lo n (f (x+1)),hi n (f x)-lo n (f x),
    hi n (f (x+1))-lo n (f (x+1)),by omega,by omega,?_,SecondBars.two u b a L R t s⟩
  omega

theorem rectangle (u : positive n) (b : bounded f) (a : encodes n l f A) (r : ℕ)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+r, f i = 0)
    (k : residue w x = 0) (e : bar (f x) = true)
    (p : word f x (r+1) = List.replicate w (f x)) : full w A := by
  have d := (SecondBars.interval u (b x) e 0).1
  obtain ⟨j,g⟩ := SmallWord.constant p
  refine ⟨x,l+lo n (f x),hi n (f x)-lo n (f x),k,by omega,?_⟩
  ext ⟨i,z⟩
  rw [block,mem_biUnion]
  constructor
  · intro m
    have y := SecondBars.within u b a L R m
    have o := g i y.1 (by omega)
    refine ⟨(i-x).toNat,mem_range.mpr (by omega),?_⟩
    rw [show x+↑(i-x).toNat = i by omega,← o]
    exact (SecondBars.membership u b a _ (by rw [o,e]) i z).mpr ⟨rfl,m⟩
  rintro ⟨v,t,m⟩
  have y := mem_range.mp t
  have o := g (x+v) (by omega) (by omega)
  rw [← o] at m
  exact ((SecondBars.membership u b a _ (by rw [o,e]) i z).mp m).2

theorem classify (d : A.Nonempty) (c : Candidate h w A) : neighbors w A ∨ full w A := by
  obtain ⟨n,l,f,u,b,z,a⟩ := SmallLevels.representation d c
  obtain ⟨x,r,hx,k,L,R⟩ := SecondWord.extent d u b a
  have g := SmallWord.shape c u b z a r hx k L R
  rcases r with _|(_|r)
  · exact (c.multi (SecondBars.one u b a L R)).elim
  · exact .inl (two u b a L R g)
  simp only [word,allowed,Bool.and_eq_true,beq_iff_eq] at g
  exact .inr (rectangle u b a _ L R g.1.1 g.1.2 g.2)

end Dipolar.SmallShapes
