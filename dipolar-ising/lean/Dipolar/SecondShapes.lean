module

public import Dipolar.SecondBars

/-!
# The candidates left after decoding
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (reversal)
open Dipolar.SecondScan Dipolar.SecondCounting
open Dipolar.SecondCompression (reduce embed)
open scoped Classical
open Dipolar.SecondReading Dipolar.SecondStencils
open Dipolar.SecondOrientation (price)
open Dipolar.SecondBudget (cheap)
open Dipolar.SecondLevels (encodes bounded positive)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.SingleColumn (vertical)
open Dipolar.SecondBars (col)
open Dipolar.SecondWord (word)
namespace Dipolar.SecondShapes

def slab (x y : ℤ) (r : ℕ) := boxAt (x,y) 1 r ∪ boxAt (x+1,y) 1 r

def narrow (A : Finset Site) :=
  (∃ (x y : ℤ) (r : ℕ), x%2 = 0 ∧ 0 < r ∧ r ≤ 3 ∧ A = slab x y r) ∨
  ∃ (x y z : ℤ), x%2 = 0 ∧ (y+2 = z ∨ z+2 = y) ∧ A = slab x y 2 ∪ slab (x+2) z 2

def wide (A : Finset Site) :=
  ∃ (x y z : ℤ) (r t : ℕ), 0 < r ∧ 0 < t ∧ (y+r ≤ z ∨ z+t ≤ y) ∧
    A = boxAt (x,y) 1 r ∪ boxAt (x+1,z) 1 t

variable {n : Span} {w : ℕ} {l x : ℤ} {f : ℤ → ℕ} {A : Finset Site}

theorem paired (u : positive n) (b : bounded f) (a : encodes n l f A)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+(↑(1:ℕ):ℤ), f i = 0)
    (g : allowed (reduce n) 2 (residue 2 x) [f x,f (x+1)] = true) : narrow A := by
  simp only [allowed,beq_self_eq_true,ite_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  obtain ⟨⟨⟨d,h⟩,t⟩,m⟩ := g
  have v := (SecondBars.interval u (b x) t 0).1
  have q := SecondBars.length u m
  have r := SecondBars.two u b a L R t (by rwa [← h])
  rw [← h] at r
  unfold residue at d
  exact .inl ⟨x,l+lo n (f x),hi n (f x)-lo n (f x),by norm_num at d;omega,by omega,by omega,r⟩

theorem ordered (u : positive n) (b : bounded f) (a : encodes n l f A)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+(↑(1:ℕ):ℤ), f i = 0)
    (g : allowed (reduce n) 3 (residue 3 x) [f x,f (x+1)] = true) : wide A := by
  simp [allowed] at g
  obtain ⟨⟨⟨_,t⟩,s⟩,m⟩ := g
  rw [SecondBars.order u,SecondBars.order u] at m
  have v := (SecondBars.interval u (b x) t 0).1
  have q := (SecondBars.interval u (b (x+1)) s 0).1
  refine ⟨x,l+lo n (f x),l+lo n (f (x+1)),hi n (f x)-lo n (f x),
    hi n (f (x+1))-lo n (f (x+1)),by omega,by omega,?_,SecondBars.two u b a L R t s⟩
  omega

theorem blocks (u : positive n) (b : bounded f) (a : encodes n l f A)
    (L : ∀ i < x, f i = 0) (R : ∀ i > x+(↑(3:ℕ):ℤ), f i = 0)
    (g : allowed (reduce n) 2 (residue 2 x) [f x,f (x+1),f (x+2),f (x+3)] = true) :
    narrow A := by
  simp [allowed,blockPair] at g
  obtain ⟨⟨⟨d,h⟩,k⟩,⟨⟨⟨t,s⟩,p⟩,q⟩,m⟩ := g
  rw [SecondBars.touch u,SecondBars.touch u] at m
  have e := SecondBars.length u (z:=f x) (by omega)
  have j := SecondBars.length u (z:=f (x+2)) (by omega)
  have r := SecondBars.four u b a L R t s h k
  unfold col at r
  rw [show hi n (f x)-lo n (f x) = 2 by omega,
    show hi n (f (x+2))-lo n (f (x+2)) = 2 by omega,
    show x+3 = x+2+1 by omega] at r
  unfold residue at d
  refine .inr ⟨x,l+lo n (f x),l+lo n (f (x+2)),by norm_num at d;omega,?_,r⟩
  omega

theorem classify (p : w = 2 ∨ w = 3) (d : A.Nonempty) (c : cheap w A) :
    vertical A ∨ (w = 2 ∧ narrow A) ∨ (w = 3 ∧ wide A) := by
  obtain ⟨n,l,f,u,b,a⟩ := SecondLevels.representation p d c
  obtain ⟨x,r,h,k,L,R⟩ := SecondWord.extent d u b a
  have g := SecondWord.shape p c u b a r h k L R
  rcases r with _|(_|(_|(_|r)))
  · exact .inl (SecondBars.one u b a L R)
  · rcases p with rfl|rfl
    · exact .inr (.inl ⟨rfl,paired u b a L R g⟩)
    · exact .inr (.inr ⟨rfl,ordered u b a L R g⟩)
  · simp [word,allowed] at g
  · rcases p with rfl|rfl
    · simp only [word,show x+2+1 = x+3 by omega,show x+1+1 = x+2 by omega] at g
      exact .inr (.inl ⟨rfl,blocks u b a L R g⟩)
    · simp [word,allowed] at g
  · simp [word,allowed] at g

end Dipolar.SecondShapes
