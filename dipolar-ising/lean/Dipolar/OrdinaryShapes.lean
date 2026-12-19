module

public import Dipolar.OrdinaryTie

/-!
# Single spins and the two diagonal orientations

The anchor is always a reversed site. For a diagonal it is the
left endpoint, including when the other endpoint lies below it.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal)
open Dipolar.TiedBackground (widths mid)
open Dipolar.StripeStrip Dipolar.StripShape
open Dipolar.StencilReading (value)
open Dipolar.FirstBand (s)
open Dipolar.LimitEnergy (spinCost)
open Dipolar.GibbsEnergy (config)
open Thermal.StripeSignal (stripe)
open scoped Classical
open Dipolar.OrdinaryTie
namespace Dipolar.OrdinaryShapes

def offset (b : Bool) : Site := (1,if b then (-1:ℤ) else 1)

def sites (a : Site) : Option Bool → Finset Site
  | none => {a}
  | some b => {a,a+offset b}

def change (x : Config) (a : Site) (t : Option Bool) : Config :=
  fun i => if i ∈ sites a t then !x i else x i

def across (h : ℕ) (a : Site) := (window h).phase a.1 ≠ 1

def allowed (h : ℕ) (a : Site) (t : Option Bool) := t = none ∨ across h a

variable {h : ℕ} {a i : Site} {t : Option Bool} {x y : Config} {D : Finset Site}

theorem anchor (a : Site) (t : Option Bool) : a ∈ sites a t := by cases t <;> simp [sites]

theorem different : change x a t i ≠ x i ↔ i ∈ sites a t := by
  by_cases v : i ∈ sites a t <;> simp [change,v]

theorem equal (r : reversal x y (sites a t)) : y = change x a t := by
  funext i
  have e := r i
  cases u : x i <;> cases v : y i <;> simp [u,v] at e <;> simp [change,u,e]

theorem identify {b : Site} {z : Option Bool} (p : change x a t = change x b z) :
    a = b ∧ t = z := by
  have e : sites a t = sites b z := by
    ext i
    rw [← different (x := x),p,different]
  have s := anchor a t
  have r := anchor b z
  rw [e] at s
  rw [← e] at r
  have q : a = b := by
    cases t <;> cases z <;> simp only [sites,mem_insert,mem_singleton,offset,Prod.ext_iff,
      Prod.fst_add,Prod.snd_add] at s r ⊢ <;> omega
  subst b
  refine ⟨rfl,?_⟩
  cases t with
  | none =>
    cases z with
    | none => rfl
    | some j =>
      have o : a+offset j ∈ sites a none := e.symm ▸ (by simp [sites])
      simp [sites,offset,Prod.ext_iff] at o
  | some i =>
    have o : a+offset i ∈ sites a z := e ▸ (by simp [sites])
    cases z with
    | none => simp [sites,offset,Prod.ext_iff] at o
    | some j => cases i <;> cases j <;> simp [sites,offset,Prod.ext_iff] at o ⊢

theorem read (p : Site) :
    place p (decode [1]) = sites p none ∧
    place p (decode [1,2]) = sites p (some false) ∧
    place p (decode [2,1]) = sites (p+(0,1)) (some true) := by
  have a : decode [1] = {0} := by decide
  have b : decode [1,2] = {0,(1,1)} := by decide
  have c : decode [2,1] = {(0,1),(1,0)} := by decide
  have d : p + (0,1) + offset true = p + (1,0) := by
    rw [add_assoc]; congr 1
  rw [a,b,c]
  simp [place,sites,d,show offset false = (1,1) by rfl]

theorem classified (v : widths h) (g : Agrees D (phase h) y) (z : y ≠ phase h)
    (e : difference (s 1) D (phase h) y ≤ 12/5) :
    ∃ a t, allowed h a t ∧ y = change (phase h) a t := by
  let R := D.filter fun i => y i ≠ phase h i
  have b : reversal (phase h) y R := by
    intro i
    rw [show i ∈ R ↔ _ from mem_filter]
    exact ⟨fun k => ⟨by_contra fun w => k (g _ w),k⟩,And.right⟩
  have n : R.Nonempty := by
    by_contra t
    exact z (funext fun i => not_ne_iff.mp fun w => t ⟨i,(b i).mp w⟩)
  obtain ⟨p,t,q,m⟩ := StripPrices.only (stencil v) (member v) (field v) g b n e
  rw [m] at b
  rcases q with rfl|⟨k,rfl|rfl⟩
  · rw [(read p).1] at b
    exact ⟨_,none,Or.inl rfl,equal b⟩
  · rw [(read p).2.1] at b
    exact ⟨_,_,Or.inr k,equal b⟩
  rw [(read p).2.2] at b
  exact ⟨_,_,Or.inr (by simpa [across] using k),equal b⟩

end Dipolar.OrdinaryShapes
