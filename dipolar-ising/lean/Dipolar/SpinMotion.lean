module

public import Dipolar.SquareMotion
public import Dipolar.SpinTable

/-!
# Equivariance of the area cutoff

The proof uses only closure of the label family, the geometric action
on defects, and the equality of the total score with the physical
energy increment. The individual filtered potentials need not have
these symmetries.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GridMotion
open Dipolar.SquareMotion Dipolar.SpinWindow Dipolar.SpinTable
open Dipolar.GibbsEnergy Dipolar.CellLabels Dipolar.Enclosed
open Thermal.SquareSignal Thermal.Cavity
open scoped Classical

namespace Dipolar.SpinMotion

def symmetric (L : Config → Prop) := ∀ g x, L x → L (act g x)

variable {n k : ℕ} {L : Config → Prop} {r : reads L n} {i : Site} {x y : Config}
variable {D : Finset Site} {q a : {x // L x}} (g : Motion)

theorem overlap (e : lift n x i = lift n y i) :
    lift n (act g x) (mapSite g i) = lift n (act g y) (mapSite g i) := by
  funext b
  obtain ⟨u,d⟩ := (linear g).surjective b.val
  have z : u ∈ square n := (cell g n u).mp (d.symm ▸ b.2)
  have w : x (u+i) = y (u+i) := congrFun e ⟨u,z⟩
  simp only [lift,← d,← plus,undo,w]

variable (s : symmetric L)
include s in
theorem regular_move (b : regular (model r) (lift n x) i) :
    regular (model r) (lift n (act g x)) (mapSite g i) := by
  obtain ⟨q,h⟩ := b
  exact ⟨⟨_,s g _ q.property⟩,overlap g h⟩

include s in
theorem regular_iff : regular (model r) (lift n (act g x)) (mapSite g i) ↔
    regular (model r) (lift n x) i := by
  refine ⟨fun p => ?_,regular_move g s⟩
  simpa only [inv,Equiv.symm_apply_apply,SquareMotion.recover] using regular_move (reverse g) s p

include s in
theorem legal (u : act g q.val = a.val) (b : allowed (model r) q D k (lift n x)) :
    allowed (model r) a (carry (mapSite g) D) k (lift n (act g x)) := by
  obtain ⟨_,v,T,m,f⟩ := b
  refine ⟨legal_lift r _,?_,carry (mapSite g) T,?_,GridMotion.budget (graph g) f⟩
  · intro j h
    obtain ⟨i,rfl⟩ := (mapSite g).surjective j
    change _ = lift n a.val _
    rw [← u]
    exact overlap g (v i (mt (GridMotion.mem _).mpr h))
  · intro j
    obtain ⟨i,rfl⟩ := (mapSite g).surjective j
    rw [GridMotion.mem,m i,regular_iff g s]

def move (x : State) := state (act g (config x))

theorem reverse_move (x : State) : move (reverse g) (move g x) = x := by
  rw [move,move,unpack,SquareMotion.recover,pack]

theorem inverse_move (x : State) : move g (move (reverse g) x) = x := by
  rw [move,move,unpack,restore,pack]

variable {W : Type} [Zero W] (P : CellScore.Weights (model r) W)

def table (k : ℕ) (q : {x // L x}) (D : Finset Site) := CellTable.family (code r) P k q D 0

theorem entry (x : State) : x ∈ (table P k q D).states ↔
    allowed (model r) q D k (lift n (config x)) := by
  rw [table,CellTable.entry]
  constructor
  · rintro ⟨y,b,rfl⟩
    change allowed _ q D k ((code r).write ((code r).read y))
    rwa [(code r).recover _ b.1]
  · intro v
    exact ⟨_,v,(output _ _).trans (pack x)⟩

variable {g P} {R : Exponent} {β J : ℝ} (e : exactEnergy R P β J) (u : act g q.val = a.val)

include u s in
theorem maps_to {x : State} (b : x ∈ (table P k q D).states) :
    move g x ∈ (table P k a (carry (mapSite g) D)).states := by
  rw [entry,move,unpack]
  exact legal g s u ((entry _ _).mp b)

include u s in
theorem image (k : ℕ) (D : Finset Site) :
    (table P k a (carry (mapSite g) D)).states = (table P k q D).states.image (move g) := by
  ext x
  rw [mem_image]
  constructor
  · intro b
    refine ⟨_,?_,inverse_move g x⟩
    have v : act (reverse g) a.val = q.val := by rw [← u,SquareMotion.recover]
    have h := maps_to s v b
    rwa [inv,inverse] at h
  · rintro ⟨x,b,rfl⟩
    exact maps_to s u b

include u s e in
theorem weight {x : State} (b : x ∈ (table P k q D).states) :
    (table P k a (carry (mapSite g) D)).score (move g x) = (table P k q D).score x := by
  have d := ((entry _ _).mp (maps_to s u b)).2.1
  have v := ((entry _ _).mp b).2.1
  change CellScore.score P a (lift n (config (move g x))) _ 0 =
    CellScore.score P q (lift n (config x)) _ 0
  rw [e _ _ _ d,e _ _ _ v,move,unpack,← u,energy]

include u s e in
theorem integral (k : ℕ) (D : Finset Site) (f : State → ℝ) :
    ∑ y ∈ (table P k a (carry (mapSite g) D)).states,
      Real.exp ((table P k a (carry (mapSite g) D)).score y) * f y =
    ∑ y ∈ (table P k q D).states, Real.exp ((table P k q D).score y) * f (move g y) := by
  rw [image s u,sum_image (Function.LeftInverse.injective (reverse_move g)).injOn]
  exact sum_congr rfl (fun x b => by rw [weight s e u b])

include u s e in
theorem partition (k : ℕ) (D : Finset Site) :
    mass (table P k a (carry (mapSite g) D)).states (table P k a (carry (mapSite g) D)).score =
    mass (table P k q D).states (table P k q D).score := by
  simpa only [mass,mul_one] using integral s e u k D (fun _ => 1)

include u s e in
theorem logs (k : ℕ) (D : Finset Site) :
    logSum (table P k a (carry (mapSite g) D)) = logSum (table P k q D) := by
  rw [logSum,logSum,partition s e u]

end Dipolar.SpinMotion
