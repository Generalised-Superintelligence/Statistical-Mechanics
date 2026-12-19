module

public import Dipolar.CellTest

/-!
# Returning from area cutoffs to one-site spin flips

In a coordinate rectangle every filled body fits as soon as its
support does. The full table is therefore closed under any spin
flip whose window of affected cells fits in the rectangle.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridOutside Dipolar.CellLabels
open Dipolar.SingleBody Dipolar.Enclosed Dipolar.CellScore Dipolar.CellTable
open Dipolar.StripStep
open Thermal Thermal.Specification Thermal.SquareSignal
open scoped Classical
namespace Dipolar.FullCells

variable {A Λ W : Type} [Zero W] {M : CellLabels.System A Λ}
variable {x : Site → A} {q : Λ} {D E : Finset Site}

def closed (D : Finset Site) := rectangle D ⊆ D

theorem contains (S : Finset Site) : S ⊆ rectangle S := by
  intro i e
  exact mem_product.mpr ⟨mem_image_of_mem _ e,mem_image_of_mem _ e⟩

theorem square (S : Finset Site) : closed (rectangle S) := by
  intro i e
  obtain ⟨a,b⟩ := mem_product.mp e
  obtain ⟨x,h,k⟩ := mem_image.mp a
  obtain ⟨y,t,u⟩ := mem_image.mp b
  exact mem_product.mpr ⟨k ▸ (mem_product.mp h).1,u ▸ (mem_product.mp t).2⟩

theorem covers (v : closed D) (a : E ⊆ D) : fill E ⊆ D := by
  intro i h
  have e := GridOutside.inside (GridOutside.mem.mp h)
  exact v (mem_product.mpr ⟨image_mono _ a (mem_product.mp e).1,image_mono _ a (mem_product.mp e).2⟩)

theorem all (u : closed D) (h : legal M x) (b : base M x q D) :
    allowed M q D (D.card+1) x := by
  have p := full b
  refine ⟨h,b,_,p,fun S s => ?_⟩
  have z := covers u ((GridParts.component.mp s).2.2.1.trans (contained p b))
  exact ⟨z,(card_le_card z).trans (Nat.le_succ _)⟩

variable (d : CellTable.Code M State) (P : Weights M W)
variable (Q : Pair Plane) (β : ℝ) (q : Λ) (ref : State)

structure Flips : Prop where
  pin : ∀ i : Plane, ∃ j : Site, ∀ x, legal M x → x j = M.pure q j → d.read x i = ref i
  edit : ∀ i : Plane, ∃ R : Finset Site, ∀ D, R ⊆ D →
    ∀ x, legal M x → base M x q D →
      ∃ y, legal M y ∧ base M y q D ∧ d.read y = Specification.flip i (d.read x) ∧
      score P q y D 0 = score P q x D 0 + 2*β*Specification.row Q i (d.read x)

variable [Fintype A]
variable {d P Q β q ref} (p : Flips d P Q β q ref)
include p

theorem finite (S : Finset Plane) :
    ∃ D : Finset Site, ∀ i ∈ S, ∃ j ∈ D,
      TableLaw.flips (family d P (D.card+1) q D 0) Q β i ∧
      TableLaw.agrees (family d P (D.card+1) q D 0)
        (family d P (D.card+1) q (D.erase j) 0) ref i := by
  choose loc coin using p.pin
  choose R step using p.edit
  let U := S.biUnion (fun i => insert (loc i) (R i))
  let D := rectangle U
  refine ⟨D,fun i e => ?_⟩
  have g : insert (loc i) (R i) ⊆ D := (subset_biUnion_of_mem _ e).trans (contains U)
  have h : R i ⊆ D := (subset_insert ..).trans g
  refine ⟨loc i,g (mem_insert_self ..),?_,?_,?_⟩
  · intro a t
    obtain ⟨x,b,rfl⟩ := (entry d P _ _).mp t
    obtain ⟨y,l,u,z,k⟩ := step i D h x b.1 b.2.1
    refine ⟨(entry d P _ _).mpr ⟨y,all (square U) l u,z⟩,?_⟩
    change score P q (d.write (Specification.flip i (d.read x))) D 0 =
      score P q (d.write (d.read x)) D 0 + _
    rw [← z,d.recover _ l,d.recover _ b.1,k]
  · intro a t
    obtain ⟨x,b,rfl⟩ := (entry d P _ _).mp t
    exact (entry d P _ _).mpr ⟨x,all (square U) b.1
      (fun j v => b.2.1 j (fun y => v (mem_erase.mp y).2)),rfl⟩
  · intro a t
    obtain ⟨x,b,rfl⟩ := (entry d P _ _).mp t
    have k := b.2.1 _ (notMem_erase (loc i) D)
    refine ⟨coin i x b.1 k,?_⟩
    change score P q (d.write (d.read x)) (D.erase (loc i)) 0 ≤
      score P q (d.write (d.read x)) D 0
    rw [d.recover _ b.1,CellScore.part P q x 0 (show {loc i} ⊆ D from singleton_subset_iff.mpr
      (g (mem_insert_self ..))),sdiff_singleton_eq_erase]
    simp [score,single,between,CellScore.row,k,P.label,P.clean,P.vanish]

open Thermal.WeakLimit Thermal.StripeSignal Thermal.Crossing

omit p in
/-- Criterion in terms of compatible windows and isolated contours. -/
theorem corner {u J₀ : ℝ} {h : ℕ} {t : Bool} {F : CellTest.Input M W State}
    (b : CellTest.Estimates F) (hs : ((2:ℕ):ℝ) < u) (temp : 0 < β) (pos : 0 < h)
    (small : 16*η (CellTest.data F) < separation h)
    (physical : ∀ z, |z| ≤ 1 →
      Flips F.d (F.P z) (inversePower hs (shift β J₀ h z)) β (F.rep false) (stripe h t) ∧
      Flips F.d (F.P z) (inversePower hs (shift β J₀ h z)) β (F.rep true) (stripe (h+1) t)) :
    ∃ J, |J-J₀| ≤ 8*η (CellTest.data F)/(β * separation h) ∧
      TunedGibbs.coexist hs β J h t (η (CellTest.data F)) := by
  apply TunedGibbs.kink b.rates (CellTest.tests b) hs (CellTest.base F) temp pos small
  intro z s
  exact ⟨finite (physical z s).1,finite (physical z s).2⟩

end Dipolar.FullCells
