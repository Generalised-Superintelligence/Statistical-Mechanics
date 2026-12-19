module

public import Dipolar.StaggeredBands

/-!
# Short boundaries in the square lattice

Each occupied row has an easternmost point and each occupied
column a northernmost one. Three or fewer exits in these two
directions force a singleton or an adjacent pair.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground (phase)
open Dipolar.GibbsStability (exchange)
open scoped Classical
open Dipolar.EdgeBoundary (exits)
namespace Dipolar.ExitCount

def count (D : Finset Site) := (exits D east).card + (exits D north).card

variable {D : Finset Site}

theorem hits (D : Finset Site) (v : Site) (f g : Site → ℤ)
    (a : ∀ i, f (i+v) = f i) (b : ∀ i, g i < g (i+v)) :
    (D.image f).card ≤ (exits D v).card := by
  have s : D.image f ⊆ (exits D v).image f := by
    intro k z
    obtain ⟨x,h,e⟩ := mem_image.mp z
    have r : (D.filter (fun i => f i = k)).Nonempty := ⟨x,mem_filter.mpr ⟨h,e⟩⟩
    obtain ⟨m,j,w⟩ := exists_max_image _ g r
    obtain ⟨u,l⟩ := mem_filter.mp j
    refine mem_image.mpr ⟨m,mem_filter.mpr ⟨u,?_⟩,l⟩
    intro t
    exact (b m).not_ge (w _ (mem_filter.mpr ⟨t,(a m).trans l⟩))
  exact (card_le_card s).trans card_image_le

theorem axes (D : Finset Site) : (D.image Prod.fst).card + (D.image Prod.snd).card ≤ count D := by
  have h := hits D east Prod.snd Prod.fst (by simp [east]) (by simp [east])
  have k := hits D north Prod.fst Prod.snd (by simp [north]) (by simp [north])
  rw [count,add_comm (exits D east).card]
  exact Nat.add_le_add k h

theorem small (p : count D < 4) : D.card ≤ 2 := by
  have e : D ⊆ D.image Prod.fst ×ˢ D.image Prod.snd :=
    fun i k => mem_product.mpr ⟨mem_image_of_mem Prod.fst k,mem_image_of_mem Prod.snd k⟩
  have t := card_le_card e
  rw [card_product] at t
  have u := axes D
  have r : (D.image Prod.fst).card ≤ 3 := by omega
  interval_cases (D.image Prod.fst).card <;> omega

theorem pair (p : count D < 4) (c : D.card = 2) :
    ∃ i, D = {i,i+east} ∨ D = {i,i+north} := by
  have h (a : Site) (v : (exits D a).card < D.card) (z : a ≠ 0) : ∃ i, D = {i,i+a} := by
    have s : ∃ i ∈ D, i+a ∈ D := by
      by_contra! q
      have e : exits D a = D := filter_true_of_mem q
      rw [e] at v
      exact lt_irrefl _ v
    obtain ⟨i,r,t⟩ := s
    have f : i ≠ i+a := fun k => z (add_left_cancel (k.symm.trans (add_zero _).symm))
    refine ⟨i,(eq_of_subset_of_card_le (show ({i,i+a}:Finset Site) ⊆ D by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨r,t⟩) ?_).symm⟩
    rw [c,card_pair f]
  unfold count at p
  by_cases b : (exits D east).card < D.card
  · obtain ⟨i,r⟩ := h east b (by decide)
    exact ⟨i,.inl r⟩
  obtain ⟨i,r⟩ := h north (by omega) (by decide)
  exact ⟨i,.inr r⟩

theorem singleton (i : Site) : boxAt i 1 1 = {i} := by
  ext j
  simp only [boxAt,mem_product,mem_Ico,mem_singleton,Prod.ext_iff]
  omega

theorem horizontal (i : Site) : boxAt i 2 1 = {i,i+east} := by
  ext j
  simp only [boxAt,mem_product,mem_Ico,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_add,Prod.snd_add,east]
  omega

theorem vertical (i : Site) : boxAt i 1 2 = {i,i+north} := by
  ext j
  simp only [boxAt,mem_product,mem_Ico,mem_insert,mem_singleton,Prod.ext_iff,Prod.fst_add,Prod.snd_add,north]
  omega

theorem classify (r : D.Nonempty) (p : count D < 4) :
    (∃ i, D = boxAt i 1 1) ∨ (∃ i, D = boxAt i 2 1 ∨ D = boxAt i 1 2) := by
  have t := small p
  have e := card_pos.mpr r
  rcases (show D.card = 1 ∨ D.card = 2 by omega) with z|z
  · simpa only [singleton] using Or.inl (b := ∃ i, D = boxAt i 2 1 ∨ D = boxAt i 1 2)
      (card_eq_one.mp z)
  exact .inr (by simp only [horizontal,vertical]; exact pair p z)

end Dipolar.ExitCount
