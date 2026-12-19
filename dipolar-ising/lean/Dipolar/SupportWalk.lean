module

public import Dipolar.GridHoles

/-!
# Coding connected supports by a walk

Grow the visited set by inserting an excursion to a new neighbor
and back. An extra stationary step at the beginning and end makes
the code length exactly twice the size. The walk needs no tree data.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPotential Dipolar.GridPath

namespace Dipolar.SupportWalk

abbrev Step := ↥CutSites.moves
def idle : Step := ⟨0,by decide⟩

def visits (a : Site) : List Step → Finset Site
  | [] => {a}
  | d::w => insert a (visits (a+d.val) w)

variable {a b c : Site} {S : Finset Site}

theorem first (a : Site) (l : List Step) : a ∈ visits a l := by
  cases l <;> simp [visits]

theorem height {l : List Step} (h : b ∈ visits a l) :
    a.2 - l.length ≤ b.2 ∧ b.2 ≤ a.2 + l.length := by
  induction l generalizing a with
  | nil =>
    simp [visits] at h
    simp [h]
  | cons d l ih =>
    have v := d.property
    simp only [CutSites.moves,mem_product,mem_Icc] at v
    rw [visits,mem_insert] at h
    rw [List.length_cons]
    rcases h with rfl|k
    · omega
    · have u := ih k
      simp only [Prod.snd_add] at u
      omega

theorem insert_step {l : List Step} (h : b ∈ visits a l) (v : close b c) :
    ∃ w : List Step, w.length = l.length+2 ∧ visits a w = insert c (visits a l) := by
  have detour (l : List Step) :
      ∃ w : List Step, w.length = l.length+2 ∧ visits b w = insert c (visits b l) := by
    refine ⟨⟨c-b,v⟩::⟨b-c,swap v⟩::l,rfl,?_⟩
    simp only [visits,add_sub_cancel]
    rw [insert_comm,insert_eq_of_mem (first b l)]
  induction l generalizing a with
  | nil =>
    simp [visits] at h
    exact h ▸ detour []
  | cons d l ih =>
    rw [visits,mem_insert] at h
    rcases h with rfl|e
    · exact detour _
    obtain ⟨w,p,q⟩ := ih e
    exact ⟨d::w,by simp [p],by rw [visits,q,visits,insert_comm]⟩

theorem grow (u : connected S) (h : a ∈ S) (l : List Step) (b : visits a l ⊆ S)
    (e : l.length = 2*(visits a l).card) :
    ∃ w : List Step, w.length = 2*S.card ∧ visits a w = S := by
  suffices v : ∀ n : ℕ, ∀ r : List Step, visits a r ⊆ S → r.length = 2*(visits a r).card →
      S.card ≤ (visits a r).card + n → ∃ w : List Step, w.length = 2*S.card ∧ visits a w = S from
    v S.card l b e (by omega)
  intro n
  induction n with
  | zero =>
    intro r p x y
    have j := eq_of_subset_of_card_le p (by omega)
    rw [j] at x
    exact ⟨r,x,j⟩
  | succ n ih =>
    intro r p x y
    by_cases d : S ⊆ visits a r
    · have g := Subset.antisymm p d
      rw [g] at x
      exact ⟨r,x,g⟩
    obtain ⟨i,m,k⟩ := not_subset.mp d
    obtain ⟨j,t,_,z,g,f,v,_⟩ := Link.cross (u _ h _ m) (Q := fun x => x ∈ visits a r) (first ..) k
    obtain ⟨w,b,l⟩ := insert_step g v
    have size : (visits a w).card = (visits a r).card + 1 := by rw [l,card_insert_of_notMem f]
    exact ih w (l ▸ insert_subset z p) (by omega) (by omega)

theorem code (u : connected S) (h : a ∈ S) :
    ∃ w : List Step, w.length = 2*S.card ∧ visits a w = S := by
  have b : visits a [idle,idle] = {a} := by simp [visits,idle]
  exact grow u h [idle,idle] (by rw [b]; exact singleton_subset_iff.mpr h)
    (by rw [b]; simp)

end Dipolar.SupportWalk
