module

public import Lattice.ColdOscillationCore

/-!
# Counting all grid membership changes by one refined boundary tube
-/

@[expose] public section
noncomputable section
open Set
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
namespace Lattice.ColdOscillation

variable {d : Type*} [Fintype d] {N : ℕ}

def jumpSites (A B F : Finset (d → ℤ)) : Finset F :=
  Finset.univ.filter (fun m => ¬ (m.val ∈ A ↔ m.val ∈ B))

theorem jump_count {U : Set (d → ℝ)} (bnd : Bornology.IsBounded U) (L : ℝ)
    (hN : 0 < N) {θ φ : d → ℝ} (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell)
    (F W : Finset (d → ℤ))
    (active : ∀ m, ActiveTube.unstable (((N:ℝ)*L) • U) m → m ∈ W) :
    (∑ a : d → Fin N, ((jumpSites (sites bnd L (ColdGrid.offset a θ))
      (sites bnd L (ColdGrid.offset a φ)) F).card:ℝ)) ≤ (W.card:ℝ) := by
  let J := fun a : d → Fin N => jumpSites (sites bnd L (ColdGrid.offset a θ))
    (sites bnd L (ColdGrid.offset a φ)) F
  have u (a : d → Fin N) (m : J a) : ColdGrid.join a m.val.val ∈ W := by
    have j : ¬ (m.val.val ∈ sites bnd L (ColdGrid.offset a θ) ↔
        m.val.val ∈ sites bnd L (ColdGrid.offset a φ)) :=
      (Finset.mem_filter.mp m.prop).2
    have h₁ := (ColdGrid.refined_mem_iff hN bnd L hθ a m.val.val).symm
    have h₂ := (ColdGrid.refined_mem_iff hN bnd L hφ a m.val.val).symm
    rw [h₁,h₂,sampled bnd _ θ hθ,sampled bnd _ φ hφ] at j
    have nt := (ActiveTube.unit_bound θ hθ).trans (show (1:ℝ) ≤ 3 by norm_num)
    have np := (ActiveTube.unit_bound φ hφ).trans (show (1:ℝ) ≤ 3 by norm_num)
    apply active
    by_cases h : latticeCast (ColdGrid.join a m.val.val)+θ ∈ ((N:ℝ)*L) • U
    · exact ⟨θ,φ,nt,np,h,fun hp => j (iff_of_true h hp)⟩
    exact ⟨φ,θ,np,nt,by by_contra hp; exact j (iff_of_false h hp),h⟩
  let f : (Σ a : d → Fin N, ↥(J a)) → ↥W :=
    fun q => ⟨ColdGrid.join q.1 q.2.val.val,u q.1 q.2⟩
  have inj : Function.Injective f := by
    rintro ⟨a,m⟩ ⟨b,n⟩ e
    have h : ColdGrid.join a m.val.val = ColdGrid.join b n.val.val := congrArg Subtype.val e
    have h' := congrArg (ColdGrid.digits hN) h
    simp only [ColdGrid.digits_join hN] at h'
    subst b
    have q := congrArg (ColdGrid.quotient N) h
    simp only [ColdGrid.quotient_join hN] at q
    have z : m=n := Subtype.ext (Subtype.ext q)
    subst n
    rfl
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sigma,Fintype.card_coe] at card
  exact_mod_cast card

end Lattice.ColdOscillation
