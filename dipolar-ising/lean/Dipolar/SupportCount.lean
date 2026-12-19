module

public import Dipolar.SupportWalk

/-!
# Counting supports through a point of the filled body

Pick a starting cell with the prescribed horizontal coordinate.
The support must also visit the prescribed row, so the vertical
offset of the start has at most 4j+1 choices. Each subsequent step
has at most nine choices.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPath Dipolar.GridOutside Dipolar.SupportWalk

namespace Dipolar.SupportCount

def span (x : Site) (n : ℕ) : Finset ℤ :=
  Icc (x.2 - (2*n:ℕ)) (x.2 + (2*n:ℕ))

theorem offsets (x : Site) (n : ℕ) : (span x n).card ≤ 5^n := by
  have h : (span x n).card = 4*n+1 := by rw [span,Int.card_Icc]; omega
  rw [h]
  clear h
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

def all (x : Site) (n : ℕ) :=
  ((span x n) ×ˢ (univ : Finset (Fin (2*n) → Step))).image
    fun z => visits (x.1,z.1) (List.ofFn z.2)

theorem price (x : Site) (n : ℕ) : (all x n).card ≤ 405^n := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Step = 9 by rw [Fintype.card_coe]; decide,
    pow_mul,show 405 = 5*(9:ℕ)^2 by decide,mul_pow]
  exact Nat.mul_le_mul_right _ (offsets ..)

theorem admits {x : Site} {S : Finset Site} (u : connected S) (p : x ∈ fill S) :
    S ∈ all x S.card := by
  obtain ⟨j,k⟩ := mem_product.mp (inside (GridOutside.mem.mp p))
  obtain ⟨a,h,e⟩ := mem_image.mp j
  obtain ⟨b,g,f⟩ := mem_image.mp k
  obtain ⟨w,d,r⟩ := code u h
  have v := height (l := w) (a := a) (b := b) (r.symm ▸ g)
  rw [f,d] at v
  have l : a.2 ∈ span x S.card := by rw [span,mem_Icc]; omega
  have existsWord : ∃ t : Fin (2*S.card) → Step, List.ofFn t = w := by
    generalize 2*S.card = n at *
    subst n
    exact ⟨w.get,List.ofFn_get w⟩
  obtain ⟨t,y⟩ := existsWord
  exact mem_image.mpr ⟨(a.2,t),mem_product.mpr ⟨l,mem_univ _⟩,
    by simp only [y,← e,Prod.mk.eta,r]⟩

theorem count {I : Type*} (shape : I → Finset Site) (x : Site) (n K : ℕ) (T : Finset I)
    (h : ∀ g ∈ T, connected (shape g) ∧ x ∈ fill (shape g) ∧ (shape g).card = n)
    (d : ∀ S, (T.filter fun g => shape g = S).card ≤ K^n) :
    T.card ≤ (405*K)^n := by
  have a (g : I) (v : g ∈ T) : shape g ∈ all x n := by
    obtain ⟨u,p,k⟩ := h g v
    rw [← k]
    exact admits u p
  calc
    T.card = ∑ S ∈ all x n, (T.filter fun g => shape g = S).card := by
      simpa using (sum_fiberwise_of_maps_to a (fun _ => (1:ℕ))).symm
    _ ≤ ∑ _ ∈ all x n, K^n := sum_le_sum (fun S _ => d S)
    _ ≤ (405*K)^n := by
      rw [sum_const,smul_eq_mul,mul_pow]
      exact Nat.mul_le_mul_right _ (price ..)

end Dipolar.SupportCount
