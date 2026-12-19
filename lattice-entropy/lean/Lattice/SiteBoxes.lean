module

public import Lattice.FejerSymbolBoxes
public import Lattice.LocalRule

/-!
# Følner boxes in the integer lattice

The complement of the difference count in the Fejér averaging kernel
is precisely the crossing count for a displacement. A finite list of
displacements therefore sees a vanishing fraction of boundary sites.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Finset
open scoped Classical
open Lattice.Crystal
open Lattice.FejerSymbol (box box_nonempty)
namespace Lattice.SiteBoxes

variable {d : Type*} [Fintype d]

lemma card_pos (n : ℕ) : 0 < (box d n).card :=
  Finset.card_pos.mpr (box_nonempty n)

private lemma multiplicity_inside (B : Finset (d → ℤ)) (h : d → ℤ) :
    FejerSymbol.multiplicity B h = (B.filter (fun i => i+h ∈ B)).card := by
  unfold FejerSymbol.multiplicity
  rw [Finset.product_eq_sprod]
  apply Finset.card_bij (fun ij _ => ij.2)
  · intro ij hij
    rw [Finset.mem_filter, Finset.mem_product] at hij
    have he : ij.2+h = ij.1 := by rw [← hij.2]; abel
    exact Finset.mem_filter.mpr ⟨hij.1.2, he ▸ hij.1.1⟩
  · intro a ha b hb he
    rw [Finset.mem_filter, Finset.mem_product] at ha hb
    have aeq : a.1 = a.2+h := by rw [← ha.2]; abel
    have beq : b.1 = b.2+h := by rw [← hb.2]; abel
    exact Prod.ext (by rw [aeq,beq,he]) he
  · intro v hv
    obtain ⟨hv1,hv2⟩ := Finset.mem_filter.mp hv
    refine ⟨(v+h,v), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv2,hv1⟩, by
      funext i
      change v i+h i-v i = h i
      omega⟩

lemma crossings_complement (B : Finset (d → ℤ)) (h : d → ℤ) :
    crossings B h + FejerSymbol.multiplicity B h = B.card := by
  rw [multiplicity_inside]
  unfold crossings
  have dis : Disjoint (B.filter (fun i => i+h ∉ B)) (B.filter (fun i => i+h ∈ B)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [← Finset.card_union_of_disjoint dis]
  congr 1
  ext i
  simp only [Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (⟨hi,_⟩ | ⟨hi,_⟩) <;> exact hi
  · intro hi
    by_cases hx : i+h ∈ B
    · exact Or.inr ⟨hi,hx⟩
    · exact Or.inl ⟨hi,hx⟩

def ratio (n : ℕ) (h : d → ℤ) : ℝ :=
  (crossings (box d n) h : ℝ) / ((box d n).card : ℝ)

theorem ratio_bounds (n : ℕ) (h : d → ℤ) : ratio n h ∈ Set.Icc 0 1 := by
  have hc : 0 < ((box d n).card : ℝ) := by exact_mod_cast card_pos (d := d) n
  unfold ratio
  exact ⟨by positivity, (div_le_one hc).2 (by
    exact_mod_cast (show crossings (box d n) h ≤ (box d n).card from Finset.card_filter_le _ _))⟩

theorem ratio_eq_weight (n : ℕ) (h : d → ℤ) :
    ratio n h = 1 - FejerSymbol.weight n h := by
  have hc : 0 < ((box d n).card : ℝ) := by exact_mod_cast card_pos (d := d) n
  have he : (crossings (box d n) h : ℝ) +
      (FejerSymbol.multiplicity (box d n) h : ℝ) = ((box d n).card : ℝ) := by
    exact_mod_cast crossings_complement (box d n) h
  unfold ratio FejerSymbol.weight
  field_simp
  linarith

theorem crossing_limit (h : d → ℤ) :
    Tendsto (fun n : ℕ => (crossings (box d n) h : ℝ) / ((box d n).card : ℝ))
      atTop (𝓝 0) := by
  have e := (FejerSymbol.weight_limit h).const_sub (1:ℝ)
  have e' : Tendsto (fun n => 1 - FejerSymbol.weight n h) atTop (𝓝 0) := by simpa using e
  exact e'.congr fun n => (ratio_eq_weight n h).symm

private lemma edge_eq (B N : Finset (d → ℤ)) :
    LocalRule.edge B N = N.biUnion (fun h => B.filter (fun i => i+h ∉ B)) := by
  ext i
  simp only [LocalRule.edge, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hi,hbad⟩
    obtain ⟨h,hn⟩ := not_forall.mp hbad
    have hN : h ∈ N := by
      by_contra hv
      exact hn (fun hh => False.elim (hv hh))
    exact ⟨h,hN,hi,fun hb => hn (fun _ => hb)⟩
  · rintro ⟨h,hN,hi,hh⟩
    exact ⟨hi, fun hall => hh (hall h hN)⟩

theorem edge_card_bound (B N : Finset (d → ℤ)) :
    (LocalRule.edge B N).card ≤ ∑ h ∈ N, crossings B h := by
  rw [edge_eq]
  exact Finset.card_biUnion_le ..

theorem edge_limit (N : Finset (d → ℤ)) :
    Tendsto (fun n : ℕ => ((LocalRule.edge (box d n) N).card : ℝ) / ((box d n).card : ℝ))
      atTop (𝓝 0) := by
  have hp (A : Finset (d → ℤ)) :
      Tendsto (fun n : ℕ => ∑ h ∈ A, ratio n h) atTop (𝓝 0) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert h A hi ih =>
      simpa [Finset.sum_insert hi,ratio] using (crossing_limit h).add ih
  refine squeeze_zero (fun n => by positivity) ?_ (hp N)
  intro n
  have hc : 0 ≤ ((box d n).card : ℝ) := by positivity
  simp only [ratio]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast edge_card_bound (box d n) N) hc

#print axioms crossing_limit
#print axioms edge_limit

end Lattice.SiteBoxes
