module

public import Lattice.BadTranslate

/-!
# Translation of volume deficits and lattice samples

Spatial translation moves any sampling phase to a zero-phase cut.
Integer lattice translations change only the labels of the crossing
pairs and preserve the crossing count exactly.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Pointwise Classical
open Lattice.Crystal (latticeCast crossings unitCell)
open Lattice.Sampling (volumeLoss)
open Lattice.ConvexSample (sites sampled)
namespace Lattice.BadTranslate

variable {d : Type*} [Fintype d]

omit [Fintype d] in
theorem zero_cell : (0 : d → ℝ) ∈ unitCell := by
  intro i _
  exact ⟨le_rfl,zero_lt_one⟩

theorem sites_phase {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D) (L : ℝ) (c : d → ℝ)
    (A : Finset (d → ℤ)) (hA : ∀ m, m∈A ↔ latticeCast m+L•c∈L•D) :
    A = sites (bounded_shift bnd c) L 0 := by
  ext m
  rw [hA m,sampled (bounded_shift bnd c) L 0 zero_cell m,add_zero,scale_shift]
  rfl

theorem volumeLoss_shift (D : Set (d → ℝ)) (c : d → ℝ) (h : d → ℤ) :
    volumeLoss (shift D c) h = volumeLoss D h := by
  have he : shift D c \ (fun x => latticeCast h + x) ⁻¹' shift D c =
      (fun x => x+c) ⁻¹' (D \ (fun x => latticeCast h + x) ⁻¹' D) := by
    ext x
    simp only [shift,Set.mem_sdiff,Set.mem_ofPred_eq,Set.mem_preimage,add_assoc]
  rw [volumeLoss,volumeLoss,he,measure_preimage_add_right]

theorem volumeLoss_scaled_shift (D : Set (d → ℝ)) (L : ℝ) (c : d → ℝ) (h : d → ℤ) :
    volumeLoss (L • shift D c) h = volumeLoss (L • D) h := by
  rw [scale_shift,volumeLoss_shift]

section Finite

variable {G : Type*} [AddCommGroup G]

def translateSample (A : Finset G) (k : G) : Finset G := A.map (Equiv.addRight (-k)).toEmbedding

theorem mem_translateSample (A : Finset G) (k i : G) : i∈translateSample A k ↔ i+k∈A := by
  rw [translateSample,Finset.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    change a + -k = i at he
    rw [← he,add_assoc,neg_add_cancel,add_zero]
    exact ha
  · intro hi
    refine ⟨i+k,hi,?_⟩
    change i+k+-k=i
    rw [add_assoc,add_neg_cancel,add_zero]

theorem crossings_translateSample [DecidableEq G] (A : Finset G) (k h : G) :
    crossings (translateSample A k) h = crossings A h := by
  have he : (translateSample A k).filter (fun i => i+h∉translateSample A k) =
      translateSample (A.filter (fun i => i+h∉A)) k := by
    ext i
    simp only [Finset.mem_filter,mem_translateSample,add_right_comm i h k]
  rw [crossings,crossings,he,translateSample,Finset.card_map]

end Finite

theorem shifted_sample (D : Set (d → ℝ)) (L : ℝ) (s : d → ℝ) (k : d → ℤ)
    (A : Finset (d → ℤ)) (hA : ∀ i, i∈A ↔ latticeCast i+s∈L•D) :
    ∃ B : Finset (d → ℤ),
      (∀ i, i∈B ↔ latticeCast i+(s+latticeCast k)∈L•D) ∧
      ∀ h, crossings B h = crossings A h := by
  refine ⟨translateSample A k,fun i => ?_,crossings_translateSample A k⟩
  rw [mem_translateSample,hA (i+k),map_add,add_assoc,add_comm (latticeCast k) s]

end Lattice.BadTranslate
