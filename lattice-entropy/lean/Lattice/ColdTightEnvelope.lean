module

public import Lattice.ColdTightAlgebra

/-!
# Common coefficient envelopes imply tightness

Square summability of the envelope suffices. The translated tail is
bounded by the corresponding tail of one fixed ℓ² vector.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical InnerProductSpace lp ENNReal
namespace Lattice.ColdTight

open Lattice.LatticeFourier (Torus basis)
open Lattice.SiteMask (Space mask mask_apply mask_compl)

variable {d : Type*} [Fintype d]

def envelopeVector (w : Index d → ℝ) (hw : ∀ h, 0≤w h) (hs : Summable (fun h => w h ^ 2)) : Space (Index d) :=
  ⟨fun h => (w h:ℂ), (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Complex.norm_real,Real.norm_of_nonneg (hw _)] using hs)⟩

omit [Fintype d] in
theorem envelopeVector_apply (w : Index d → ℝ) (hw : ∀ h, 0≤w h) (hs : Summable (fun h => w h ^ 2))
    (i : Index d) : envelopeVector w hw hs i = (w i:ℂ) := rfl

omit [Fintype d] in
theorem lp_square_sum (v : Space (Index d)) : ‖v‖^2 = ∑' i, ‖v i‖^2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) v
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

omit [Fintype d] in
theorem lp_square_summable (v : Space (Index d)) : Summable (fun i => ‖v i‖^2) := by
  have h := (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp (lp.memℓp v)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

theorem tail_envelope_bound (v : Torus d) (j : Index d) (S : Finset (Index d))
    (w : Index d → ℝ) (hw : ∀ h, 0≤w h) (hs : Summable (fun h => w h^2))
    (h : ∀ i : Index d, ‖⟪basis d i,v⟫_ℂ‖ ≤ w (i-j)) :
    ‖localTail S j v‖ ≤ ‖mask (S : Set (Index d))ᶜ (envelopeVector w hw hs)‖ := by
  let y := mask (window S j)ᶜ ((basis d).repr v)
  let z := mask (S : Set (Index d))ᶜ (envelopeVector w hw hs)
  rw [localTail,maskOp_apply,(basis d).repr.symm.norm_map]
  change ‖y‖≤‖z‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lp_square_sum y,lp_square_sum z,← (Equiv.addLeft j).tsum_eq (fun i => ‖y i‖^2)]
  apply Summable.tsum_le_tsum
  · intro i
    change ‖y (j+i)‖^2 ≤ ‖z i‖^2
    have he : j+i ∈ (window S j)ᶜ ↔ i∉S := by simp [window]
    simp only [y,z,mask_apply,he,Set.mem_compl_iff,Finset.mem_coe]
    by_cases hi : i∈S
    · simp [hi]
    · simp only [hi,not_false_eq_true,ite_true,envelopeVector_apply,Complex.norm_real,Real.norm_of_nonneg (hw i)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have h' := h (j+i)
      rw [HilbertBasis.repr_apply_apply]
      simpa only [add_sub_cancel_left] using h'
  · exact (Equiv.addLeft j).summable_iff.mpr (lp_square_summable y)
  · exact lp_square_summable z

theorem tight_square_envelope (F : Set (Op d)) (hF : ∀ A∈F, ‖A‖≤1)
    (w : Index d → ℝ) (hw : ∀ h, 0≤w h) (hs : Summable (fun h => w h^2))
    (h : ∀ A∈F, ∀ i j : Index d, ‖⟪basis d i,A (basis d j)⟫_ℂ‖≤w (i-j)) : Tight F := by
  refine ⟨hF,fun ε hε => ?_⟩
  let x := envelopeVector w hw hs
  obtain ⟨S,hS⟩ := Lattice.SiteMask.exists_finset_approx x hε
  refine ⟨S,fun A hA j => (tail_envelope_bound _ j S w hw hs (fun i => h A hA i j)).trans ?_⟩
  rw [mask_compl,sub_apply,one_apply_eq_self]
  exact hS.le

omit [Fintype d] in
theorem square_summable_of_summable (w : Index d → ℝ) (hw : ∀ h, 0≤w h) (hs : Summable w) :
    Summable (fun h => w h^2) := by
  refine Summable.of_nonneg_of_le (fun h => sq_nonneg (w h)) ?_ (hs.mul_left (∑' i, w i))
  intro i
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum i (fun _ _ => hw _)) (hw i)

theorem tight_envelope (F : Set (Op d)) (hF : ∀ A∈F, ‖A‖≤1)
    (w : Index d → ℝ) (hw : ∀ h, 0≤w h) (hs : Summable w)
    (h : ∀ A∈F, ∀ i j : Index d, ‖⟪basis d i,A (basis d j)⟫_ℂ‖≤w (i-j)) : Tight F :=
  tight_square_envelope F hF w hw (square_summable_of_summable w hw hs) h

end Lattice.ColdTight
