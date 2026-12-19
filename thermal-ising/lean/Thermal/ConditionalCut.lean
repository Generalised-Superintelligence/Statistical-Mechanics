module

public import Thermal.CutWeights
public import Thermal.DistributedTest

/-!
# Conditioning on objects not contained in a region

The induced field is the original source plus one row for each
frozen body. Conditioning does not require the source to be zero.
This lets us test occupation of a whole hull inside a much larger
sample.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut Thermal.HullScore
open Thermal.CutWeights

namespace Thermal.ConditionalCut

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable (G : Model I Γ) (Q D : Finset I) (h : Γ → ℝ) (O : Finset Γ)

def source := h + influence G O

def weight := exp (score G h O) * Z G (free G D O) (source G h O) / Z G Q h

omit [Fintype Γ] [DecidableEq I] [DecidableEq Γ] in
theorem split (A : Finset Γ) : score G h A = score G 0 A + total h A := by
  have v := affine G 0 h 1 A
  rwa [show shift 0 h 1 = h by ext; simp [shift],one_mul] at v

omit [Fintype Γ] [DecidableEq I] in
theorem join {A : Finset Γ} (u : Disjoint O A) :
    score G h (O ∪ A) = score G h O + score G (source G h O) A := by
  have e : total (source G h O) A = total h A + total (influence G O) A := by
    simp [source,total,sum_add_distrib]
  rw [split,HullScore.sum G u,split G h O,split G (source G h O),e,split G (influence G O)]
  unfold total
  rw [sum_union u]
  ring

variable {G Q D O}

theorem conditional (s : D ⊆ Q) (e : (fiber G Q D O).Nonempty) (f : Finset Γ → ℝ) :
    ∑ A ∈ fiber G Q D O, prob G Q h A * f (inner G D A) =
      weight G Q D h O * HullGas.expect G (free G D O) (source G h O) f := by
  rw [reindex s e,HullGas.expect,mul_sum]
  apply sum_congr rfl
  intro B b
  have v := (allowed e).2
  have q := (mem G).mp b
  have a : Disjoint O B := disjoint_left.mpr fun k y t =>
    v k y ((q.1 k t).trans (HullCut.subset ..))
  have z := (positive G (free G D O) (source G h O)).ne'
  rw [prob,join G h _ a,exp_add,weight,prob,(unpack v q).2]
  field_simp

theorem probability (s : D ⊆ Q) (e : (fiber G Q D O).Nonempty) :
    ∑ A ∈ fiber G Q D O, prob G Q h A = weight G Q D h O := by
  simpa only [HullGas.expect,mul_one,unit] using conditional h s e (fun _ => 1)

theorem bound (s : D ⊆ Q) (f : Finset Γ → ℝ) {b : ℝ}
    (v : ∀ O, (fiber G Q D O).Nonempty →
      HullGas.expect G (free G D O) (source G h O) f ≤ b) :
    HullGas.expect G Q h (fun A => f (inner G D A)) ≤ b := by
  let C := (plans G Q).image (outer G D)
  have m : ∀ A ∈ plans G Q, outer G D A ∈ C := fun _ w => mem_image_of_mem _ w
  have e : ∑ A ∈ plans G Q, prob G Q h A * b = b := by rw [← sum_mul,unit,one_mul]
  refine le_trans ?_ e.le
  rw [HullGas.expect,← sum_fiberwise_of_maps_to m,← sum_fiberwise_of_maps_to m (fun A => prob G Q h A*b)]
  apply sum_le_sum
  intro U a
  obtain ⟨A,r,w⟩ := mem_image.mp a
  have t : (fiber G Q D U).Nonempty := ⟨A,mem_filter.mpr ⟨r,w⟩⟩
  change ∑ A ∈ fiber G Q D U, prob G Q h A * f (inner G D A) ≤
    ∑ A ∈ fiber G Q D U, prob G Q h A * b
  rw [conditional h s t,← sum_mul,probability h s t]
  exact mul_le_mul_of_nonneg_left (v U t) (div_nonneg
    (mul_nonneg (exp_pos _).le (positive ..).le) (positive ..).le)

end Thermal.ConditionalCut
