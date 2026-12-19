module

public import Lattice.LayerFactor

/-!
# Fourier splitting along a possibly irrational normal

The lower part shifts the support of a vector towards decreasing
values of the normal homomorphism. Zero frequencies preserve each layer.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open ContinuousLinearMap InnerProductSpace
open NormedSpace (exp)
namespace Lattice.LayerFactor

variable {G : Type*} [AddCommGroup G]

def lower (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) : Operator G :=
  convolution (S.filter fun h => 0 < φ h) w

def tangent (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) : Operator G :=
  convolution (S.filter fun h => φ h = 0) w

def upper (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) : Operator G :=
  convolution (S.filter fun h => φ h < 0) w

theorem filtered_entry (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (p : G → Prop) [DecidablePred p] (i j : G) :
    ⟪point i,convolution (S.filter p) w (point j)⟫_ℂ =
      if p (j-i) then w (j-i) else 0 := by
  simp only [convolution_entry,Finset.mem_filter]
  by_cases h : j-i ∈ S <;> simp [h,outside]

omit [AddCommGroup G] in
theorem adjoint_entry (A : Operator G) (i j : G) :
    ⟪point i,adjoint A (point j)⟫_ℂ = conj ⟪point j,A (point i)⟫_ℂ := by
  rw [adjoint_inner_right]
  exact (inner_conj_symm (A (point i)) (point j)).symm

theorem upper_eq_adjoint (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (hermitian : ∀ h, w (-h) = conj (w h)) :
    adjoint (lower φ S w) = upper φ S w := by
  apply ext_entries
  intro i j
  rw [adjoint_entry,lower,upper,filtered_entry _ _ outside,filtered_entry _ _ outside]
  simp only [show i-j = -(j-i) by abel,map_neg,neg_pos,hermitian]
  split <;> simp_all

theorem tangent_selfAdjoint (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (hermitian : ∀ h, w (-h) = conj (w h)) :
    adjoint (tangent φ S w) = tangent φ S w := by
  apply ext_entries
  intro i j
  rw [adjoint_entry,tangent,filtered_entry _ _ outside,filtered_entry _ _ outside]
  simp only [show i-j = -(j-i) by abel,map_neg,neg_eq_zero,hermitian]
  split <;> simp_all

theorem split (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) :
    convolution S w = upper φ S w + tangent φ S w + lower φ S w := by
  apply ext_entries
  intro i j
  rw [convolution_entry,add_apply,add_apply,inner_add_right,inner_add_right,
    upper,tangent,lower,filtered_entry _ _ outside,filtered_entry _ _ outside,
    filtered_entry _ _ outside]
  have he : (if j-i ∈ S then w (j-i) else 0) = w (j-i) := by
    by_cases h : j-i ∈ S <;> simp [h,outside]
  rw [he]
  rcases lt_trichotomy (φ (j-i)) 0 with h|h|h
  · simp only [h,h.ne,not_lt.mpr h.le,ite_true,ite_false,add_zero]
  · simp only [h,lt_irrefl,ite_true,ite_false,zero_add,add_zero]
  · simp only [h,h.ne.symm,not_lt.mpr h.le,ite_true,ite_false,zero_add]

omit [AddCommGroup G] in
theorem scaled_commute {A B : Operator G} (h : Commute A B) (z c : ℂ) :
    Commute (z • A) (c • B) := by
  change (z • A) * (c • B) = (c • B) * (z • A)
  simp only [ContinuousLinearMap.mul_def,smul_comp,comp_smul,smul_smul]
  rw [← ContinuousLinearMap.mul_def,← ContinuousLinearMap.mul_def,h.eq,mul_comm z c]

theorem exp_split (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (hermitian : ∀ h, w (-h) = conj (w h)) (z : ℂ) :
    exp (z • convolution S w) =
      exp (z • adjoint (lower φ S w)) * exp (z • tangent φ S w) * exp (z • lower φ S w) := by
  let _ : NormedAlgebra ℚ (Operator G) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [split φ S w outside,upper_eq_adjoint φ S w outside hermitian]
  -- The three frequency pieces commute on the full space.
  have a : Commute (upper φ S w) (tangent φ S w) := convolution_commute _ _ _ _
  have b : Commute (upper φ S w) (lower φ S w) := convolution_commute _ _ _ _
  have c : Commute (tangent φ S w) (lower φ S w) := convolution_commute _ _ _ _
  simp only [smul_add]
  rw [NormedSpace.exp_add_of_commute ((scaled_commute b z z).add_left (scaled_commute c z z)),
    NormedSpace.exp_add_of_commute (scaled_commute a z z)]

end Lattice.LayerFactor
