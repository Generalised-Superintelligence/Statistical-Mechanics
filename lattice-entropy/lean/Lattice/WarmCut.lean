module

public import Lattice.SiteMask
public import Lattice.LatticeFourier

/-!
# Orthogonal cuts of a bounded lattice operator

The two blocks of a cut occupy complementary sets of coordinates,
so their combination has the same contraction bound as the original
operator.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical lp InnerProductSpace
namespace Lattice.WarmCut

open Lattice.SiteMask

universe u
abbrev Operator (G : Type u) := Space G →L[ℂ] Space G
variable {G : Type u}

def trim (U : Set G) (X : Operator G) : Operator G := mask U * X * mask U

def splitAt (E : Finset G) (X : Operator G) : Operator G :=
  trim (E : Set G) X + trim (E : Set G)ᶜ X

theorem mask_adjoint (U : Set G) : (mask U).adjoint = mask U := SiteMask.selfAdjoint U

theorem mask_mul (U V : Set G) : mask U * mask V = mask (U ∩ V) := mask_comp U V

theorem mask_mul_comm (U V : Set G) : mask U * mask V = mask V * mask U := by
  rw [mask_mul,mask_mul,Set.inter_comm]

theorem mask_orthogonal (U : Set G) (x y : Space G) : ⟪mask U x,mask Uᶜ y⟫_ℂ = 0 := by
  rw [← adjoint_inner_right,mask_adjoint]
  change ⟪x,(mask U * mask Uᶜ) y⟫_ℂ = 0
  rw [mask_mul,Set.inter_compl_self,mask_empty,zero_apply,inner_zero_right]

theorem mask_partition (U : Set G) (x : Space G) : mask U x + mask Uᶜ x = x := by
  rw [mask_compl,sub_apply,one_apply_eq_self,add_sub_cancel]

theorem mask_square_norm (U : Set G) (x : Space G) : ‖mask U x‖^2+‖mask Uᶜ x‖^2 = ‖x‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (mask_orthogonal U x x)
  rw [mask_partition] at h
  simpa only [pow_two] using h.symm

theorem trim_selfAdjoint (U : Set G) {X : Operator G} (hX : IsSelfAdjoint X) : IsSelfAdjoint (trim U X) := by
  change star (mask U*X*mask U) = mask U*X*mask U
  change star X = X at hX
  rw [star_mul,star_mul,hX,ContinuousLinearMap.star_eq_adjoint,mask_adjoint,mul_assoc]

theorem split_selfAdjoint (E : Finset G) {X : Operator G} (hX : IsSelfAdjoint X) : IsSelfAdjoint (splitAt E X) := by
  change adjoint (trim (E : Set G) X + trim (E : Set G)ᶜ X) =
    trim (E : Set G) X + trim (E : Set G)ᶜ X
  rw [map_add,show adjoint (trim (E : Set G) X) = trim (E : Set G) X from trim_selfAdjoint _ hX,
    show adjoint (trim (E : Set G)ᶜ X) = trim (E : Set G)ᶜ X from trim_selfAdjoint _ hX]

theorem trim_apply (U : Set G) (X : Operator G) (x : Space G) : trim U X x = mask U (X (mask U x)) := rfl

theorem trim_bound (U : Set G) (X : Operator G) {ρ : ℝ} (hX : ‖X‖≤ρ) : ‖trim U X‖≤ρ := by
  apply opNorm_le_bound _ ((norm_nonneg X).trans hX)
  intro x
  rw [trim_apply]
  exact (contract U _).trans ((X.le_of_opNorm_le hX _).trans
    (mul_le_mul_of_nonneg_left (contract U x) ((norm_nonneg X).trans hX)))

theorem split_bound (E : Finset G) (X : Operator G) {ρ : ℝ} (hX : ‖X‖≤ρ) : ‖splitAt E X‖≤ρ := by
  have hρ := (norm_nonneg X).trans hX
  apply opNorm_le_bound _ hρ
  intro x
  have h1 : ‖trim (E : Set G) X x‖ ≤ ρ * ‖mask (E : Set G) x‖ :=
    (contract _ _).trans (X.le_of_opNorm_le hX _)
  have h2 : ‖trim (E : Set G)ᶜ X x‖ ≤ ρ * ‖mask (E : Set G)ᶜ x‖ :=
    (contract _ _).trans (X.le_of_opNorm_le hX _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp
  have he : ‖trim (E : Set G) X x+trim (E : Set G)ᶜ X x‖^2 =
      ‖trim (E : Set G) X x‖^2+‖trim (E : Set G)ᶜ X x‖^2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (mask_orthogonal (E : Set G) (X (mask (E : Set G) x)) (X (mask (E : Set G)ᶜ x)))
    simpa only [pow_two,trim_apply] using h
  rw [splitAt,add_apply,he]
  calc
    _ ≤ (ρ*‖mask (E : Set G) x‖)^2+(ρ*‖mask (E : Set G)ᶜ x‖)^2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    _ = ρ^2*(‖mask (E : Set G) x‖^2+‖mask (E : Set G)ᶜ x‖^2) := by ring
    _ = (ρ*‖x‖)^2 := by rw [mask_square_norm,mul_pow]

theorem trim_commute (U V : Set G) (X : Operator G) : trim U (trim V X) = trim V (trim U X) := by
  calc
    _ = (mask U*mask V)*X*(mask V*mask U) := by unfold trim; simp only [mul_assoc]
    _ = (mask V*mask U)*X*(mask U*mask V) := by rw [mask_mul_comm U V]
    _ = _ := by unfold trim; simp only [mul_assoc]

theorem trim_sub (U : Set G) (X Y : Operator G) : trim U (X-Y) = trim U X-trim U Y := by
  unfold trim; simp only [mul_sub,sub_mul]

theorem trim_add (U : Set G) (X Y : Operator G) : trim U (X+Y) = trim U X+trim U Y := by
  unfold trim; simp only [mul_add,add_mul]

theorem split_trim (E : Finset G) (U : Set G) (X : Operator G) :
    splitAt E (trim U X) = trim U (splitAt E X) := by
  rw [splitAt,splitAt,trim_add,trim_commute (E : Set G) U,trim_commute (E : Set G)ᶜ U]

theorem split_trim_difference (E : Finset G) (U : Set G) (X : Operator G) :
    splitAt E (trim U X)-trim U X = trim U (splitAt E X-X) := by
  rw [split_trim,trim_sub]

theorem split_difference (E : Finset G) (X : Operator G) : splitAt E X-X =
    - (mask (E : Set G) * X * mask (E : Set G)ᶜ) - (mask (E : Set G)ᶜ * X * mask (E : Set G)) := by
  unfold splitAt trim
  rw [mask_compl]
  simp only [mul_sub,sub_mul,one_mul,mul_one]
  abel

end Lattice.WarmCut
