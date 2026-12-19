module

public import Lattice.LayerFactorMinimum

/-!
# Elimination of the strict lower half-space for complex exponentials

The inverse lower triangular exponential gives a witness for the
Schur complement. This avoids any minimisation for complex parameters.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open Set Filter Topology ContinuousLinearMap InnerProductSpace
open NormedSpace (exp)
namespace Lattice.LayerSchur

open LayerFactor
variable {G : Type*}

def diagonal (P A : Operator G) : Operator G := 1-P+P*A*P

def Schur (P A : Operator G) : Operator G := A-A*P*Ring.inverse (diagonal P A)*P*A

theorem schur_witness (P A : Operator G) (unit : IsUnit (diagonal P A)) (x v : Space G)
    (difference : P (v-x) = v-x) (vanish : P (A v) = 0) : Schur P A x = A v := by
  have hd : P (x-v) = x-v := by
    rw [show x-v = -(v-x) by abel,map_neg,difference]
  have solve : diagonal P A (x-v) = P (A x) := by
    simp only [diagonal,add_apply,sub_apply,mul_apply_eq_comp]
    change (x-v)-P (x-v)+P (A (P (x-v))) = _
    rw [hd,sub_self,zero_add,map_sub,map_sub,vanish,sub_zero]
  have inverse : Ring.inverse (diagonal P A) (P (A x)) = x-v := by
    rw [← solve,← mul_apply_eq_comp,Ring.inverse_mul_cancel _ unit]
    rfl
  simp only [Schur,sub_apply,mul_apply_eq_comp]
  rw [inverse,hd,map_sub]
  abel

theorem mask_disjoint {S T : Set G} {x : Space G} (d : Disjoint S T) (hx : Supported T x) :
    SiteMask.mask S x = 0 := by
  apply Subtype.ext
  funext i
  rw [SiteMask.mask_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,hx i (fun ht => Set.disjoint_left.mp d hi ht)]
    rfl
  · rw [ite_eq_right hi]
    rfl

theorem exp_agrees_on {S : Set G} {A B : Operator G} {x : Space G}
    (agree : ∀ f, Supported S f → A f = B f)
    (preserve : ∀ f, Supported S f → Supported S (B f)) (hx : Supported S x) :
    exp A x = exp B x := by
  have invariant (n : ℕ) : Supported S ((B^n) x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact preserve _ ih
  have eq (n : ℕ) : (A^n) x = (B^n) x := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ',mul_apply_eq_comp,ih]; exact agree _ (invariant n)
  have a := (ContinuousLinearMap.apply ℂ (Space G) x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have b := (ContinuousLinearMap.apply ℂ (Space G) x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B)
  apply a.unique
  apply b.congr_fun
  intro n
  change ((n.factorial:ℂ)⁻¹ • A^n) x = ((n.factorial:ℂ)⁻¹ • B^n) x
  rw [smul_apply,smul_apply,eq]

variable [AddCommGroup G]

def strictUpper (φ : G →+ ℝ) : Set G := {i | 0 < φ i}
def closedUpper (φ : G →+ ℝ) : Set G := {i | 0 ≤ φ i}

theorem layer_subset_upper (φ : G →+ ℝ) : layer φ ⊆ closedUpper φ := by
  intro i hi
  exact show 0 ≤ φ i from (le_of_eq (show φ i=0 from hi).symm)

theorem strict_subset_upper (φ : G →+ ℝ) : strictUpper φ ⊆ closedUpper φ := by
  intro i hi
  exact show 0 ≤ φ i from le_of_lt (show 0 < φ i from hi)

theorem upper_disjoint_strict (φ : G →+ ℝ) : Disjoint (strict φ) (strictUpper φ) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  exact (not_lt_of_ge (le_of_lt (show 0 < φ i from hj))) hi

theorem upper_disjoint_layer (φ : G →+ ℝ) : Disjoint (layer φ) (strictUpper φ) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  have hp : 0 < φ i := hj
  rw [show φ i = 0 from hi] at hp
  exact (lt_irrefl _) hp

theorem upper_support (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    {x : Space G} (hx : Supported (closedUpper φ) x) :
    Supported (strictUpper φ) (upper φ S w x) := by
  intro i hi
  rw [upper,convolution_apply]
  apply Finset.sum_eq_zero
  intro h hh
  have hp := (Finset.mem_filter.mp hh).2
  have hi' : φ i ≤ 0 := le_of_not_gt hi
  have j : i+h ∉ closedUpper φ := by
    change ¬0 ≤ φ (i+h)
    rw [map_add]
    linarith
  rw [hx _ j,mul_zero]

theorem upper_exp_layer (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ)
    {x : Space G} (hx : Supported (layer φ) x) :
    Supported (strictUpper φ) (exp (z • upper φ S w) x-x) := by
  apply supported_exp_sub
  · rw [smul_apply]
    exact supported_smul (upper_support φ S w (supported_mono (layer_subset_upper φ) hx)) z
  · intro f hf
    rw [smul_apply]
    exact supported_smul (upper_support φ S w (supported_mono (strict_subset_upper φ) hf)) z

theorem layer_compress_action (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) {x : Space G} (hx : Supported (layer φ) x) :
    (SiteMask.mask (layer φ) * convolution S w * SiteMask.mask (layer φ)) x = tangent φ S w x := by
  simp only [mul_apply_eq_comp]
  rw [supported_mask.mp hx,split φ S w outside,add_apply,add_apply,map_add,map_add,
    mask_disjoint (upper_disjoint_layer φ) (upper_support φ S w (supported_mono (layer_subset_upper φ) hx)),
    mask_disjoint (strict_layer_disjoint φ).symm (lower_support φ S w (supported_mono (layer_subset φ) hx)),
    supported_mask.mp (commute_supported (tangent_layer φ S w) hx),zero_add,add_zero]

theorem layer_exp_compress_action (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (z : ℂ) {x : Space G} (hx : Supported (layer φ) x) :
    exp (z • (SiteMask.mask (layer φ) * convolution S w * SiteMask.mask (layer φ))) x =
      exp (z • tangent φ S w) x := by
  apply exp_agrees_on (S := layer φ) _ _ hx
  · intro f hf
    rw [smul_apply,smul_apply,layer_compress_action φ S w outside hf]
  · intro f hf
    rw [smul_apply]
    exact supported_smul (commute_supported (tangent_layer φ S w) hf) z

/-- Exact complex layer elimination for a Hermitian finite convolution,
whenever the strict lower diagonal block (extended by the identity) is invertible. -/
theorem finite_elimination (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (hermitian : ∀ h, w (-h) = conj (w h)) (z : ℂ)
    (unit : IsUnit (diagonal (SiteMask.mask (strict φ)) (exp (z • convolution S w)))) :
    SiteMask.mask (layer φ) * Schur (SiteMask.mask (strict φ)) (exp (z • convolution S w)) *
        SiteMask.mask (layer φ) =
      SiteMask.mask (layer φ) *
        exp (z • (SiteMask.mask (layer φ) * convolution S w * SiteMask.mask (layer φ))) *
        SiteMask.mask (layer φ) := by
  let P := SiteMask.mask (strict φ)
  let Q := SiteMask.mask (layer φ)
  let A := exp (z • convolution S w)
  let D := z • lower φ S w
  apply ContinuousLinearMap.ext
  intro x
  change Q (Schur P A (Q x)) = Q (exp (z • (Q * convolution S w * Q)) (Q x))
  let f := Q x
  have hf : Supported (layer φ) f := mask_supported _ _
  let v := exp (-D) f
  have hv : exp D v = f := by
    change exp D (exp (-D) f) = f
    rw [← mul_apply_eq_comp,(exp_inverse D).2]
    rfl
  have difference : Supported (strict φ) (v-f) := by
    apply (lower_exp_affine φ S w z (supported_mono (layer_subset φ) hf) v).mpr
    change Supported (strict φ) (exp D v-f)
    rw [hv,sub_self]
    exact fun i hi => rfl
  let g := exp (z • tangent φ S w) f
  have hg : Supported (layer φ) g := exp_tangent_layer φ S w z hf
  have av : A v = exp (z • upper φ S w) g := by
    change exp (z • convolution S w) v = _
    rw [exp_split φ S w outside hermitian,upper_eq_adjoint φ S w outside hermitian,
      mul_apply_eq_comp,mul_apply_eq_comp]
    change exp (z • upper φ S w) (exp (z • tangent φ S w) (exp D v)) = _
    rw [hv]
  have hupper : Supported (strictUpper φ) (A v-g) := by rw [av]; exact upper_exp_layer φ S w z hg
  have pzero : P (A v) = 0 := by
    change SiteMask.mask (strict φ) (A v) = 0
    rw [show A v = (A v-g)+g by abel,map_add,
      mask_disjoint (upper_disjoint_strict φ) hupper,mask_disjoint (strict_layer_disjoint φ) hg,zero_add]
  have qvalue : Q (A v) = g := by
    change SiteMask.mask (layer φ) (A v) = g
    rw [show A v = (A v-g)+g by abel,map_add,
      mask_disjoint (upper_disjoint_layer φ) hupper,supported_mask.mp hg,zero_add]
  change Q (Schur P A f) = Q (exp (z • (Q * convolution S w * Q)) f)
  rw [schur_witness P A unit f v (supported_mask.mp difference) pzero,qvalue,
    layer_exp_compress_action φ S w outside z hf]
  exact (supported_mask.mp hg).symm

end Lattice.LayerSchur
