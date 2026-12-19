module

public import Lattice.LayerFactorSplit

/-!
# Triangular support of the Wiener–Hopf factors

Positive frequencies send every vector on the closed lower half-space
into its strict interior. The exponential series consequently acts as
the identity on the quotient by the strict lower half-space. The
tangent factor commutes with every support mask determined by the normal.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open Set Filter Topology ContinuousLinearMap InnerProductSpace
open NormedSpace (exp)
namespace Lattice.LayerFactor

variable {G : Type*}

def Supported (A : Set G) (x : Space G) : Prop := ∀ i, i ∉ A → x i = 0

theorem supported_mask {A : Set G} {x : Space G} :
    Supported A x ↔ SiteMask.mask A x = x := by
  constructor
  · intro hx
    apply Subtype.ext
    funext i
    rw [SiteMask.mask_apply]
    by_cases h : i ∈ A
    · exact ite_eq_left h
    · rw [ite_eq_right h,hx i h]
  · intro e i hi
    rw [← e,SiteMask.mask_apply,ite_eq_right hi]

theorem mask_supported (A : Set G) (x : Space G) : Supported A (SiteMask.mask A x) := by
  intro i hi
  rw [SiteMask.mask_apply,ite_eq_right hi]

theorem supported_mono {A B : Set G} {x : Space G} (h : A ⊆ B) (hx : Supported A x) :
    Supported B x := fun i hi => hx i (fun e => hi (h e))

theorem supported_smul {A : Set G} {x : Space G} (hx : Supported A x) (c : ℂ) :
    Supported A (c • x) := by
  intro i hi
  rw [lp.coeFn_smul,Pi.smul_apply,hx i hi,smul_zero]

theorem supported_add {A : Set G} {x y : Space G} (hx : Supported A x) (hy : Supported A y) :
    Supported A (x+y) := by
  intro i hi
  rw [lp.coeFn_add,Pi.add_apply,hx i hi,hy i hi,add_zero]

/-- If A maps x into S and preserves S, the exponential adds to x a vector in S. -/
theorem supported_exp_sub {S : Set G} {A : Operator G} {x : Space G}
    (first : Supported S (A x)) (preserve : ∀ f, Supported S f → Supported S (A f)) :
    Supported S (exp A x - x) := by
  have powers (n : ℕ) : Supported S ((A^(n+1)) x) := by
    induction n with
    | zero => simpa using first
    | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact preserve _ ih
  intro i hi
  have series := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 i).hasSum
    ((ContinuousLinearMap.apply ℂ (Space G) x).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A))
  have formula := series.tsum_eq
  change (∑' n : ℕ, ((n.factorial:ℂ)⁻¹ • (A^n)) x i) = exp A x i at formula
  rw [tsum_eq_single 0] at formula
  · simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero] at formula
    change x i = exp A x i at formula
    rw [lp.coeFn_sub,Pi.sub_apply,← formula,sub_self]
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [smul_apply,lp.coeFn_smul,Pi.smul_apply,powers m i hi,smul_zero]

theorem supported_exp {S : Set G} {A : Operator G} {x : Space G}
    (hx : Supported S x) (preserve : ∀ f, Supported S f → Supported S (A f)) :
    Supported S (exp A x) := by
  have h := supported_add (supported_exp_sub (preserve x hx) preserve) hx
  simpa only [sub_add_cancel] using h

theorem exp_inverse (A : Operator G) : exp (-A) * exp A = 1 ∧ exp A * exp (-A) = 1 := by
  let _ : NormedAlgebra ℚ (Operator G) := NormedAlgebra.restrictScalars ℚ ℂ _
  constructor
  · rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left,neg_add_cancel,NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right,add_neg_cancel,NormedSpace.exp_zero]

variable [AddCommGroup G]

def strict (φ : G →+ ℝ) : Set G := {i | φ i < 0}
def layer (φ : G →+ ℝ) : Set G := {i | φ i = 0}
def closedLower (φ : G →+ ℝ) : Set G := {i | φ i ≤ 0}

theorem strict_subset (φ : G →+ ℝ) : strict φ ⊆ closedLower φ := by
  intro i hi
  exact show φ i ≤ 0 from le_of_lt (show φ i < 0 from hi)

theorem layer_subset (φ : G →+ ℝ) : layer φ ⊆ closedLower φ := by
  intro i hi
  exact show φ i ≤ 0 from le_of_eq (show φ i = 0 from hi)

theorem lower_support (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    {x : Space G} (hx : Supported (closedLower φ) x) :
    Supported (strict φ) (lower φ S w x) := by
  intro i hi
  rw [lower,convolution_apply]
  apply Finset.sum_eq_zero
  intro h hh
  have hp := (Finset.mem_filter.mp hh).2
  have hi' : 0 ≤ φ i := le_of_not_gt hi
  have j : i+h ∉ closedLower φ := by
    change ¬φ (i+h) ≤ 0
    rw [map_add]
    linarith
  rw [hx _ j,mul_zero]

theorem lower_strict (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    {x : Space G} (hx : Supported (strict φ) x) : Supported (strict φ) (lower φ S w x) :=
  lower_support φ S w (supported_mono (strict_subset φ) hx)

theorem lower_exp_strict (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ)
    {x : Space G} (hx : Supported (strict φ) x) :
    Supported (strict φ) (exp (z • lower φ S w) x) := by
  apply supported_exp hx
  intro f hf
  rw [smul_apply]
  exact supported_smul (lower_strict φ S w hf) z

theorem lower_exp_closedLower (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ)
    {x : Space G} (hx : Supported (closedLower φ) x) :
    Supported (strict φ) (exp (z • lower φ S w) x - x) := by
  apply supported_exp_sub
  · rw [smul_apply]
    exact supported_smul (lower_support φ S w hx) z
  · intro f hf
    rw [smul_apply]
    exact supported_smul (lower_strict φ S w hf) z

theorem lower_exp_layer (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ)
    {x : Space G} (hx : Supported (layer φ) x) :
    Supported (strict φ) (exp (z • lower φ S w) x - x) :=
  lower_exp_closedLower φ S w z (supported_mono (layer_subset φ) hx)

theorem lower_exp_mask_strict (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ) :
    SiteMask.mask (strict φ) * exp (z • lower φ S w) * SiteMask.mask (strict φ) =
      exp (z • lower φ S w) * SiteMask.mask (strict φ) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp]
  exact supported_mask.mp (lower_exp_strict φ S w z (mask_supported _ x))

theorem lower_exp_mask_layer (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ) :
    SiteMask.mask (layer φ) * exp (z • lower φ S w) * SiteMask.mask (layer φ) =
      SiteMask.mask (layer φ) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  simp only [mul_apply_eq_comp,SiteMask.mask_apply]
  by_cases hi : i ∈ layer φ
  · rw [ite_eq_left hi,ite_eq_left hi]
    have h := lower_exp_layer φ S w z (mask_supported (layer φ) x) i
      (by change ¬φ i < 0; rw [show φ i = 0 from hi]; exact lt_irrefl _)
    rw [lp.coeFn_sub,Pi.sub_apply,SiteMask.mask_apply,ite_eq_left hi] at h
    exact sub_eq_zero.mp h
  · rw [ite_eq_right hi,ite_eq_right hi]

/-- The lower exponential and its inverse act bijectively on the affine space
consisting of a fixed layer vector plus arbitrary strict lower-half vectors. -/
theorem lower_exp_affine (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ)
    {x : Space G} (hx : Supported (closedLower φ) x) (y : Space G) :
    Supported (strict φ) (y-x) ↔ Supported (strict φ) (exp (z • lower φ S w) y-x) := by
  have forward (c : ℂ) (v : Space G) (h : Supported (strict φ) (v-x)) :
      Supported (strict φ) (exp (c • lower φ S w) v-x) := by
    rw [show exp (c • lower φ S w) v-x = exp (c • lower φ S w) (v-x) +
      (exp (c • lower φ S w) x-x) by rw [map_sub]; abel]
    exact supported_add (lower_exp_strict φ S w c h) (lower_exp_closedLower φ S w c hx)
  refine ⟨forward z y,?_⟩
  intro hy
  have k := forward (-z) (exp (z • lower φ S w) y) hy
  have e : (-z) • lower φ S w = -(z • lower φ S w) := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [smul_apply,neg_apply,neg_smul]
  rw [e,← mul_apply_eq_comp,(exp_inverse (z • lower φ S w)).1] at k
  exact k

theorem tangent_commute (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (B : Set ℝ) :
    Commute (SiteMask.mask (φ ⁻¹' B)) (tangent φ S w) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  simp only [mul_apply_eq_comp,SiteMask.mask_apply,tangent,convolution_apply,mem_preimage]
  by_cases hi : φ i ∈ B
  · rw [ite_eq_left hi]
    apply Finset.sum_congr rfl
    intro h hh
    rw [map_add,(Finset.mem_filter.mp hh).2,add_zero,ite_eq_left hi]
  · rw [ite_eq_right hi]
    symm
    apply Finset.sum_eq_zero
    intro h hh
    rw [map_add,(Finset.mem_filter.mp hh).2,add_zero,ite_eq_right hi,mul_zero]

theorem tangent_strict (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) :
    Commute (SiteMask.mask (strict φ)) (tangent φ S w) :=
  tangent_commute φ S w (Iio 0)

theorem tangent_layer (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) :
    Commute (SiteMask.mask (layer φ)) (tangent φ S w) :=
  tangent_commute φ S w {0}

theorem tangent_exp_commute (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ) (B : Set ℝ) :
    Commute (SiteMask.mask (φ ⁻¹' B)) (exp (z • tangent φ S w)) := by
  have h := scaled_commute (tangent_commute φ S w B) 1 z
  rw [one_smul] at h
  exact h.exp_right

end Lattice.LayerFactor
