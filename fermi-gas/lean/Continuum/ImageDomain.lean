module

public import Continuum.PlanarDensity

/-!
# Graph charts and projected areas under an invertible linear change
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere width)
open Continuum.GraphArea (area)
open Continuum.ProjectedArea (half)
open Continuum.TwoFaces (flip)
open Continuum.LinearChange (image dual)
open Continuum.ExcessLimit (coefficient)
open Continuum.PlanarDensity (Represents)
open Continuum.Dilation (leave loss)
namespace Continuum.ImageDomain

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Window E} {α : ℝ} {n : ℕ}
variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
variable {φ ψ : Sphere E → ℝ} {u v : Sphere E} {x y : E} {r t c ε : ℝ}

variable (L : E ≃ₗ[ℝ] E)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem positive (G : Graph E) : 0 < ‖L G.e‖ :=
  norm_pos_iff.mpr (L.map_ne_zero_iff.mpr (norm_pos_iff.mp (G.unit.symm ▸ zero_lt_one)))

def transform (G : Graph E) : Graph E where
  e := ‖L G.e‖⁻¹ • L G.e
  unit := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (positive L G)),
      inv_mul_cancel₀ (positive L G).ne']
  g := fun x => ‖L G.e‖ * G.g (L.symm x)
  continuous := continuous_const.mul (G.continuous.comp L.symm.toContinuousLinearEquiv.continuous)
  height := by
    intro x s
    rw [map_add,map_smul,map_smul,L.symm_apply_apply,smul_smul,G.height,mul_add,
      mul_left_comm,mul_inv_cancel₀ (positive L G).ne',mul_one]

theorem smooth (s : Smooth D.region) : Smooth (image L D).region := by
  intro x i
  have a : L '' frontier D.region = frontier (image L D).region :=
    L.toContinuousLinearEquiv.toHomeomorph.image_frontier D.region
  rw [← a,L.image_eq_preimage_symm] at i
  obtain ⟨G,j,k⟩ := s (L.symm x) i
  refine ⟨transform L G,?_,?_⟩
  · exact contDiffAt_const.mul (j.comp x L.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
  have e : Tendsto L.symm (𝓝 x) (𝓝 (L.symm x)) :=
    L.symm.toContinuousLinearEquiv.continuous.tendsto x
  filter_upwards [e.eventually k] with y g
  change y ∈ L '' D.region ↔ ‖L G.e‖*G.g (L.symm y) < 0
  rw [L.image_eq_preimage_symm,mem_preimage,g]
  constructor
  · exact mul_neg_of_pos_of_neg (positive L G)
  intro z
  exact lt_of_not_ge fun q => z.not_ge (mul_nonneg (norm_nonneg _) q)

theorem leave_image (D : Window E) (x : E) :
    leave (image L D).region x = L '' leave D.region (L.symm x) := by
  change leave (L '' D.region) x = _
  rw [L.image_eq_preimage_symm,L.image_eq_preimage_symm]
  ext y
  simp only [leave,Set.mem_sdiff,mem_preimage,map_add]

theorem loss_image (D : Window E) (x : E) :
    loss volume (image L D).region x =
      |LinearMap.det L.toLinearMap| * loss volume D.region (L.symm x) := by
  rw [loss,leave_image]
  change (volume (L.toLinearMap '' leave D.region (L.symm x))).toReal = _
  rw [volume.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem projection (a : Partition S) {V : Finset (Patch (image L D).region)}
    (b : Partition V) (s : Smooth D.region) (x : E) :
    width (half b) x = |LinearMap.det L.toLinearMap| * width (half a) (L.symm x) := by
  apply tendsto_nhds_unique (GraphVariance.projection b (smooth L s) x)
  apply ((GraphVariance.projection a s (L.symm x)).const_mul
    |LinearMap.det L.toLinearMap|).congr'
  exact Eventually.of_forall fun t => by simp only [loss_image,map_smul,mul_div_assoc]

theorem commutes (D : Window E) (t : ℝ) :
    image L (scale D t) = scale (image L D) t := by
  apply Rectangles.ext
  intro x
  change x ∈ L '' (t • D.region) ↔ x ∈ t • (L '' D.region)
  constructor
  · rintro ⟨_,⟨y,h,rfl⟩,rfl⟩
    exact ⟨L y,⟨y,h,rfl⟩,(map_smul L t y).symm⟩
  rintro ⟨_,⟨y,h,rfl⟩,rfl⟩
  exact ⟨t • y,⟨y,h,rfl⟩,map_smul L t y⟩

theorem covariance (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    coefficient α (image L D) Γ n = coefficient α (image (dual L) Γ) D n := by
  rw [ExcessLimit.reciprocal p (smooth (dual L) h) s d]
  apply tendsto_nhds_unique (ExcessLimit.limit p (smooth L s) h d)
  apply (ExcessLimit.limit p s (smooth (dual L) h) d).congr'
  exact Eventually.of_forall fun r => by
    rw [ExcessLimit.normalized,ExcessLimit.normalized,LinearChange.transfer L p,commutes]

end Continuum.ImageDomain
