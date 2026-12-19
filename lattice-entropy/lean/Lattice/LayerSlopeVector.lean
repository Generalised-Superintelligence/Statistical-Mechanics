module

public import Lattice.LayerSlopeLattice
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The sector bound for the uncompressed infinite lattice exponential
-/

@[expose] public section
noncomputable section
open NormedSpace Filter
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace Topology lp Classical
namespace Lattice.LayerSlope

open Lattice.SiteMask

variable {ι : Type*}

def oneVector (x : Space ι) : Embed ι Unit :=
  (PiLp.proj (𝕜 := ℂ) 2 (β := fun _ : Unit => ℂ) ()).smulRight x

theorem oneVector_basis (x : Space ι) : oneVector x (EuclideanSpace.basisFun Unit ℂ ()) = x := by
  simp [oneVector, EuclideanSpace.basisFun_apply]

theorem oneVector_gram (x : Space ι) (S : Finset ι) :
    ((matrixOf (finiteEmbedding (oneVector x) S))ᴴ * matrixOf (finiteEmbedding (oneVector x) S)) () () =
      ⟪mask (S : Set ι) x, mask (S : Set ι) x⟫_ℂ := by
  rw [← matrix_adjoint, ← matrix_comp, matrix_entry]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simp only [← (embed S).inner_map_map, lift_finiteEmbedding, oneVector_basis]

theorem vector_sector_bound (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive) (hg : ‖G‖ ≤ 1)
    (z : ℂ) (hz : |z.im| < Real.pi) (x : Space ι) :
    sectorMargin z * ‖x‖ ^ 2 ≤ (rotation z * ⟪x, exp (z • G) x⟫_ℂ).re := by
  have hf (S : Finset ι) := gram_sector_bound _ (finiteOperator_positive G hG S)
    (finiteOperator_complement G hC S) (matrixOf (finiteEmbedding (oneVector x) S)) z hz (fun _ => 1)
  have hd : (default : Unit) = () := rfl
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton, Pi.star_apply,
    star_one, mul_one, one_mul, hd, oneVector_gram, finite_exponential_entry, oneVector_basis] at hf
  have hl : Tendsto (fun S : Finset ι => ⟪mask (S : Set ι) x, mask (S : Set ι) x⟫_ℂ) atTop (𝓝 ⟪x,x⟫_ℂ) :=
    (mask_limit x).inner (mask_limit x)
  have hleft := (Complex.continuous_re.continuousAt.tendsto.comp hl).const_mul (sectorMargin z)
  rw [inner_self_eq_norm_sq_to_K] at hleft
  have hleft' : Tendsto (fun S : Finset ι => sectorMargin z * (⟪mask (S : Set ι) x, mask (S : Set ι) x⟫_ℂ).re)
      atTop (𝓝 (sectorMargin z * ‖x‖^2)) := by
    change Tendsto (fun S : Finset ι => sectorMargin z * (⟪mask (S : Set ι) x, mask (S : Set ι) x⟫_ℂ).re)
      atTop (𝓝 (sectorMargin z * (((‖x‖ : ℝ) : ℂ)^2).re)) at hleft
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hleft
    exact hleft
  have hright := ((mask_limit x).inner (apply_uniform_limit (mask_limit x)
    (strong_exp_limit (truncation_limit G hg) (truncation_bound G hg) z)
    (Real.exp ‖z‖) (Real.exp_pos _).le (fun S => exponential_norm_bound _ (truncation_bound G hg S) z))).const_mul (rotation z)
  exact le_of_tendsto_of_tendsto hleft' (Complex.continuous_re.continuousAt.tendsto.comp hright)
    (Eventually.of_forall hf)

theorem positive_contraction_norm (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive) : ‖G‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg G (ContinuousLinearMap.nonneg_iff_isPositive.mpr hG)).mpr
    (ContinuousLinearMap.le_def.mpr hC)

theorem positive_sector_bound (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive)
    (z : ℂ) (hz : |z.im| < Real.pi) (x : Space ι) :
    sectorMargin z * ‖x‖ ^ 2 ≤ (rotation z * ⟪x, exp (z • G) x⟫_ℂ).re :=
  vector_sector_bound G hG hC (positive_contraction_norm G hG hC) z hz x

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem positive_lattice_pick (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive)
    (V : Embed ι κ) (hV : V.adjoint ∘L V = 1) (z : ℂ) (hz : |z.im| < Real.pi) (ht : 0 ≤ z.im) :
    IsUnit (latticeCompression (exp (z • G)) V).det ∧
      0 ≤ (Matrix.trace ((latticeCompression (exp (z • G)) V)⁻¹ *
        latticeCompression (G * exp (z • G)) V)).im :=
  lattice_pick G hG hC (positive_contraction_norm G hG hC) V hV z hz ht

theorem positive_strip_unit_det (G : Op ι) (hG : G.IsPositive) (hC : (1-G).IsPositive)
    (V : Embed ι κ) (hV : V.adjoint ∘L V = 1) (z : ℂ) (hz : |z.im| < Real.pi) :
    IsUnit (latticeCompression (exp (z • G)) V).det :=
  lattice_strip_unit_det G hG hC (positive_contraction_norm G hG hC) V hV z hz

end Lattice.LayerSlope
