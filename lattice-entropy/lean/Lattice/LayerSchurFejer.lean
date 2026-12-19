module

public import Lattice.LayerSchur
public import Lattice.FejerSymbolL2
public import Lattice.SiteMaskLimit

/-!
# Strong convergence of the finite convolution approximations

For each basis vector, the squared operator error is the L² error
of the Fejér symbol, since a Fourier character has modulus one. The
uniform contraction bound extends convergence to the whole space.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open Set Filter Topology MeasureTheory ContinuousLinearMap UnitAddTorus
namespace Lattice.LayerSchur

open Symbol FejerSymbol LatticeFourier
variable {d : Type*} [Fintype d]

theorem character_norm (h : d → ℤ) (t : UnitAddTorus d) : ‖mFourier h t‖ = 1 := by
  simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,Finset.prod_const_one]

theorem basis_energy {a b : UnitAddTorus d → ℝ} (ha : Occupation a) (hb : Occupation b)
    (i : d → ℤ) :
    ‖op ha (point i) - op hb (point i)‖^2 = ‖vector ha - vector hb‖^2 := by
  rw [energy_difference,point_transform,← Continuum.HilbertRows.square]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 (-i),ha.lp.coeFn_toLp,hb.lp.coeFn_toLp,
    Lp.coeFn_sub (vector ha) (vector hb)] with t h h₁ h₂ h₃
  change (a t-b t)^2 * ‖mFourierLp 2 (-i) t‖^2 = ‖(vector ha-vector hb) t‖^2
  rw [h,character_norm,one_pow,mul_one,h₃,Pi.sub_apply]
  change _ = ‖ha.lp.toLp _ t - hb.lp.toLp _ t‖^2
  rw [h₁,h₂,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem fejer_point_limit {a : UnitAddTorus d → ℝ} (ha : Occupation a) (i : d → ℤ) :
    Tendsto (fun n : ℕ => op (approx_occupation ha n) (point i)) atTop (𝓝 (op ha (point i))) := by
  have l := L2_limit ha
  rw [Metric.tendsto_nhds] at l ⊢
  intro ε he
  filter_upwards [l ε he] with n hn
  rw [dist_eq_norm] at hn ⊢
  have e := basis_energy (approx_occupation ha n) ha i
  have e' := congrArg Real.sqrt e
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at e'
  exact e'.trans_lt hn

theorem fejer_finset_limit {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (S : Finset (d → ℤ)) (x : Space d) :
    Tendsto (fun n : ℕ => op (approx_occupation ha n) (SiteMask.mask (S : Set (d → ℤ)) x))
      atTop (𝓝 (op ha (SiteMask.mask (S : Set (d → ℤ)) x))) := by
  let _ : DecidableEq (d → ℤ) := fun a b => Classical.propDecidable (a = b)
  rw [SiteMask.mask_finset_sum]
  simp only [map_sum]
  apply tendsto_finsetSum
  intro i hi
  have e : lp.single 2 i (x i) = x i • point i := by
    rw [point,← lp.single_smul,smul_eq_mul,mul_one]
  simp only [e,map_smul]
  exact (fejer_point_limit ha i).const_smul _

/-- The Fejér approximations converge in the strong operator topology. -/
theorem strong_fejer {a : UnitAddTorus d → ℝ} (ha : Occupation a) (x : Space d) :
    Tendsto (fun n : ℕ => op (approx_occupation ha n) x) atTop (𝓝 (op ha x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨S,hS⟩ := SiteMask.exists_finset_approx x (show 0 < ε/3 by positivity)
  let y := SiteMask.mask (S : Set (d → ℤ)) x
  have t := Metric.tendsto_nhds.mp (fejer_finset_limit ha S x) (ε/3) (by positivity)
  filter_upwards [t] with n hn
  change dist (op (approx_occupation ha n) y) (op ha y) < ε/3 at hn
  have k₁ : dist (op (approx_occupation ha n) x) (op (approx_occupation ha n) y) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact (contract _ _).trans_lt hS
  have k₂ : dist (op ha y) (op ha x) < ε/3 := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact (contract _ _).trans_lt hS
  exact (dist_triangle _ (op (approx_occupation ha n) y) _).trans_lt (by
    have p := dist_triangle (op (approx_occupation ha n) y) (op ha y) (op ha x)
    linarith)

end Lattice.LayerSchur
