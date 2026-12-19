module

public import Continuum.TraceModulus

/-!
# Change of position variables with constant volume distortion
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
namespace Continuum.VolumeTransport

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {e : E ≃ᵐ E} {a : ℝ}

/-- The square of the amplitude is the volume expansion factor. -/
structure Valid (D X : Window E) (e : E ≃ᵐ E) (a : ℝ) : Prop where
  pos : 0 < a
  push : (volume.restrict D.region).map e =
    ENNReal.ofReal ((a^2)⁻¹) • volume.restrict X.region

theorem inverse (h : Valid D X e a) : Valid X D e.symm a⁻¹ := by
  have p := h.pos
  refine ⟨inv_pos.mpr p,?_⟩
  have j := congrArg (Measure.map e.symm) h.push
  rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_smul] at j
  case hf => exact e.symm.measurable.aemeasurable
  rw [j,smul_smul,← ENNReal.ofReal_mul (by positivity),inv_pow,inv_inv,
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,one_smul]

theorem ae (h : Valid D X e a) :
    QuasiMeasurePreserving e (volume.restrict D.region) (volume.restrict X.region) := by
  refine ⟨e.measurable.aemeasurable,?_⟩
  rw [h.push]
  exact Measure.smul_absolutelyContinuous

theorem integrate (h : Valid D X e a) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E → F) :
    (∫ x in D.region, g (e x)) = (a^2)⁻¹ • ∫ y in X.region, g y := by
  rw [← integral_map_equiv e g,h.push,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem finite (h : Valid D X e a) (f : Dom X) :
    MemLp (fun x => (a:ℂ) * f (e x)) 2 (volume.restrict D.region) := by
  have i : MemLp f 2 ((volume.restrict D.region).map e) := by
    rw [h.push]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact (i.comp_of_map e.measurable.aemeasurable).const_smul (a:ℂ)

def linear (h : Valid D X e a) : Dom X →ₗ[ℂ] Dom D where
  toFun f := (finite h f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine ((finite h (f+g)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
    filter_upwards [(finite h f).coeFn_toLp,(finite h g).coeFn_toLp,
      (ae h).ae (Lp.coeFn_add f g)] with p t u v
    simp only [Pi.add_apply,t,u,v,mul_add]
  map_smul' z f := by
    change _ = z • (finite h f).toLp _
    apply Lp.ext
    refine ((finite h (z • f)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
    filter_upwards [(finite h f).coeFn_toLp,(ae h).ae (Lp.coeFn_smul z f)] with p t u
    simp only [Pi.smul_apply,t,u,smul_eq_mul,mul_left_comm]

theorem norm_eq (h : Valid D X e a) (f : Dom X) : ‖linear h f‖ = ‖f‖ := by
  have p := h.pos
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← HilbertRows.square,← HilbertRows.square]
  calc
    _ = ∫ x in D.region, a^2 * ‖f (e x)‖^2 := by
      apply integral_congr_ae
      filter_upwards [(finite h f).coeFn_toLp] with x t
      change ‖(finite h f).toLp _ x‖^2 = _
      rw [t,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,mul_pow]
    _ = _ := by
      rw [integral_const_mul, integrate h (fun y => ‖f y‖^2),smul_eq_mul,
        ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

def pull (h : Valid D X e a) : Dom X →L[ℂ] Dom D :=
  (linear h).mkContinuous 1 (fun f => by rw [norm_eq,one_mul])

theorem action (h : Valid D X e a) (f : Dom X) :
    pull h f =ᵐ[volume.restrict D.region] fun x => (a:ℂ) * f (e x) :=
  (finite h f).coeFn_toLp

theorem onto (h : Valid D X e a) (f : Dom D) :
    pull h (pull (inverse h) f) = f := by
  apply Lp.ext
  filter_upwards [action h (pull (inverse h) f),(ae h).ae (action (inverse h) f)] with x hx hx'
  rw [hx,hx',e.symm_apply_apply,Complex.ofReal_inv,← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h.pos.ne'),one_mul]

theorem preserves (h : Valid D X e a) (f g : Dom D) :
    ⟪adjoint (pull h) f,adjoint (pull h) g⟫_ℂ = ⟪f,g⟫_ℂ := by
  have u (x : Dom X) : adjoint (pull h) (pull h x) = x := by
    apply ext_inner_left ℂ
    intro y
    rw [adjoint_inner_right]
    exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (pull h)).mp (norm_eq h) _ _
  have v := u (pull (inverse h) f)
  rw [onto] at v
  rw [adjoint_inner_right,v,onto]

end Continuum.VolumeTransport
