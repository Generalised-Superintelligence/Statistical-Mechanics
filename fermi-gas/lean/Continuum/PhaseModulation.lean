module

public import Continuum.FourierDuality
public import Continuum.PositiveTrace

/-!
# Spatial translations act by unitary modulations on the momentum space
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.FermiSpectrum
open Continuum.GramSeries (quad)
namespace Continuum.PhaseModulation

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ U : Set E}

theorem finite (a : E) (f : Space Γ) :
    MemLp (fun p => phase a p * f p) 2 (volume.restrict Γ) := by
  refine (Lp.memLp f).mono ?_ ?_
  · exact (show Continuous (phase a) by unfold phase; fun_prop).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  exact ae_of_all _ fun p => by rw [norm_mul,phase_norm,one_mul]

def linear (a : E) : Space Γ →ₗ[ℂ] Space Γ where
  toFun f := (finite a f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine ((finite a (f+g)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
    filter_upwards [(finite a f).coeFn_toLp,(finite a g).coeFn_toLp,Lp.coeFn_add f g] with p t u v
    simp only [Pi.add_apply,t,u,v,mul_add]
  map_smul' z f := by
    change _ = z • (finite a f).toLp _
    apply Lp.ext
    refine ((finite a (z • f)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
    filter_upwards [(finite a f).coeFn_toLp,Lp.coeFn_smul z f] with p t u
    simp only [Pi.smul_apply,t,u,smul_eq_mul,mul_left_comm]

theorem isometry (a : E) (f : Space Γ) : ‖linear a f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← HilbertRows.square,← HilbertRows.square]
  apply integral_congr_ae
  filter_upwards [(finite a f).coeFn_toLp] with p t
  change ‖(finite a f).toLp _ p‖^2 = _
  rw [t,norm_mul,phase_norm,one_mul]

def shift (a : E) : Space Γ →L[ℂ] Space Γ :=
  (linear a).mkContinuous 1 (fun f => by rw [isometry,one_mul])

theorem bound (Γ : Set E) (a : E) : ‖shift (Γ := Γ) a‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun f => by rw [one_mul];exact (isometry a f).le)

theorem action (a : E) (f : Space Γ) :
    shift a f =ᵐ[volume.restrict Γ] fun p => phase a p * f p :=
  (finite a f).coeFn_toLp

def value (f : Space Γ) (x : E) := ∫ p in Γ, wave x p * f p

theorem translate (f : Space Γ) (x a : E) : value f (x+a) = value (shift a f) x := by
  apply integral_congr_ae
  filter_upwards [action a f] with p t
  rw [t,wave,wave,phase,inner_add_left,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  unfold phase
  ring

theorem energy {d : volume D < ⊤} {g : volume Γ < ⊤} (f : Space Γ) :
    quad (FourierTrace.correlation g d) f = ∫ x in D, ‖value f x‖^2 := by
  rw [quad,FourierTrace.correlation,comp_apply,adjoint_inner_right]
  change RCLike.re (⟪transform g d f,transform g d f⟫_ℂ) = _
  rw [inner_self_eq_norm_sq,← HilbertRows.square]
  exact integral_congr_ae ((integral_form g d f).mono fun x t => congrArg (fun z : ℂ => ‖z‖^2) t)

theorem integrable (d : volume D < ⊤) (g : volume Γ < ⊤) (f : Space Γ) :
    IntegrableOn (fun x => ‖value f x‖^2) D := by
  refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (transform g d f))).mp
    (Lp.memLp _)).congr ?_
  exact (integral_form g d f).mono fun x k => congrArg (fun z : ℂ => ‖z‖^2) k

end Continuum.PhaseModulation
