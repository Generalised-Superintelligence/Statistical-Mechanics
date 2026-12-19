module

public import Continuum.Multipliers
public import Continuum.Plancherel
public import Continuum.ZeroExtension

/-!
# Translations, modulations and the ambient Fourier space
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
namespace Continuum.WholeSpace

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


abbrev Full (E : Type*) [MeasureSpace E] := Lp ℂ 2 (volume : Measure E)

def translate (a : E) : Full E →L[ℂ] Full E :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume a)).toContinuousLinearMap

def reflect : Full E →L[ℂ] Full E :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (Measure.measurePreserving_neg volume)).toContinuousLinearMap

def angular (a : E) := (-(2*Real.pi)) • a
def frequency (a : E) := (-(2*Real.pi))⁻¹ • a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cancel (a : E) : angular (frequency a) = a :=
  smul_inv_smul₀ (by exact neg_ne_zero.mpr (by positivity)) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cancel' (a : E) : frequency (angular a) = a :=
  inv_smul_smul₀ (by exact neg_ne_zero.mpr (by positivity)) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem character (a x : E) :
    phase (angular a) x =
      Complex.exp (Complex.ofReal (2*Real.pi*⟪x,a⟫_ℝ)*Complex.I) := by
  rw [phase,angular,real_inner_smul_left,neg_mul,neg_neg,real_inner_comm]

theorem available (a : E) :
    ∃ M : Full E →L[ℂ] Full E, Acts M (phase (angular a)) :=
  Multipliers.exists_map _ (by unfold phase; fun_prop)
    (fun _ => (FourierRows.phase_norm _ _).le)

def modulate (a : E) := (available a).choose

theorem acts (a : E) : Acts (modulate a) (phase (angular a)) :=
  (available a).choose_spec

theorem slide (a : E) (f : Full E) :
    translate a f =ᵐ[volume] fun x => f (x+a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume a)

theorem flip (f : Full E) : reflect f =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem norm_translate (a : E) (f : Full E) : ‖translate a f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume a)

theorem norm_modulate (a : E) (f : Full E) : ‖modulate a f‖ = ‖f‖ :=
  by
    have d := Mixer.unit_inner (Multipliers.unitary (acts a) (by unfold phase; fun_prop)
      (fun x => FourierRows.phase_norm _ _)) f f
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),d,inner_self_eq_norm_sq]

theorem add (a b : E) (f : Full E) : modulate (a+b) f = modulate a (modulate b f) := by
  apply Lp.ext
  filter_upwards [acts (a+b) f,acts a (modulate b f),acts b f] with x d u v
  rw [d,u,v,← mul_assoc,character,character,character,inner_add_right,mul_add,
    Complex.ofReal_add,add_mul,Complex.exp_add]

theorem zero (f : Full E) : modulate 0 f = f := by
  apply Lp.ext
  filter_upwards [acts 0 f] with x h
  rw [h,character,inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]

end Continuum.WholeSpace
