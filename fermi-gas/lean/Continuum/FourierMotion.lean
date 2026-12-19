module

public import Continuum.WholeSpace

/-!
# Fourier covariance without an integrability hypothesis on the packet
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
namespace Continuum.FourierMotion

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem representative {f : Full E} {g : E → ℂ} (e : f =ᵐ[volume] g) (h : Integrable g) :
    ⇑(𝓕 f : Full E) =ᵐ[volume] 𝓕 g := by
  have u := (Lp.memLp f).ae_eq e
  have k : u.toLp g = f := Lp.ext (u.coeFn_toLp.trans e.symm)
  rw [← k]
  exact Plancherel.identify h u

theorem density {P : Full E → Prop} (x : Full E) (k : IsClosed {f | P f})
    (h : ∀ g : 𝓢(E,ℂ), P (g.toLp 2)) : P x := by
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) x k
  exact h

theorem translation (a : E) (f : Full E) :
    𝓕 (translate a f) = modulate a (𝓕 f) := by
  refine density (P := fun g => 𝓕 (translate a g) = modulate a (𝓕 g)) f ?_ ?_
  · exact isClosed_eq ((fourierCLM ℂ (Full E)) ∘L translate a).continuous
      (modulate a ∘L (fourierCLM ℂ (Full E))).continuous
  intro g
  let u : Full E := g.toLp 2
  have d := measurePreserving_add_right (volume : Measure E) a
  have e : translate a u =ᵐ[volume] fun x => g (x+a) :=
    (WholeSpace.slide a u).trans (d.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2))
  apply Lp.ext
  refine (representative e (d.integrable_comp_of_integrable g.integrable)).trans ?_
  have r : ⇑(𝓕 u : Full E) =ᵐ[volume] 𝓕 (⇑g) := representative (g.coeFn_toLp 2) g.integrable
  filter_upwards [WholeSpace.acts a (𝓕 u),r] with ξ p q
  change 𝓕 (fun x => g (x+a)) ξ = modulate a (𝓕 u) ξ
  rw [p,WholeSpace.character,Plancherel.translate,real_inner_comm,q]

theorem modulated (a : E) (f : E → ℂ) (ξ : E) :
    𝓕 (fun x => phase (angular a) x * f x) ξ = 𝓕 f (ξ + -a) := by
  rw [Real.fourier_eq',Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [WholeSpace.character,inner_add_right,inner_neg_right,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem modulation (a : E) (f : Full E) :
    𝓕 (modulate a f) = translate (-a) (𝓕 f) := by
  refine density (P := fun g => 𝓕 (modulate a g) = translate (-a) (𝓕 g)) f ?_ ?_
  · exact isClosed_eq ((fourierCLM ℂ (Full E)) ∘L modulate a).continuous
      (translate (-a) ∘L (fourierCLM ℂ (Full E))).continuous
  intro g
  let u : Full E := g.toLp 2
  have e : modulate a u =ᵐ[volume] fun x => phase (angular a) x * g x := by
    filter_upwards [WholeSpace.acts a u,g.coeFn_toLp 2] with x p q
    rw [p,show u x = g x from q]
  have h : Integrable (fun x => phase (angular a) x * g x) := g.integrable.bdd_mul
    (show Continuous (phase (angular a)) by unfold phase; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x => (FourierRows.phase_norm _ _).le)
  apply Lp.ext
  refine (representative e h).trans ?_
  have r : ⇑(𝓕 u : Full E) =ᵐ[volume] 𝓕 (⇑g) := representative (g.coeFn_toLp 2) g.integrable
  filter_upwards [WholeSpace.slide (-a) (𝓕 u),
    (measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae r] with x p q
  exact (modulated _ _ _).trans (p.trans q).symm

end Continuum.FourierMotion
