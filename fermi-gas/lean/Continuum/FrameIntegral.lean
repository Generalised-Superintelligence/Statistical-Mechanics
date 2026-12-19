module

public import Continuum.TraceDefect
public import Continuum.RowOperator

/-!
# Integrating a moving vector against a Hilbert basis
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.RowOperator (Family)
open Continuum.HilbertRows (Rows)
namespace Continuum.FrameIntegral

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : Ω → H} {g : Ω → ℝ}

theorem strong [TopologicalSpace.SeparableSpace H] (h : Family μ k g) :
    AEStronglyMeasurable k μ := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  let _ := HilbertRows.countable b
  have e : k = fun x => ∑' i, ⟪b i,k x⟫_ℂ • b i := by
    funext x
    simpa only [b.repr_apply_apply] using (b.hasSum_repr (k x)).tsum_eq.symm
  rw [e]
  refine AEStronglyMeasurable.tsum (f := fun i x => ⟪b i,k x⟫_ℂ • b i) ?_
  intro i
  have d := Complex.continuous_conj.comp_aestronglyMeasurable (h.measurable (b i))
  have r : AEStronglyMeasurable (fun x => ⟪b i,k x⟫_ℂ) μ := by
    refine d.congr (ae_of_all _ fun x => ?_)
    exact inner_conj_symm _ _
  exact r.smul aestronglyMeasurable_const

omit [CompleteSpace H] in
theorem square (u : MemLp k 2 μ) (L : H →L[ℂ] H) :
    Integrable (fun p => ‖L (k p)‖^2) μ := by
  have w := (memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u
  refine (w.const_mul (‖L‖^2)).mono'
    ((L.continuous.norm.pow 2).comp_aestronglyMeasurable u.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _

omit [CompleteSpace H] in
theorem sum {a b : Ω → H} (m : AEStronglyMeasurable a μ) (n : AEStronglyMeasurable b μ)
    (h : Integrable (fun p => ‖a p‖^2) μ) (g : Integrable (fun p => ‖b p‖^2) μ)
    {I : Type*} [Countable I] (v : HilbertBasis I ℂ H) :
    HasSum (fun i => ∫ p, ⟪a p,v i⟫_ℂ * ⟪v i,b p⟫_ℂ ∂μ)
      (∫ p, ⟪a p,b p⟫_ℂ ∂μ) := by
  let w := fun i p => ‖⟪a p,v i⟫_ℂ‖^2 + ‖⟪b p,v i⟫_ℂ‖^2
  have j p : HasSum (fun i => w i p) (‖a p‖^2+‖b p‖^2) :=
    (HilbertRows.parseval v (a p)).add (HilbertRows.parseval v (b p))
  refine hasSum_integral_of_dominated_convergence
    (F := fun i p => ⟪a p,v i⟫_ℂ * ⟪v i,b p⟫_ℂ) w
    (fun i => (m.inner aestronglyMeasurable_const).mul (aestronglyMeasurable_const.inner n))
    (fun i => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => (j p).summable)
    ((h.add g).congr (ae_of_all _ fun p => (j p).tsum_eq.symm))
    (ae_of_all _ fun p => v.hasSum_inner_mul_inner (a p) (b p))
  unfold w
  rw [norm_mul,norm_inner_symm (v i)]
  nlinarith only [sq_nonneg (‖⟪a p,v i⟫_ℂ‖ - ‖⟪b p,v i⟫_ℂ‖),
    sq_nonneg ‖⟪a p,v i⟫_ℂ‖,sq_nonneg ‖⟪b p,v i⟫_ℂ‖]

theorem mem [TopologicalSpace.SeparableSpace H] (h : Family μ k g) :
    MemLp k 2 μ :=
  h.finite.mono' (strong h) (ae_of_all _ h.majorant)

theorem diagonal [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] Lp ℂ 2 μ} (t : Rows T k) (h : MemLp k 2 μ) :
    Diagonal (adjoint T ∘L T) (fun W => ∫ p, ⟪k p,W (k p)⟫_ℂ ∂μ) := by
  intro L R I b
  let _ := HilbertRows.countable b
  have d := sum ((adjoint R).continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (L.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (square h (adjoint R)) (square h L) b
  simp only [adjoint_inner_left] at d
  refine d.congr_fun fun i => ?_
  change ⟪b i,L (adjoint T (T (R (b i))))⟫_ℂ = _
  rw [← adjoint_inner_left,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [t (adjoint L (b i)),t (R (b i))] with p u v
  rw [u,v,RCLike.inner_apply,adjoint_inner_right]
  change _ * conj ⟪L (k p),b i⟫_ℂ = _
  rw [inner_conj_symm]

end Continuum.FrameIntegral
