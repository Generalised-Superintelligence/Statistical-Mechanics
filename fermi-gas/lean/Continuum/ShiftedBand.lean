module

public import Continuum.Band

/-!
# The exact frequency shells exposed by one modulation
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.FermiSpectrum
open Continuum.GramSeries (quad)
open Continuum.PhaseModulation
open Continuum.PositiveTrace (Spectrum)
open Continuum.RenyiTrace
open Continuum.CutTrace (Represents)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
open Continuum.MixedReduction (Functional)
open Continuum.OrthogonalJoin (embed)
open scoped Pointwise
open Continuum.Band (Window Dom kernel move diff data)
open Continuum.Mixer (UnitaryMap)
namespace Continuum.ShiftedBand

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (D Γ U : Window E) (a : E)

abbrev mode (D : Window E) (a : E) : Dom D →L[ℂ] Dom D := shift a

theorem inverse (f : Dom D) : mode D a (mode D (-a) f) = f := by
  apply Lp.ext
  filter_upwards [action a (shift (-a) f),action (-a) f] with p h k
  change shift a (shift (-a) f) p = _
  rw [h,k,← mul_assoc,phase,phase,inner_neg_left,neg_neg,Complex.ofReal_neg,neg_mul,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem unit : UnitaryMap (mode D a) := by
  have h (x : Dom D) : adjoint (mode D a) (mode D a x) = x := by
    apply ext_inner_left ℂ
    intro y
    rw [adjoint_inner_right]
    exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (mode D a)).mp (PhaseModulation.isometry a) _ _
  refine ⟨h,?_⟩
  intro x
  have v := h (mode D (-a) x)
  rw [inverse] at v
  rw [v,inverse]

theorem conjugate :
    adjoint (mode D a) ∘L kernel D Γ ∘L mode D a = kernel D (move Γ a) := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change ⟪adjoint (mode D a) (kernel D Γ (mode D a x)),x⟫_ℂ = ⟪kernel D (move Γ a) x,x⟫_ℂ
  rw [adjoint_inner_left,Band.diagonal,Band.diagonal,
    ← integral_indicator Γ.measurable,← integral_indicator (move Γ a).measurable,
    ← integral_sub_right_eq_self (Γ.region.indicator (fun p => ‖value (mode D a x) p‖^2)) a]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  by_cases h : p-a ∈ Γ.region
  · rw [indicator_of_mem h,indicator_of_mem (show p ∈ (move Γ a).region from h),
      mode,← translate,sub_add_cancel]
  rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ (move Γ a).region from h)]

theorem difference :
    comm (mode D a) (kernel D Γ) =
      mode D a ∘L (kernel D (diff Γ (move Γ a)) - kernel D (diff (move Γ a) Γ)) := by
  rw [← Band.subtract,← conjugate]
  apply ContinuousLinearMap.ext
  intro f
  rw [PhaseDefect.comm,sub_apply,comp_apply,comp_apply,comp_apply,sub_apply,comp_apply,comp_apply,
    map_sub,(unit D a).2]

theorem cover {q : ℝ} (p : 0 < q) (t : q < 1)
    {ι : Type*} [Fintype ι] {v : ι → E} (b : FermiCover.Covers U.region Γ.region v) :
    Cost (kernel D Γ) q (Fintype.card ι * Band.trace U D (fun x => x^q)) := by
  have k : Renyi.Admissible (fun r => r ^ q) :=
    ⟨q,1,p,zero_le_one,fun _ l => ⟨Real.rpow_nonneg l.1 _,by simp⟩⟩
  have l := FourierDuality.transport (data D Γ) (data Γ D) k (Real.zero_rpow p.ne')
  exact RankBound.positive
    (FermiCover.spectrum D.measurable D.bounded Γ.measurable Γ.bounded (data D Γ))
    ((data D Γ).powers _ p)
    (l.le.trans (FermiCover.bound Γ.measurable Γ.bounded D.measurable D.bounded
      U.measurable U.bounded (data Γ D) (data U D) b p t))

def Shell (Γ : Window E) (a : E) : Set E :=
  (diff Γ (move Γ a)).region ∪ (diff (move Γ a) Γ).region

/-- A single finite cover of the symmetric difference suffices. -/
theorem bound {q : ℝ} (p : 0 < q) (t : q < 1)
    {ι : Type*} [Fintype ι] {v : ι → E} (b : FermiCover.Covers U.region (Shell Γ a) v) :
    Cost (comm (mode D a) (kernel D Γ)) q
      (2*(Fintype.card ι * Band.trace U D (fun x => x^q))) := by
  rw [difference,two_mul]
  have l := cover D (diff Γ (move Γ a)) U p t (v := v) (fun x h => b x (Or.inl h))
  have r := cover D (diff (move Γ a) Γ) U p t (v := v) (fun x h => b x (Or.inr h))
  have j := RankBound.sandwich (RankBound.sub l r) (mode D a) (ContinuousLinearMap.id ℂ (Dom D))
    (PhaseModulation.bound _ _) (opNorm_le_bound _ zero_le_one (by simp))
  rw [adjoint_id,comp_id] at j
  exact j

end Continuum.ShiftedBand
