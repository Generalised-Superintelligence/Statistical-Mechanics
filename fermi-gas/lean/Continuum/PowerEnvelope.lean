module

public import Continuum.TraceExcess

/-!
# Eigenvalue powers in a dilated frequency window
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
namespace Continuum.PowerEnvelope

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

def moment (X Γ : Window E) (q : ℝ) := ∑' j, (data X Γ).level j ^ q

theorem nonneg (X Γ : Window E) (q : ℝ) : 0 ≤ moment X Γ q :=
  tsum_nonneg fun i => Real.rpow_nonneg ((data X Γ).interval i).1 _

theorem exchange (X Γ : Window E) (p : 0 < q) : moment X Γ q = moment Γ X q := by
  have w : Renyi.Admissible (fun x => x^q) :=
    ⟨q,1,p,zero_le_one,fun _ l => ⟨Real.rpow_nonneg l.1 _,by simp⟩⟩
  exact FourierDuality.transport (data X Γ) (data Γ X) w (Real.zero_rpow p.ne')

theorem mono (Γ : Window E) (p : q ∈ Ioo (0:ℝ) 1) (w : X.region ⊆ D.region) :
    moment X Γ q ≤ moment D Γ q := by
  have k : FermiCover.Covers D.region X.region (fun _ : Unit => (0:E)) :=
    fun _ h => ⟨(),by simpa only [sub_zero] using w h⟩
  simpa only [moment,Fintype.card_unit,Nat.cast_one,one_mul] using
    FermiCover.bound X.measurable X.bounded Γ.measurable Γ.bounded D.measurable D.bounded
      (data X Γ) (data D Γ) k p.1 p.2

omit [BorelSpace E] in
theorem chart (Γ : Window E) : PatchCover.Chart (Module.finrank ℝ E) Γ.region := by
  let L := (LinearEquiv.ofFinrankEq (Fin (Module.finrank ℝ E) → ℝ) E
    (Module.finrank_fin_fun ℝ)).toContinuousLinearEquiv
  refine ⟨L.symm '' Γ.region,L,‖L.toContinuousLinearMap‖₊,
    L.symm.toContinuousLinearMap.lipschitzWith.isBounded_image Γ.bounded,
    L.toContinuousLinearMap.lipschitzWith.lipschitzOnWith,fun x h =>
      ⟨L.symm x,⟨x,h,rfl⟩,L.apply_symm_apply x⟩⟩

theorem uniform (D Γ : Window E) (p : q ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {X : Window E} {r : ℝ}, X.region ⊆ D.region → 1 ≤ r →
      moment (scale Γ r) X q ≤ A * r^Module.finrank ℝ E := by
  obtain ⟨M,m,h⟩ := PatchCover.chart (chart Γ)
  have z := nonneg (tile E) D q
  refine ⟨M * moment (tile E) D q,mul_nonneg m z,?_⟩
  intro X r x u
  rw [exchange _ _ p.1]
  refine (mono _ p x).trans ?_
  rw [exchange _ _ p.1]
  obtain ⟨v,w,b⟩ := h r u
  have c : FermiCover.Covers (tile E).region (scale Γ r).region (fun i : v => i.val) := by
    rintro _ ⟨y,q,rfl⟩
    obtain ⟨a,d,t⟩ := b y q
    exact ⟨⟨a,d⟩,Metric.mem_closedBall.mpr (by
      rw [dist_zero_right,← dist_eq_norm]
      exact t.trans (by norm_num : (1:ℝ) ≤ 2))⟩
  refine (FermiCover.bound (scale Γ r).measurable (scale Γ r).bounded D.measurable D.bounded
    (tile E).measurable (tile E).bounded (data _ _) (data _ _) c p.1 p.2).trans ?_
  rw [Fintype.card_coe,mul_right_comm M]
  exact mul_le_mul_of_nonneg_right w z

theorem scaled_volume (Γ : Window E) (p : 0 < r) :
    volume.real (scale Γ r).region = r^Module.finrank ℝ E * volume.real Γ.region := by
  change volume.real (r • Γ.region) = _
  rw [Measure.real,Measure.addHaar_smul_of_nonneg _ p.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Measure.real]

theorem maximum (Γ X : Window E) (p : 0 < r) (i : (data (scale Γ r) X).I) :
    (data (scale Γ r) X).level i ≤
      r^Module.finrank ℝ E * volume.real Γ.region * (unitMass E * volume.real X.region) := by
  have h := FermiSpectrum.trace (data (scale Γ r) X)
  rw [scaled_volume Γ p] at h
  exact (h.summable.le_tsum i (fun j _ => ((data _ _).interval j).1)).trans_eq h.tsum_eq

end Continuum.PowerEnvelope
