module

public import Dipolar.Accumulation
public import Dipolar.WindowGlue

/-!
# Local stability for all square windows

A single constant works simultaneously for all sizes with the area
factor. The exceptional exchange has no such constant even for the
smallest nontrivial square.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.Stationary Dipolar.PatternTable Dipolar.SpectralLaw
open Dipolar.OpenHamiltonian Dipolar.BlockTest Dipolar.PeriodizeChange
open Dipolar.PlaneKernel (Site)
open Dipolar.PlaneEnergy (energy)
open Dipolar.CriticalField (minimum)
open Dipolar.Moments (threshold)

namespace Dipolar.LocalStability

def Quadratic (J : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    c * μ.real (bad (listed J) (box n)) ≤
      TiledSquare.area n * (energy μ J 0 - minimum J 0)

variable {P : Config → Prop} {J E : ℝ} {x : Config} {μ : Measure Config} [IsProbabilityMeasure μ]

theorem translated (g : ClosedUnderShifts P) {S : Finset Site} {i : Site} {b : ℕ}
    (d : CellChange.Fits b i S) (inv : Invariant μ) :
    μ.real (bad P S) ≤ μ.real (bad P (box b)) := by
  have t : bad P S ⊆ shift (-i) ⁻¹' bad P (box b) := by
    intro y h z k
    obtain ⟨a,u,v⟩ := h _ (g _ k i)
    exact ⟨a+i,d a u,by rwa [shift_apply,add_neg_cancel_right]⟩
  exact (measureReal_mono t (measure_ne_top _ _)).trans_eq
    ((inv (-i)).measureReal_preimage (BlockTest.closed _ _).measurableSet.nullMeasurableSet)

theorem from_changes (g : ClosedUnderShifts P) (p : P x)
    (d : Tendsto (fun n => density n x J 0) atTop (𝓝 E))
    (w : PeriodizeChange.Peierls J P) : Penalty P (fun μ => energy μ J 0 - E) := by
  intro S
  obtain ⟨n,f⟩ := (fits (p:=1) one_pos S).exists
  obtain ⟨c,h,v⟩ := w (box (PeriodizeChange.size 1 n))
  refine ⟨c,h,fun μ pr inv => ?_⟩
  exact (mul_le_mul_of_nonneg_left (translated g f inv) h.le).trans
    (DensityConverse.converse h (v _ p) d inv)

theorem penalty_all (l : J ≠ threshold) :
    Penalty (listed J) (fun μ => energy μ J 0 - minimum J 0) := by
  obtain ⟨x,q⟩ := (GroundStates.rows J).2.2.1
  refine from_changes (PatternTable.closed _ _) q ?_ (Peierls.all l)
  simpa only [shift_zero] using (GroundStates.rows J).2.2.2.1 x q (fun _ => 0)

theorem uniform_sizes (l : J ≠ threshold) : Quadratic J :=
  WindowGlue.quadratic (PatternTable.closed _ _) (GroundStates.rows J).1 (penalty_all l)

theorem threshold_obstruction {c : ℝ} (h : 0 < c) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧
      energy μ threshold 0 - minimum threshold 0 < c * μ.real (bad (listed threshold) (box 1)) := by
  obtain ⟨μ,p,i,u⟩ := Accumulation.beats (J:=threshold-c/2) (by linarith only [h])
  have m := ZeroField.selected (le_refl threshold) (FirstBand.lower_band FirstBand.above.le)
  refine ⟨μ,p,i,?_⟩
  rw [CriticalField.stripe_inf m,FirstBand.one]
  have r := mul_le_mul_of_nonneg_left (Accumulation.slope_mean μ) h.le
  unfold energy PlaneEnergy.bulk at u ⊢
  unfold Corners.east Corners.north at r
  linarith only [r,u]

theorem exact_criterion (J : ℝ) : Quadratic J ↔ J ≠ threshold := by
  refine ⟨?_,uniform_sizes⟩
  rintro ⟨c,h,v⟩ rfl
  obtain ⟨μ,p,i,u⟩ := threshold_obstruction (div_pos h (TiledSquare.area_pos 1))
  rw [div_mul_eq_mul_div,lt_div_iff₀ (TiledSquare.area_pos 1),mul_comm _ (TiledSquare.area 1)] at u
  exact (v 1 μ p i).not_gt u

end Dipolar.LocalStability
