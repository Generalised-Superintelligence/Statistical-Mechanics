module

public import Dipolar.ThermalWindows
public import Thermal.InvariantLaw

/-!
# Transporting the physical Gibbs law

Push the full probability measure through the coordinate and sign
identification. The image is stationary, and every finite pattern test
has the same probability in either presentation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Pure Thermal.SquareSignal Thermal.Patterns
open Dipolar.Stationary Dipolar.PlaneKernel Dipolar.GibbsEnergy
open Dipolar.GibbsStability Dipolar.GibbsStripes Dipolar.PatternTable
open Dipolar.Moments (threshold)

namespace Dipolar.PhysicalLaw

def transport (μ : Law Plane) : Measure Config := (μ : Measure State).map config

theorem continuous : Continuous config := continuous_pi fun b =>
  (continuous_of_discreteTopology (f := fun u : Bool => !u)).comp
    (continuous_apply (point.symm b))

instance (μ : Law Plane) : IsProbabilityMeasure (transport μ) := by
  change IsProbabilityMeasure (μ.map config : Measure Config)
  infer_instance

variable {μ : Law Plane} {J : ℝ}

theorem invariant (inv : Thermal.PeriodicDefects.Invariant μ) :
    Invariant (transport μ) := by
  intro b
  obtain ⟨i,rfl⟩ := point.surjective b
  refine ⟨(shift _).measurable,?_⟩
  have e : shift (point i) ∘ config = config ∘ (fun q => move q i) :=
    funext fun q => (translate q i).symm
  rw [transport,Measure.map_map (shift _).measurable continuous.measurable,e,
    ← Measure.map_map continuous.measurable (inv i).measurable,(inv i).map_eq]

def test (S : Finset Site) := S.map point.symm.toEquiv.toEmbedding
def phases (J : ℝ) (q : State) := listed J (config q)

theorem inverse (S : Finset Site) : sites (test S) = S := by
  ext b
  simp [sites,test]

theorem probability (μ : Law Plane) (J : ℝ) (S : Finset Site) :
    (transport μ).real (BlockTest.bad (listed J) S) =
    Thermal.PeriodicDefects.chance μ (phases J) (test S) 0 := by
  have e : config ⁻¹' BlockTest.bad (listed J) S =
      Thermal.PeriodicDefects.bad (phases J) (test S) 0 := by
    ext x
    have h := centers (P := phases J) (Q := listed J) (fun _ => Iff.rfl) (test S) x
    rw [inverse] at h
    change config x ∈ BlockTest.bad (listed J) S ↔ (0:Plane) ∈ defects (phases J) (test S) x
    rw [← shift_zero (config x)]
    change (0:Site) ∈ PeriodizeChange.sites (listed J) S (config x) ↔ _
    rw [h]
    simp
  unfold transport Thermal.PeriodicDefects.chance Measure.real
  rw [Measure.map_apply continuous.measurable (BlockTest.closed _ _).measurableSet,e]

theorem nonempty (J : ℝ) : ∃ q, phases J q := by
  obtain ⟨x,h⟩ := (GroundStates.rows J).2.2.1
  obtain ⟨q,rfl⟩ := onto x
  exact ⟨q,h⟩

theorem common (J : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ q, phases J q → Thermal.Periodic.Repeats n q := by
  obtain ⟨q,h,b,_⟩ := nonempty J
  refine ⟨2 * (h+1).factorial,by positivity,?_⟩
  rintro x ⟨k,w,f⟩
  exact repeats w.1 ((shape w.1 _ x).mp f) (Nat.mul_dvd_mul_left _
    (Nat.dvd_factorial w.1 (max_width b w)))

theorem cost (a : J ≠ threshold) : Stability J (phases J) :=
  GibbsStability.transfer (fun _ => Iff.rfl) (Peierls.all a)

theorem bound (a : J ≠ threshold) (S : Finset Site) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ K : ℝ, ∀ μ : Law Plane,
      Thermal.Specification.IsGibbs (Thermal.Specification.dipolar K) β μ →
      Thermal.PeriodicDefects.Invariant μ →
      (transport μ).real (BlockTest.bad (listed J) S) ≤
        4 * β * |K-J| + Real.exp (1-β*κ) := by
  obtain ⟨q,hq⟩ := nonempty J
  obtain ⟨n,p,r⟩ := common J
  obtain ⟨κ,h,w⟩ := Thermal.PeriodicDefects.stable p hq r (cost a) (test S)
  refine ⟨κ,h,fun β temp K μ law inv => ?_⟩
  rw [probability]
  exact w β temp K μ law inv _

end Dipolar.PhysicalLaw
