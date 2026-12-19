module

public import Lattice.PulseTangent

/-!
# Passing from a single energy line to the whole level surface
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
open scoped RealInnerProductSpace Lattice.Symbol Lattice.Angular ENNReal
open UnitAddTorus
open Lattice.LevelChart (Coordinates lift)
open Lattice.ThresholdVariance (shift)
open Continuum.ThresholdBand (slope Chart)
open Continuum.Directions (Sphere)
open Lattice.PulseBand (sample scaled tails bounded)
open Lattice.PulseSlice (line major norm_scale slope_scale)
open Lattice.PulseTangent (linear shrink)
namespace Lattice.PulseSurface

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}
variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)} {B r : ℝ}
variable (a : Chart volume σ S g (shift g) B r)

def inside (F : ℝ → ℝ → ℝ) (v : EuclideanSpace ℝ d) (T : ℝ) (x : X) :=
  ∫ s, line a F v x T s

def profile (S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)) (F : ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ d) (x : X) := (S.speed x)⁻¹*phi F (slope S v x)

def outside (F : ℝ → ℝ → ℝ) (v : EuclideanSpace ℝ d) (T : ℝ) :=
  (∫ z, sample g F T v z ∂a.outside)/T

theorem split (b : 0 ≤ B) (h : Model F 0 q K) (ht : 0 < T) (l : ‖T • v‖ ≤ r) :
    Integrable (inside a F v T) σ ∧
    scaled g F T v = 2*(outside a F v T+∫ x, inside a F v T x ∂σ) := by
  obtain ⟨j,u⟩ := PulseSigned.expand a (PulseBand.measurable a.regular h T v)
    (le_max_left 1 (2*K)) (fun z => (bounded h _ _).trans (le_max_right ..))
    (PulseSlice.undilated a b h ht l)
  unfold inside
  simp_rw [PulseSlice.dilate a F ht]
  refine ⟨j.div_const T,?_⟩
  rw [scaled,outside,integral_div,← add_div,← u]
  ring

theorem uniform (b : 0 ≤ B) (h : Model F 0 q K) (ht : 0 < T) (l : ‖T • v‖ ≤ r)
    (x : X) : ‖inside a F v T x‖ ≤ major B K q v * mass q := by
  rw [inside,Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ?_
  exact (integral_mono (PulseSlice.integrable a b h ht l x).abs
    ((Pulse.integrable h.pos).const_mul _) (PulseSlice.bound a b h ht l x)).trans_eq
    (integral_const_mul ..)

variable [IsFiniteMeasure σ]

theorem convergence (b : 0 ≤ B) (h : Model F 0 q K) (v : EuclideanSpace ℝ d) :
    Tendsto (fun T : ℝ => ∫ x, inside a F v T x ∂σ) (𝓝[>] 0)
      (𝓝 (∫ x, profile S F v x ∂σ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => major B K q v * mass q)
    ?_ ?_ (integrable_const _) (ae_of_all _ (PulseTangent.limit a b h v))
  · filter_upwards [shrink a.positive v] with T ht
    exact (split a b h ht.1 ht.2).1.aestronglyMeasurable
  · filter_upwards [shrink a.positive v] with T ht
    exact ae_of_all _ (uniform a b h ht.1 ht.2)

#print axioms convergence

end Lattice.PulseSurface
