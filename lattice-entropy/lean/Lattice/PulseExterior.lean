module

public import Lattice.PulseSurface

/-!
# The cold limit of the rescaled signed increment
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
namespace Lattice.PulseExterior

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}
variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)} {B r : ℝ}
variable (a : Chart volume σ S g (shift g) B r)

theorem away (p : 0 < q) (ht : 0 < T) {s : ℝ} (e : 1 ≤ B*|s|) :
    decay q (s/T) ≤ (B/(q/2)*T)^2 := by
  have j : decay q (s/T) = (decay (q/2) (s/T))^2 := by
    rw [decay,decay,sq,← exp_add]
    congr 1
    ring
  rw [j]
  refine pow_le_pow_left₀ (Pulse.positive ..).le ?_ 2
  rw [PulseBand.tail (half_pos p) ht]
  exact (LevelCooling.tail_le (div_pos ht (half_pos p)) e).trans_eq (by ring)

theorem bound (b : 0 ≤ B) (h : Model F 0 q K) (ht : 0 < T) (l : ‖T • v‖ ≤ r) :
    |PulseSurface.outside a F v T| ≤
      2*K*(B/(q/2))^2 * a.outside.real univ * T := by
  let _ := a.compact
  rw [PulseSurface.outside,abs_div,abs_of_pos ht,div_le_iff₀ ht,← Real.norm_eq_abs]
  have d : ∀ᵐ z ∂a.outside, ‖sample g F T v z‖ ≤ 2*K*(B/(q/2)*T)^2 := by
    filter_upwards [a.away _ l] with z j
    have u := j.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left ..) b)
    have w := j.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right ..) b)
    rw [Real.norm_eq_abs,sample]
    exact (tails h _ _).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (away h.pos ht u) (away h.pos ht w)) h.nonneg).trans_eq (by ring))
  exact (norm_integral_le_of_norm_le_const d).trans_eq (by ring)

theorem vanishes (b : 0 ≤ B) (h : Model F 0 q K) (v : EuclideanSpace ℝ d) :
    Tendsto (PulseSurface.outside a F v) (𝓝[>] 0) (𝓝 0) := by
  refine PulseTangent.linear (A := 2*K*(B/(q/2))^2 * a.outside.real univ) ?_
  filter_upwards [shrink a.positive v] with T ht
  rw [sub_zero]
  exact bound a b h ht.1 ht.2

variable [IsFiniteMeasure σ]

include a in
theorem limit (b : 0 ≤ B) (h : Model F 0 q K) (v : EuclideanSpace ℝ d) :
    Tendsto (fun T => scaled g F T v) (𝓝[>] 0)
      (𝓝 (2*∫ x, (S.speed x)⁻¹*phi F (slope S v x) ∂σ)) := by
  have j := ((vanishes a b h v).add (PulseSurface.convergence a b h v)).const_mul 2
  rw [zero_add] at j
  refine j.congr' ?_
  filter_upwards [shrink a.positive v] with T ht
  exact (PulseSurface.split a b h ht.1 ht.2).2.symm

#print axioms limit

end Lattice.PulseExterior
