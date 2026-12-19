module

public import Lattice.PulseSlice

/-!
# The tangent profile at a fixed direction and energy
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
namespace Lattice.PulseTangent

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}
variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)} {B r : ℝ}
variable (a : Chart volume σ S g (shift g) B r)

theorem shrink {r : ℝ} (e : 0 < r) (v : EuclideanSpace ℝ d) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < T ∧ ‖T • v‖ ≤ r := by
  have p : Tendsto (fun T : ℝ => ‖T • v‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul,norm_zero] using
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := v))).norm
  exact eventually_mem_nhdsWithin.and (p.eventually (ge_mem_nhds e))

theorem linear {u : ℝ → ℝ} {c A : ℝ}
    (h : ∀ᶠ T in 𝓝[>] (0:ℝ), |u T-c| ≤ A*T) :
    Tendsto u (𝓝[>] 0) (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun T => A*T) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · simpa only [Real.norm_eq_abs] using h
  · simpa using (tendsto_const_nhds (x := A)).mul
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds)

theorem jacobian (x : X) (s : ℝ) :
    Tendsto (fun T : ℝ => a.jac x (T*s)) (𝓝[>] 0) (𝓝 (S.speed x)⁻¹) := by
  refine linear (A := B*|s|) ?_
  filter_upwards [eventually_mem_nhdsWithin] with T ht
  have l := a.line 0 (by simpa using a.positive.le) x
  exact (l.variation _).trans_eq (by rw [abs_mul,abs_of_pos (show 0 < T from ht)];ring)

theorem active (x : X) (s : ℝ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), a.jac x (T*s) ≠ 0 :=
  (jacobian a x s).eventually_ne (inv_pos.mpr (S.positive x)).ne'

theorem tangent (v : EuclideanSpace ℝ d) (x : X) (s : ℝ) :
    Tendsto (fun T : ℝ => shift g (T • v) (a.point x (T*s))/T)
      (𝓝[>] 0) (𝓝 (s+slope S v x)) := by
  refine linear (A := B*‖v‖*(|s|+‖v‖)) ?_
  filter_upwards [shrink a.positive v,active a x s] with T ht ne
  have j := (a.line _ ht.2 x).remainder _ ne
  rw [slope_scale,norm_scale ht.1,abs_mul,abs_of_pos ht.1] at j
  rw [div_sub' ht.1.ne',abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1,mul_add T]
  exact j.trans_eq (by ring)

theorem point (h : Model F 0 q K) (v : EuclideanSpace ℝ d) (x : X) (s : ℝ) :
    Tendsto (fun T : ℝ => line a F v x T s) (𝓝[>] 0)
      (𝓝 ((S.speed x)⁻¹ * F s (s+slope S v x))) := by
  have t := (tendsto_const_nhds (x := s)).prodMk_nhds (tangent a v x s)
  have u := (jacobian a x s).mul ((h.cont.tendsto _).comp t)
  refine u.congr' ?_
  filter_upwards [active a x s,eventually_mem_nhdsWithin] with T ne ht
  rw [line,sample,PulseSlice.level a ht x s ne]
  rfl

theorem limit (b : 0 ≤ B) (h : Model F 0 q K) (v : EuclideanSpace ℝ d) (x : X) :
    Tendsto (fun T : ℝ => ∫ s, line a F v x T s) (𝓝[>] 0)
      (𝓝 ((S.speed x)⁻¹ * phi F (slope S v x))) := by
  rw [phi,← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => major B K q v*decay q s)
    (.of_forall fun T => (PulseSlice.measurable a h v x T).aestronglyMeasurable)
    ?_ ((Pulse.integrable h.pos).const_mul _) (ae_of_all _ (point a h v x))
  filter_upwards [shrink a.positive v] with T ht
  exact ae_of_all _ fun s => by rw [Real.norm_eq_abs];exact PulseSlice.bound a b h ht.1 ht.2 x s

end Lattice.PulseTangent
