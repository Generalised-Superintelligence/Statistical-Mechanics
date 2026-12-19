module

public import Lattice.PulseSigned

/-!
# An integrable bound after dilation in the energy coordinate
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
namespace Lattice.PulseSlice

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}
variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)} {B r : ℝ}
variable (a : Chart volume σ S g (shift g) B r)

def line (F : ℝ → ℝ → ℝ) (v : EuclideanSpace ℝ d) (x : X) (T s : ℝ) :=
  a.jac x (T*s) * sample g F T v (a.point x (T*s))

def major (B K q : ℝ) (v : EuclideanSpace ℝ d) := B*K*(1+exp (q*(B*‖v‖)))

theorem decay_shift {u t D : ℝ} (p : 0 < q) (e : |u-t| ≤ D) :
    decay q u ≤ exp (q*D)*decay q t := by
  rw [decay,decay,← exp_add,exp_le_exp]
  have j := abs_add_le u (t-u)
  rw [add_sub_cancel,abs_sub_comm t] at j
  nlinarith

theorem slope_scale (S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d))
    (v : EuclideanSpace ℝ d) (x : X) (T : ℝ) :
    slope S (T • v) x = T * slope S v x := by
  rw [Continuum.ThresholdBand.slope,Continuum.ThresholdBand.slope,real_inner_smul_right]
  ring

theorem norm_scale (ht : 0 < T) (v : EuclideanSpace ℝ d) : ‖T • v‖ = T*‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]

theorem level (ht : 0 < T) (x : X) (s : ℝ) (ne : a.jac x (T*s) ≠ 0) :
    g (a.point x (T*s)) / T = s := by rw [a.level _ _ ne,mul_div_cancel_left₀ _ ht.ne']

theorem bound (b : 0 ≤ B) (h : Model F 0 q K) (ht : 0 < T) (l : ‖T • v‖ ≤ r)
    (x : X) (s : ℝ) :
    |line a F v x T s| ≤ major B K q v * decay q s := by
  have k := h.nonneg
  have ps := Pulse.positive q s
  rw [line,sample]
  by_cases ne : a.jac x (T*s) = 0
  · rw [ne,zero_mul,abs_zero]
    unfold major
    positivity
  rw [abs_mul,level a ht _ _ ne]
  let z := shift g (T • v) (a.point x (T*s))
  have u := a.line (T • v) l x
  have e : |z/T-s| ≤ B*‖v‖ := by
    rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (u.shift _ ne).trans_eq (by rw [norm_scale ht];ring)
  refine (mul_le_mul (u.jacobian _) (tails h s (z/T)) (abs_nonneg _) b).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (decay_shift h.pos e)) k) b).trans_eq (by unfold major;ring)

theorem measurable (h : Model F 0 q K) (v : EuclideanSpace ℝ d) (x : X) (T : ℝ) :
    Measurable (line a F v x T) :=
  ((a.measurable x).comp (measurable_const.mul measurable_id)).mul
    ((PulseBand.measurable a.regular h T v).comp
      ((a.coordinate x).comp (measurable_const.mul measurable_id)))

theorem integrable (b : 0 ≤ B) (h : Model F 0 q K) (ht : 0 < T) (l : ‖T • v‖ ≤ r)
    (x : X) : Integrable (line a F v x T) :=
  ((Pulse.integrable h.pos).const_mul (major B K q v)).mono'
    (measurable a h v x T).aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs];exact bound a b h ht l x s)

theorem undilated (b : 0 ≤ B) (h : Model F 0 q K) (ht : 0 < T) (l : ‖T • v‖ ≤ r)
    (x : X) :
    Integrable (fun s => a.jac x s * sample g F T v (a.point x s)) :=
  (integrable_comp_mul_left_iff _ ht.ne').mp (integrable a b h ht l x)

theorem dilate (F : ℝ → ℝ → ℝ) (ht : 0 < T) (v : EuclideanSpace ℝ d) (x : X) :
    (∫ s, line a F v x T s) =
      (∫ s, a.jac x s * sample g F T v (a.point x s))/T := by
  have u := Measure.integral_comp_mul_left
    (fun s => a.jac x s * sample g F T v (a.point x s)) T
  rw [abs_inv,abs_of_pos ht,smul_eq_mul,inv_mul_eq_div] at u
  exact u

end Lattice.PulseSlice
