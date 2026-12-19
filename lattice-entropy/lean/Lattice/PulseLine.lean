module

public import Lattice.PulseBounds

/-!
# The one-dimensional profile and the mass of its sharp jump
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
namespace Lattice.PulseLine

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}

def phi (F : ℝ → ℝ → ℝ) (x : ℝ) := ∫ s : ℝ, F s (s+x)

def mass (q : ℝ) := ∫ s : ℝ, decay q s

theorem mass_nonneg (q : ℝ) : 0 ≤ mass q :=
  integral_nonneg fun s => (Pulse.positive q s).le

theorem indicator (x s : ℝ) :
    jump s (s+x) = (Ico (min (-x) 0) (max (-x) 0)).indicator (fun _ => (1:ℝ)) s := by
  by_cases v : 0 ≤ x
  · rw [min_eq_left (neg_nonpos.mpr v),max_eq_right (neg_nonpos.mpr v)]
    by_cases j : s < -x
    · simp [jump,edge,show s < 0 by linarith,show s+x < 0 by linarith,not_le.mpr j]
    by_cases t : s < 0
    · simp [jump,edge,t,not_lt.mp j,show ¬s+x < 0 by linarith]
    · simp [jump,edge,t,show ¬s+x < 0 by linarith]
  · have u : 0 ≤ -x := by linarith
    rw [min_eq_right u,max_eq_left u]
    by_cases j : s < 0
    · simp [jump,edge,j,show s+x < 0 by linarith,not_le.mpr j]
    by_cases t : s < -x
    · simp [jump,edge,j,not_lt.mp j,t,show s+x < 0 by linarith]
    · simp [jump,edge,j,t,show ¬s+x < 0 by linarith]

theorem jump_integrable (x : ℝ) : Integrable (fun s => jump s (s+x)) := by
  simp_rw [indicator]
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

theorem jump_mass (x : ℝ) : (∫ s : ℝ, jump s (s+x)) = |x| := by
  simp_rw [indicator]
  rw [integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico,smul_eq_mul,mul_one]
  rcases le_total 0 x with h|h
  · simp [abs_of_nonneg h,h]
  · simp [abs_of_nonpos h,h]

theorem measurable (h : Model F w q K) : Measurable (phi F) := by
  have c : Continuous (fun z : ℝ × ℝ => F z.2 (z.2+z.1)) :=
    h.cont.comp (show Continuous (fun z : ℝ × ℝ => (z.2,z.2+z.1)) by fun_prop)
  exact c.stronglyMeasurable.integral_prod_right'.measurable

theorem even (h : Model F w q K) (x : ℝ) : phi F (-x) = phi F x := by
  unfold phi
  rw [← integral_add_right_eq_self (fun s => F s (s + -x)) x]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro s
  simp only [add_assoc,add_neg_cancel,add_zero,h.symm s (s+x)]

theorem residual (h : Model F w q K) (x : ℝ) :
    Integrable (fun s => F s (s+x)-w*jump s (s+x)) := by
  have d := Pulse.integrable h.pos
  have c : Continuous (fun s : ℝ => F s (s+x)) :=
    h.cont.comp (show Continuous (fun s : ℝ => (s,s+x)) by fun_prop)
  refine ((d.add (d.comp_add_right x)).const_mul K).mono'
    (c.aestronglyMeasurable.sub ((jump_integrable x).const_mul w).aestronglyMeasurable) ?_
  exact ae_of_all _ fun s => by
    simpa only [Real.norm_eq_abs,Pi.add_apply] using h.large s (s+x)

theorem integrable (h : Model F w q K) (x : ℝ) :
    Integrable (fun s => F s (s+x)) := by
  simpa only [Pi.add_def,sub_add_cancel] using (residual h x).add ((jump_integrable x).const_mul w)

theorem large (h : Model F w q K) (x : ℝ) : |phi F x - w * (|x|)| ≤ 2*K*mass q := by
  have d := Pulse.integrable h.pos
  rw [phi,← jump_mass x,← integral_const_mul,
    ← integral_sub (integrable h x) ((jump_integrable x).const_mul w)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (residual h x).abs
    ((d.add (d.comp_add_right x)).const_mul K) (fun s => h.large s (s+x))).trans_eq ?_
  simp only [Pi.add_def,integral_const_mul,integral_add d (d.comp_add_right x),
    integral_add_right_eq_self,mass]
  ring

theorem small (h : Model F w q K) (hx : |x| ≤ 1) :
    |phi F x| ≤ K*mass q*x^2 := by
  have d := Pulse.integrable h.pos
  unfold phi
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (integrable h x).abs ((d.const_mul K).mul_const (x^2)) ?_).trans_eq ?_
  · intro s
    have e : s-(s+x) = -x := by ring
    simpa only [e,neg_sq] using h.small s (s+x) (by rwa [e,abs_neg])
  · rw [integral_mul_const,integral_const_mul,mass]

theorem zero (h : Model F w q K) : phi F 0 = 0 := by
  have i := small h (by simp : |(0:ℝ)| ≤ 1)
  simpa using i

end Lattice.PulseLine
