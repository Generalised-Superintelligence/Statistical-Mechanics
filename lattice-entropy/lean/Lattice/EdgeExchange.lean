module

public import Lattice.EdgeWindow

/-!
# Absolute integrability in both frequency and displacement
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped Classical
open Continuum.ChordEuler (logDensity unitKernel)
open Continuum.SinhWindow (weight)
open Continuum.ExponentialChord (rise)
open Continuum.RayDeficit (finitePart centered)
open Lattice.PulseKernel (value)
open Lattice.PulseLine (phi)
open Lattice.PulseIntegral (density total)
open Lattice.LayerTransfer (variance)
open Continuum.ChordEuler (integrable_unitKernel integral_unitKernel kernel_rescale)
open Continuum.AbsoluteCosine (test)
open Lattice.EdgeWindow (diff scale positive)
namespace Lattice.EdgeExchange

variable {t x : ℝ}

def mix (t x : ℝ) := (2*diff t/t^2)*test t 0 x

theorem double (f : ℝ → ℝ) (h : ∀ t, f (-t) = f t) :
    (∫ t, f t) = 2 * ∫ t in Ioi (0:ℝ), f t := by
  rw [← integral_comp_abs]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by rcases abs_choice t with e|e <;> simp [e,h t]

theorem reflect (x t : ℝ) : test x 0 (-t) = test x 0 t := by
  simp [test,neg_mul]

theorem mass (ht : 0 < t) : (∫ x in Ioi (0:ℝ), test t 0 x) = t/2 := by
  have j := Continuum.AbsoluteCosine.formula t
  rw [double _ (reflect t),abs_of_pos ht] at j
  linarith

theorem inner (ht : 0 < t) : (∫ x in Ioi (0:ℝ), mix t x) = diff t/t := by
  unfold mix
  rw [integral_const_mul,mass ht]
  field_simp

theorem inner_norm (ht : 0 < t) :
    (∫ x in Ioi (0:ℝ), ‖mix t x‖) = |diff t/t| := by
  have j (x : ℝ) : ‖mix t x‖ = |2*diff t/t^2| * test t 0 x := by
    rw [mix,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Continuum.AbsoluteCosine.nonneg t 0 x)]
  simp_rw [j]
  rw [integral_const_mul,mass ht,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos (sq_pos_of_pos ht),abs_div,abs_of_pos ht]
  field_simp

theorem integrable : Integrable (Function.uncurry mix)
    ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have m : Measurable (Function.uncurry mix) := by
    have u : Measurable (fun p : ℝ × ℝ => diff p.1) := EdgeWindow.measurable.comp measurable_fst
    unfold Function.uncurry mix test
    fun_prop
  rw [integrable_prod_iff m.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun t => (((Continuum.AbsoluteCosine.integrable t 0).const_mul (2*diff t/t^2)).integrableOn (s := Ioi 0)),
    EdgeWindow.integrable.abs.congr ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (inner_norm ht).symm

theorem swap :
    (∫ x in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), mix t x) = 1 := by
  rw [← integral_integral_swap integrable,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => inner ht)]
  exact EdgeWindow.integral

theorem symmetry (t x : ℝ) :
    mix t x = 2*(diff t*test x 0 t)/x^2 := by
  simp only [mix,test,zero_pow (by decide : 2 ≠ 0),zero_add,mul_comm x t]
  ring

theorem whole (x : ℝ) :
    (∫ t in Ioi (0:ℝ), mix t x) = (∫ t : ℝ, diff t*test x 0 t)/x^2 := by
  have e : ∀ t, diff (-t)*test x 0 (-t) = diff t*test x 0 t :=
    fun t => by rw [EdgeWindow.even,reflect]
  simp_rw [symmetry]
  rw [integral_div,integral_const_mul,double _ e]

#print axioms swap

end Lattice.EdgeExchange
