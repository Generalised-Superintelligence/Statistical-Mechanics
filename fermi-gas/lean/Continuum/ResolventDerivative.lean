module

public import Continuum.ResolventWeight
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation in the spectral parameter for a finite weighted shift
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole (line re im)
open Continuum.LogisticResolvent (den R scale slope)
open Continuum.LogisticTransform (ray path)
open Continuum.ResolventWeight (weight loss)
namespace Continuum.ResolventDerivative

def D (z : ℂ) (t : ℝ) :=
  (Complex.exp z * den z t ^ 2 - Complex.exp z *
   (2 * den z t * ((1-t) * Complex.exp z))) / (den z t ^ 2)^2

theorem derivative {z : ℂ} {t : ℝ} (p : |z.im| < Real.pi) (k : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => LogisticResolvent.slope s t) (D z t) z := by
  have h : HasDerivAt (fun s => den s t) ((1-t)*Complex.exp z) z :=
    ((Complex.hasDerivAt_exp z).const_mul (1-(t:ℂ))).const_add (t:ℂ)
  have g := (Complex.hasDerivAt_exp z).div (h.pow 2)
    (pow_ne_zero 2 (LogisticResolvent.nonzero p k))
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at g
  exact g

theorem local_bound {z : ℂ} (p : |z.im| < Real.pi) :
    ∃ U ∈ 𝓝 z, ∃ C : ℝ, ∀ s ∈ U, |s.im| < Real.pi ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖D s t‖ ≤ C := by
  have g : {s : ℂ | |s.im| < Real.pi} ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds p
  obtain ⟨r,a,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp g
  let V := Metric.closedBall z r ×ˢ Icc (0:ℝ) 1
  have h : ContinuousOn (fun x : ℂ × ℝ => D x.1 x.2) V := by
    unfold D
    refine ContinuousOn.div₀ ?_ ?_ ?_
    · unfold den; fun_prop
    · unfold den; fun_prop
    intro x hx
    exact pow_ne_zero 2 (pow_ne_zero 2 (LogisticResolvent.nonzero (v hx.1) hx.2))
  obtain ⟨C,c⟩ := ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn h
  exact ⟨Metric.closedBall z r,Metric.closedBall_mem_nhds _ a,C,fun s l =>
    ⟨v l,fun t k => c (s,t) ⟨l,k⟩⟩⟩

theorem measurable (z : ℂ) : Measurable (LogisticResolvent.slope z) := by
  unfold LogisticResolvent.slope den
  fun_prop

theorem measurable_D (z : ℂ) : Measurable (D z) := by
  unfold D den
  fun_prop

end Continuum.ResolventDerivative
