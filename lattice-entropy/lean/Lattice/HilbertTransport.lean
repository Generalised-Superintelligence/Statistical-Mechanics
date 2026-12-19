module

public import Lattice.HilbertFlow

/-!
# Approximate conjugation with a noncommuting generator
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace
open NormedSpace (exp)
open Lattice.HilbertToll (batch Batch Bound)
open Lattice.FlowConjugate
open Lattice.HilbertToll (left right add sub scale mono)
open Lattice.HilbertFlow (transport_bound displacement)
namespace Lattice.HilbertTransport

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f X P : H →L[ℂ] H} {a b c F : ℝ}

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

def forcing (f X P : R) (t : ℝ) :=
  transport X t (defect f X P) + riccati (transport X t f-f) (transport X t P)

omit [CompleteSpace R] in
theorem riccati_sub (g f P : R) :
    riccati (g-f) P = riccati g P-riccati f P := by
  unfold riccati
  simp only [mul_sub,sub_mul,smul_add,smul_sub]
  abel

theorem transformed (f X P : R) (t : ℝ) :
    transport X t (riccati f P) = riccati (transport X t f) (transport X t P) := by
  rw [riccati,transport_sub,transport_smul,transport_add,transport_mul,transport_mul,
    transport_mul,transport_mul,riccati]

theorem evolution (f X P : R) (t : ℝ) :
    HasDerivAt (fun s => transport X s P)
      (riccati f (transport X t P)+forcing f X P t) t := by
  rw [forcing,defect,transport_sub,transformed,riccati_sub,transport_sub,
    transport_mul,transport_mul,transport_fixed (Commute.refl X)]
  convert transport_hasDerivAt X P t using 1
  abel

theorem perturbed (f X P : R) (t : ℝ) :
    HasDerivAt (residual f X P)
      (((1/2:ℝ) • f-transport X t P*f)*residual f X P t+
        forcing f X P t*factor f P t) t := by
  have hR := ((evolution f X P t).mul (factor_hasDerivAt f P t)).sub (source_hasDerivAt f P t)
  change HasDerivAt (residual f X P) _ t at hR
  convert hR using 1
  unfold FlowConjugate.residual riccati
  simp only [sub_mul,mul_sub,mul_add,add_mul,smul_add,smul_mul_assoc,neg_smul,mul_assoc,mul_neg]
  rw [mul_smul_comm]
  abel

end

theorem lipschitz (h : Bound f b) (p : ‖P‖ ≤ 1) : Bound (riccati f P) (2*b) := by
  unfold riccati
  have g := HilbertToll.sub (scale (add (right h p) (left h p)) (1/2)) (right (left h p) p)
  exact mono g (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)];linarith)

theorem forcing_bound (h : Bound (defect f X P) a) (u : Bound (X*f-f*X) b)
    (p : ‖P‖ ≤ 1) (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1) {s : ℝ} (hs : |s| ≤ 1) :
    Bound (forcing f X P s) (a+2*b) := by
  have z := mono (displacement X f hx u s) (mul_le_of_le_one_left u.1 hs)
  exact add (transport_bound X hx h s) (lipschitz z ((FlowEstimate.transport_bound X P hx s).trans p))

/-- The stability factor depends on the tilt and is independent of the
operator norm of the skew generator. -/
theorem estimate (hf : ‖f‖ ≤ F) (hp : ‖P‖ ≤ 1) (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1)
    (h : Bound (defect f X P) a) (u : Bound (X*f-f*X) b) :
    Bound (residual f X P 1) (3*Real.exp (3*F)*(a+2*b)) := by
  have v : 0 ≤ F := (norm_nonneg _).trans hf
  have w := h.1
  have y := u.1
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by simpa using hx 0
  let d := 3*Real.exp (3/2*F)*(a+2*b)
  have z (s : ℝ) (hs : |s| ≤ |(1:ℝ)|) : Bound (forcing f X P s*factor f P s) d := by
    rw [abs_one] at hs
    apply right (forcing_bound h u hp hx hs)
    refine (FlowEstimate.factor_bound f P F hf hp h1 s).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (by positivity) hs)) (by norm_num)
  have g := HilbertFlow.gronwall (t:=1) (E:=fun s => forcing f X P s*factor f P s)
    (L:=fun s => (1/2:ℝ) • f-transport X s P*f)
    (by positivity : 0 ≤ 3/2*F) (by unfold d; positivity : 0 ≤ d)
    (residual_zero f X P) (perturbed f X P)
    (fun s _ => FlowEstimate.coefficient_bound f X P F hf hp hx s) z
  refine mono g (le_of_eq ?_)
  unfold d
  rw [abs_one,mul_one,one_mul,show 3*F=3/2*F+3/2*F by ring,Real.exp_add]
  ring

#print axioms estimate

end Lattice.HilbertTransport
