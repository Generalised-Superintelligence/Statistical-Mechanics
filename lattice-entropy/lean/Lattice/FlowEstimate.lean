module
public import Lattice.FlowEstimateExp
@[expose] public section
noncomputable section
open NormedSpace
open Lattice.FlowConjugate
namespace Lattice.FlowEstimate

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem transport_bound (X P : A) (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1) (t : ℝ) :
    ‖transport X t P‖ ≤ ‖P‖ := by
  unfold transport
  calc
    ‖exp (t • X) * P * exp ((-t) • X)‖ ≤
        (‖exp (t • X)‖ * ‖P‖) * ‖exp ((-t) • X)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖P‖) * 1 := by gcongr; exact hx t; exact hx (-t)
    _ = ‖P‖ := by simp

omit [CompleteSpace A] in
theorem coefficient_bound (f X P : A) (F : ℝ) (hf : ‖f‖ ≤ F)
    (hp : ‖P‖ ≤ 1) (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1) (t : ℝ) :
    ‖(1/2:ℝ) • f - transport X t P * f‖ ≤ 3/2 * F := by
  calc
    _ ≤ ‖(1/2:ℝ) • f‖ + ‖transport X t P * f‖ := norm_sub_le _ _
    _ ≤ (1/2:ℝ)*‖f‖ + ‖transport X t P‖*‖f‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2)]
      exact add_le_add le_rfl (norm_mul_le (transport X t P) f)
    _ ≤ (1/2:ℝ)*F + 1*F := by
      gcongr
      exact (transport_bound X P hx t).trans hp
    _ = 3/2 * F := by ring

theorem factor_bound (f P : A) (F : ℝ) (hf : ‖f‖ ≤ F)
    (hp : ‖P‖ ≤ 1) (h1 : ‖(1 : A)‖ ≤ 1) (t : ℝ) :
    ‖factor f P t‖ ≤ 3 * Real.exp (3/2*F*|t|) := by
  have hF : 0 ≤ F := (norm_nonneg f).trans hf
  have hE (u : ℝ) : ‖exp (u • f)‖ ≤ Real.exp (F * |u|) := by
    refine (exp_norm_bound h1 _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm F]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
  have hhalf : ‖exp ((-t/2) • f)‖ ≤ Real.exp (F*|t|/2) := by
    refine (hE (-t/2)).trans (le_of_eq ?_)
    congr 1
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2)]
    ring
  have hsum : ‖1+(exp (t • f)-1)*P‖ ≤ 3*Real.exp (F*|t|) := by
    calc
      _ ≤ ‖(1 : A)‖ + ‖(exp (t • f)-1)*P‖ := norm_add_le _ _
      _ ≤ ‖(1 : A)‖ + ‖exp (t • f)-1‖ * ‖P‖ :=
        add_le_add le_rfl (norm_mul_le (exp (t • f)-1) P)
      _ ≤ 1 + (‖exp (t • f)‖ + ‖(1 : A)‖) * ‖P‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ 1 + (Real.exp (F*|t|) + 1)*1 := by gcongr; exact hE t
      _ ≤ 3 * Real.exp (F*|t|) := by
        linarith [Real.one_le_exp (mul_nonneg hF (abs_nonneg t))]
  unfold factor
  calc
    _ ≤ ‖exp ((-t/2) • f)‖ * ‖1+(exp (t • f)-1)*P‖ := norm_mul_le _ _
    _ ≤ Real.exp (F*|t|/2) * (3 * Real.exp (F*|t|)) := by gcongr
    _ = 3* Real.exp (3/2*F*|t|) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

theorem residual_bound (f X P : A) (F : ℝ) (hf : ‖f‖ ≤ F)
    (hp : ‖P‖ ≤ 1) (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1)
    (comm : Commute f X) (t : ℝ) :
    ‖residual f X P t‖ ≤ 3 * |t| * Real.exp (3*F*|t|) * ‖defect f X P‖ := by
  have hF : 0 ≤ F := (norm_nonneg f).trans hf
  have h1 : ‖(1 : A)‖ ≤ 1 := by simpa using hx 0
  let δ := 3 * Real.exp (3/2*F*|t|) * ‖defect f X P‖
  have hd : ∀ u : ℝ, HasDerivAt (residual f X P)
      (((1/2:ℝ)•f-transport X u P*f)*residual f X P u +
        transport X u (defect f X P)*factor f P u) u :=
    residual_hasDerivAt comm P
  have hb : ∀ u : ℝ, |u| ≤ |t| →
      ‖((1/2:ℝ)•f-transport X u P*f)*residual f X P u +
        transport X u (defect f X P)*factor f P u‖ ≤
      (3/2*F)*‖residual f X P u‖ + δ := by
    intro u hu
    calc
      _ ≤ ‖((1/2:ℝ)•f-transport X u P*f)*residual f X P u‖ +
          ‖transport X u (defect f X P)*factor f P u‖ := norm_add_le _ _
      _ ≤ ‖(1/2:ℝ)•f-transport X u P*f‖ * ‖residual f X P u‖ +
          ‖transport X u (defect f X P)‖ * ‖factor f P u‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (3/2*F)*‖residual f X P u‖ +
          ‖defect f X P‖*(3*Real.exp (3/2*F*|u|)) := by
        gcongr
        · exact coefficient_bound f X P F hf hp hx u
        · exact transport_bound X _ hx u
        · exact factor_bound f P F hf hp h1 u
      _ ≤ (3/2*F)*‖residual f X P u‖ + δ := by
        dsimp only [δ]
        rw [mul_comm ‖defect f X P‖]
        gcongr
  have q := norm_bound (show 0 ≤ 3/2*F by positivity) (show 0 ≤ δ by positivity)
      (residual_zero f X P) hd hb
  calc
    _ ≤ |t| * Real.exp (3/2*F*|t|) * δ := q
    _ = 3 * |t| * Real.exp (3*F*|t|) * ‖defect f X P‖ := by
      dsimp [δ]
      rw [show 3*F*|t| = (3/2*F*|t|)+(3/2*F*|t|) by ring, Real.exp_add]
      ring

theorem residual_eq_zero (f X P : A) (hp : ‖P‖ ≤ 1)
    (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1) (comm : Commute f X)
    (hdef : defect f X P = 0) (t : ℝ) : residual f X P t = 0 := by
  have h := residual_bound f X P ‖f‖ le_rfl hp hx comm t
  rw [hdef, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

end Lattice.FlowEstimate
