module

public import Dipolar.AxialSum

/-!
# Exact planar energy decomposition

Subtract the Néel correlation, then remove each axial contribution
relative to the alternating line. Every remaining term is a mixed
difference. Only the dipolar interaction contributes to this remainder.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter
open Dipolar.PlaneKernel Dipolar.SpectralGap Dipolar.SpectralDensity
open Dipolar.AxialSum Dipolar.Stationary Dipolar.Moments Dipolar.LineRigidity

namespace Dipolar.PlaneEnergy

def neel (a : Site) := sign a.1 * sign a.2
def bulk (C : Site → ℝ) (J : ℝ) :=
  (∑' a, interaction a * C a) / 2 - J * (C (1,0) + C (0,1))
def residual (C : Site → ℝ) := (∑' a, interaction a * excess C a) / 2

def energy (μ : Measure Config) (J B : ℝ) := bulk (pair μ) J - B * magnetization μ
def lineEnergy (μ : Measure Config) (J : ℝ) (v : Bool) :=
  LineOptimum.energy true J (shift (along v 1)) bit μ
def first (J : ℝ) := 2 * (J - D true 1)

theorem sign_add (i j : ℤ) : sign (i+j) = sign i * sign j := by
  simp only [sign,Periodization.mode,ite_true,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]

theorem sign_square (i : ℤ) : sign i * sign i = 1 := by
  simpa only [neg_add_cancel,sign_zero,sign_neg] using (sign_add (-i) i).symm

theorem alternating_energy (J : ℝ) : axial J sign = first J := by
  let p : 0 < (1:ℕ) := by decide
  let T := UniformRun.shift p
  let s := SpinEnergy.spin (Prod.snd : UniformRun.Phase 1 → Bool)
  have step (y : UniformRun.Phase 1) : s (T y) = -s y := by
    rcases y with ⟨i,b⟩
    cases b <;> norm_num [s,T,SpinEnergy.spin,UniformRun.shift,UniformRun.next]
  have e (n : ℕ) (y : UniformRun.Phase 1) : s y * s ((⇑T)^[n] y) = sign n := by
    induction n with
    | zero =>
      simp only [iterate_zero_apply,Nat.cast_zero,sign_zero]
      unfold s SpinEnergy.spin; split <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',step,mul_neg,ih,Nat.cast_succ,sign_add,sign_one,mul_neg_one]
  let _ := UniformRun.probability p
  have h (n : ℕ) : LineSeries.correlation T Prod.snd (UniformRun.law 1) n = sign n - 1 := by
    change (∫ y, s y * s ((⇑T)^[n] y) - 1 ∂UniformRun.law 1) = _
    simp [e]
  have r := UniformRun.energy_width p true J
  change LineOptimum.energy true J T Prod.snd _ = _ at r
  simpa only [axial,first,LineOptimum.energy,h,widthEnergy,Nat.cast_one,div_one] using r

theorem neel_sum : Summable (fun a => interaction a * neel a) := by
  apply abs_sum (M := 1)
  intro a
  rw [neel,norm_mul,sign_norm,sign_norm,mul_one]

theorem radial_identity {C : Site → ℝ} (c : Correlation C) :
    (∑' a, interaction a * C a) = (∑' a, interaction a * neel a) +
      (∑' a, displacement (axis false C) a) + (∑' a, displacement (axis true C) a) +
      ∑' a, interaction a * excess C a := by
  let g := displacement (axis true C)
  have h : Summable (fun a : Site => g a.swap) := (disp_sum (restriction c true)).prod_symm
  have e : (∑' a : Site, g a.swap) = ∑' a, displacement (axis true C) a :=
    (Equiv.prodComm ℤ ℤ).tsum_eq g
  have r := disp_sum (restriction c false)
  rw [← e,← neel_sum.tsum_add r,← (neel_sum.add r).tsum_add h,
    ← ((neel_sum.add r).add h).tsum_add (excess_sum c)]
  refine tsum_congr fun a => ?_
  rcases a with ⟨i,j⟩
  simp only [g,displacement,neel,excess,axis,along,ite_true,Bool.false_eq_true,ite_false,
    Prod.swap_prod_mk,swap j i]
  ring

theorem decomposition {C : Site → ℝ} (c : Correlation C) (J : ℝ) :
    bulk C J = bulk neel J + (axial J (axis false C) - first J) +
      (axial J (axis true C) - first J) + residual C := by
  rw [bulk,bulk,radial_identity c,← alternating_energy,← with_exchange (restriction c false),
    ← with_exchange (restriction c true),residual]
  have hx : axis false C 1 = C (1,0) := rfl
  have hy : axis true C 1 = C (0,1) := rfl
  rw [hx,hy,neel,neel]
  simp only [sign_zero,sign_one]
  ring

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem physical (inv : Invariant μ) (J B : ℝ) :
    energy μ J B = bulk neel J + (lineEnergy μ J false - first J) +
      (lineEnergy μ J true - first J) + residual (pair μ) - B * magnetization μ := by
  rw [energy,decomposition (correlation inv),line_eq,line_eq]
  rfl

theorem gap (inv : Invariant μ) :
    (25/512:ℝ) * cost (pair μ) ≤ residual (pair μ) := by
  unfold residual
  linarith only [correlation_gap (correlation inv)]

end Dipolar.PlaneEnergy
