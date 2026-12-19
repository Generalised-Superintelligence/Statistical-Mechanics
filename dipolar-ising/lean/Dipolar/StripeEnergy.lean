module

public import Dipolar.StripeLaw

/-!
# Ordinary axial decomposition of the planar Hamiltonian

Relative to the constant state there are two ordinary line energies
and an absolutely convergent mixed remainder. The remainder vanishes
on any stationary mixture of axial configurations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.SpectralDensity
open Dipolar.AxialSum (along axis Sequence restriction along_nat)
open Dipolar.SpectralGap (abs_sum bound_one)
open Dipolar.StripeGeometry Dipolar.StripeLaw
open Dipolar.PlaneEnergy (energy bulk)

namespace Dipolar.StripeEnergy

def constant (J : ℝ) := (∑' a, interaction a) / 2 - 2*J
def reference (J : ℝ) (h : ℕ) := constant J + value J h
def displacement (Q : ℤ → ℝ) (a : Site) := interaction a * (Q a.1 - 1)
def excess (C : Site → ℝ) (a : Site) := C a - C (a.1,0) - C (0,a.2) + 1
def residual (C : Site → ℝ) := (∑' a, interaction a * excess C a)/2

def lineEnergy (μ : Measure Config) (J : ℝ) (v : Bool) :=
  LineOptimum.energy false J (shift (along v 1)) bit μ

variable {Q : ℤ → ℝ} {C : Site → ℝ}

theorem disp_sum (q : Sequence Q) : Summable (displacement Q) := by
  apply abs_sum (M := 2)
  intro a
  exact (norm_sub_le _ _).trans (by rw [norm_one];linarith only [q.bound a.1])

theorem radial (q : Sequence Q) : (∑' a, displacement Q a) =
    2 * ∑' n : ℕ, Periodization.kernel false (n+1) * (Q (↑(n+1:ℕ)) - 1) := by
  let f := fun i : ℤ => ∑' j, displacement Q (i,j)
  have e (i : ℤ) : f (-i) = f i := by simp [f,displacement,q.even,even_left]
  have z : f 0 = 0 := by simp [f,displacement,q.zero]
  have s : Summable f := (disp_sum q).prod
  have u : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have v : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have r := Summable.tsum_of_nat_of_neg (f := f) u v
  have h (n : ℕ) : f (↑(n+1:ℕ)) = Periodization.kernel false (n+1) *
      (Q (↑(n+1:ℕ)) - 1) := by
    unfold f Periodization.kernel
    rw [← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp [displacement,interaction,radiusSq,Periodization.mode,Wave.coefficient]
  rw [(disp_sum q).tsum_prod]
  change ∑' i, f i = _
  simp_rw [e,u.tsum_eq_zero_add,Int.natCast_zero,z,h] at r
  rw [r]; ring

theorem excess_sum (c : Correlation C) : Summable (fun a => interaction a * excess C a) := by
  apply abs_sum (M := 4)
  intro a
  rw [excess]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  linarith only [norm_sub_le (C a) (C (a.1,0)),norm_sub_le (C a-C (a.1,0)) (C (0,a.2)),
    bound_one c a,bound_one c (a.1,0),bound_one c (0,a.2)]

theorem radial_identity (c : Correlation C) :
    (∑' a, interaction a * C a) = (∑' a, interaction a) +
      (∑' a, displacement (axis false C) a) + (∑' a, displacement (axis true C) a) +
      ∑' a, interaction a * excess C a := by
  let g := displacement (axis true C)
  have h : Summable (fun a : Site => g a.swap) := (disp_sum (restriction c true)).prod_symm
  have e : (∑' a : Site, g a.swap) = ∑' a, displacement (axis true C) a :=
    (Equiv.prodComm ℤ ℤ).tsum_eq g
  have r := disp_sum (restriction c false)
  rw [← e,← PlaneKernel.summable.tsum_add r,← (PlaneKernel.summable.add r).tsum_add h,
    ← ((PlaneKernel.summable.add r).add h).tsum_add (excess_sum c)]
  refine tsum_congr fun a => ?_
  rcases a with ⟨i,j⟩
  simp only [g,displacement,excess,axis,along,ite_true,Bool.false_eq_true,ite_false,
    Prod.swap_prod_mk,swap j i]
  ring

theorem line (q : Sequence Q) (J : ℝ) :
    (∑' a, displacement Q a)/2 - J*(Q 1-1) =
      ∑' n : ℕ, LineOptimum.interaction false J n * (Q (↑(n+1:ℕ)) - 1) := by
  have s (A : ℕ → ℝ) (h : Summable A) : Summable (fun n => A n * (Q (↑(n+1:ℕ))-1)) := by
    refine (h.norm.mul_right 2).of_norm_bounded fun n => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith only [q.bound (↑(n+1:ℕ))])
  rw [radial q,(s _ (KernelBounds.kernel_sum false)).tsum_eq_zero_add,
    (s _ (LineOptimum.interaction_sum false J)).tsum_eq_zero_add]
  simp only [LineOptimum.interaction,ite_true,Nat.succ_ne_zero,ite_false,
    sub_zero,Nat.zero_add,Nat.cast_one]
  ring

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem line_eq (inv : Invariant μ) (J : ℝ) (v : Bool) :
    (∑' a, displacement (axis v (pair μ)) a)/2 - J*(pair μ (along v 1)-1) =
      lineEnergy μ J v := by
  rw [show pair μ (along v 1) = axis v (pair μ) 1 from rfl,line (restriction (correlation inv) v),lineEnergy,LineOptimum.energy]
  refine tsum_congr fun n => ?_
  rw [Stationary.line,axis,along_nat]

theorem physical (inv : Invariant μ) (J B : ℝ) :
    energy μ J B = constant J + lineEnergy μ J false + lineEnergy μ J true +
      residual (pair μ) - B * magnetization μ := by
  rw [energy,bulk,radial_identity (correlation inv),← line_eq inv,← line_eq inv,constant,residual]
  have e : along false 1 = (1,0) := rfl
  have a : along true 1 = (0,1) := rfl
  rw [e,a]
  ring

theorem no_residual (z : ∀ᵐ x ∂μ, flat x) : residual (pair μ) = 0 := by
  have e (a : Site) : excess (pair μ) a = 0 := by
    have f : (∫ x, spin 0 x * spin (a.1,a.2) x ∂μ) =
        ∫ x, spin 0 x * spin (a.1,0) x + spin 0 x * spin (0,a.2) x - 1 ∂μ := by
      apply integral_congr_ae
      filter_upwards [z] with x h
      have u : spin (a.1,a.2) x = spin (a.1,0) x + spin (0,a.2) x - spin 0 x := by
        rcases StripeGeometry.split h with b|b <;> exact cancellation b _ _
      rw [u,mul_sub,mul_add,spin_sq]
    have i : Integrable (fun x => spin 0 x * spin (a.1,0) x + spin 0 x * spin (0,a.2) x) μ :=
      (pair_int _ _).add (pair_int _ _)
    rw [integral_sub i (integrable_const _),
      integral_add (pair_int _ _) (pair_int _ _),integral_const,probReal_univ,one_smul] at f
    unfold excess pair
    rw [show (a.1,a.2) = a from rfl] at f
    linarith only [f]
  simp [residual,e]

end Dipolar.StripeEnergy
