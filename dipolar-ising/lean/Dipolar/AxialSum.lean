module

public import Dipolar.Stationary

/-!
# Restriction to a coordinate line through the checkerboard corner

Summing the transverse sign first recovers the physical staggered
kernel. The exchange appears just once in each one-sided series.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter
open Dipolar.PlaneKernel Dipolar.SpectralGap Dipolar.SpectralDensity

namespace Dipolar.AxialSum

structure Sequence (Q : ℤ → ℝ) : Prop where
  zero : Q 0 = 1
  even : ∀ i, Q (-i) = Q i
  bound : ∀ i, ‖Q i‖ ≤ 1

theorem alternating : Sequence sign := ⟨sign_zero,sign_neg,fun i => (sign_norm i).le⟩

def along (v : Bool) (i : ℤ) : Site := if v then (0,i) else (i,0)
def axis (v : Bool) (C : Site → ℝ) (i : ℤ) := C (along v i)

theorem along_neg (v : Bool) (i : ℤ) : along v (-i) = -along v i := by
  cases v <;> simp [along]

theorem along_nat (v : Bool) (n : ℕ) : along v (n:ℤ) = n • along v 1 := by
  cases v <;> ext <;> simp [along,Prod.smul_mk]

theorem restriction {C : Site → ℝ} (c : Correlation C) (v : Bool) : Sequence (axis v C) := by
  refine ⟨?_,fun i => ?_,fun i => bound_one c _⟩
  · cases v <;> exact c.zero
  · rw [axis,along_neg,c.even]; rfl

def axial (J : ℝ) (Q : ℤ → ℝ) :=
  ∑' n : ℕ, LineOptimum.interaction true J n * (Q (↑(n+1:ℕ)) - 1)
def displacement (Q : ℤ → ℝ) (a : Site) :=
  interaction a * (sign a.2 * (Q a.1 - sign a.1))
def half (Q : ℤ → ℝ) (n : ℕ) :=
  Periodization.kernel true (n+1) * (Q (↑(n+1:ℕ)) - sign (↑(n+1:ℕ)))

variable {Q : ℤ → ℝ}

theorem disp_sum (q : Sequence Q) : Summable (displacement Q) := by
  apply abs_sum (M := 2)
  intro a
  rw [norm_mul,sign_norm,one_mul]
  exact (norm_sub_le _ _).trans (by linarith [q.bound a.1,sign_norm a.1])

theorem radial (q : Sequence Q) :
    ∑' a, displacement Q a = 2 * ∑' n, half Q n := by
  let f := fun i : ℤ => ∑' j, displacement Q (i,j)
  have e (i : ℤ) : f (-i) = f i := by simp [f,displacement,q.even,sign_neg,even_left]
  have z : f 0 = 0 := by simp [f,displacement,q.zero,sign_zero]
  have s : Summable f := (disp_sum q).prod
  have u : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have v : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have r := Summable.tsum_of_nat_of_neg (f := f) u v
  have h (n : ℕ) : f (↑(n+1:ℕ)) = half Q n := by
    unfold f half Periodization.kernel
    rw [← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [displacement,sign,interaction,radiusSq,Nat.cast_add,Nat.cast_one,
      Wave.coefficient,Int.cast_add,Int.cast_one,Int.cast_natCast]
    ring
  rw [(disp_sum q).tsum_prod]
  change ∑' i, f i = _
  simp_rw [e,u.tsum_eq_zero_add,Int.natCast_zero,z,h] at r
  rw [r]; ring

theorem half_sum (q : Sequence Q) : Summable (half Q) := by
  apply ((KernelBounds.kernel_sum true).norm.mul_right 2).of_norm_bounded
  intro n
  rw [half,norm_mul]
  have h := q.bound (↑(n+1:ℕ))
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  linarith only [h,sign_norm (↑(n+1:ℕ))]

theorem axial_sum (q : Sequence Q) (J : ℝ) :
    Summable (fun n : ℕ => LineOptimum.interaction true J n * (Q (↑(n+1:ℕ)) - 1)) := by
  apply ((LineOptimum.interaction_sum true J).norm.mul_right 2).of_norm_bounded
  intro n
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_one]
  linarith only [q.bound (↑(n+1:ℕ))]

theorem with_exchange (q : Sequence Q) (J : ℝ) :
    (∑' a, displacement Q a) / 2 - J * (Q 1 + 1) = axial J Q - axial J sign := by
  rw [radial q,axial,axial,← (axial_sum q J).tsum_sub (axial_sum alternating J)]
  rw [(half_sum q).tsum_eq_zero_add,
    ((axial_sum q J).sub (axial_sum alternating J)).tsum_eq_zero_add]
  have e (n : ℕ) : half Q (n+1) =
      LineOptimum.interaction true J (n+1) * (Q (↑(n+1+1:ℕ)) - 1) -
      LineOptimum.interaction true J (n+1) * (sign (↑(n+1+1:ℕ)) - 1) := by
    simp only [half,LineOptimum.interaction,Nat.succ_ne_zero,ite_false,sub_zero]
    ring
  simp_rw [← e]
  simp only [half,LineOptimum.interaction,ite_true,Nat.zero_add,Nat.cast_one,sign_one]
  ring

theorem line_eq (μ : Measure Stationary.Config) [IsProbabilityMeasure μ] (v : Bool) (J : ℝ) :
    axial J (axis v (Stationary.pair μ)) =
      LineOptimum.energy true J (Stationary.shift (along v 1)) Stationary.bit μ := by
  unfold axial LineOptimum.energy
  refine tsum_congr fun n => ?_
  rw [Stationary.line,axis,along_nat]

end Dipolar.AxialSum
