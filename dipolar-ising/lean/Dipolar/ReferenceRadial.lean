module

public import Dipolar.ReferenceMoments

/-!
# Interchanging the moment sum and the frequency series
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Packed Dipolar.ReferenceCode Dipolar.ReferenceSeries
open Dipolar.OddMesh Dipolar.WindowProfile Dipolar.ReferenceMoments
open Dipolar.WideEnclosure (A)
open Dipolar.WideProfile (B)
open Dipolar.Frequency (z)

namespace Dipolar.ReferenceRadial

def jump (x s : ℝ) := A s*MixedTaylor.jump 34 x s + B s*MixedTaylor.jump 34 x (n s)
def diff (x y s : ℝ) := A s*MixedTaylor.radial x y s + B s*MixedTaylor.radial x y (n s)
def size := (unit:ℝ) * (common:ℝ)

variable {k m : ℕ} {u v x y D : ℝ} {d p q : Code}

theorem moment_sum (x : ℝ) :
    ∑ j ∈ range 34, (-1:ℝ)^j * (x^2)^(j+1) * average j = sample 96 (jump x) := by
  unfold average sample jump MixedTaylor.jump
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold MixedTaylor.row coeff ReferenceUnits.height
  ring

theorem axis (a : 0 ≤ u) (b : 0 ≤ v) (e : Gives k m u v d D)
    (f : Gives k m u v p (D*x^2)) :
    Gives k m u v (phase rcoef d p 34) (D^34 * size * sample 96 (jump x)) := by
  rw [← moment_sum,size]
  exact evaluate e f (fun _ j => evaluated a b j) (by decide)

theorem decomposition (x y : ℝ) : sample 96 (diff x y) =
    sample 96 (jump x) + sample 96 (jump y) - sample 96 (jump (z x y)) := by
  unfold sample
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold diff jump MixedTaylor.radial
  ring

theorem radial_sum (a : 0 ≤ u) (b : 0 ≤ v) (e : Gives k m u v d D)
    (f : Gives k m u v p (D*x^2)) (g : Gives k m u v q (D*y^2)) :
    Gives k m u v (radial d p q) (D^34 * size * sample 96 (diff x y)) := by
  have h : Gives k m u v (p+q) (D*(z x y)^2) := by
    rw [Frequency.radius,mul_add]
    exact f.add g
  rw [radial,decomposition,mul_sub,mul_add]
  exact ((axis a b e f).add (axis a b e g)).sub (axis a b e h)

end Dipolar.ReferenceRadial
