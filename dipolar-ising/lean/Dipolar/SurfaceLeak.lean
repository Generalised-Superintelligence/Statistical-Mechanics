module

public import Dipolar.EdgeBoundary

/-!
# Surface bounds from a half moment

Sum the strengths of couplings leaving a region separately at each
site. The squared norm of this field costs at most the perimeter
times the square of the half moment. Repeated displacements and
different types of coupling at one displacement are allowed.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.EdgeBoundary
namespace Dipolar.SurfaceLeak

variable {ι : Type*} {c : ι → ℝ} {d : ι → Site}

def moment (d : ι → Site) (c : ι → ℝ) := fun a => HalfMoment.weight (d a) * c a

def term (D : Finset Site) (d : ι → Site) (c : ι → ℝ) (i : Site) (a : ι) :=
  if i+d a ∉ D then c a else 0

def field (D : Finset Site) (d : ι → Site) (c : ι → ℝ) (i : Site) :=
  ∑' a, term D d c i a

variable (u : ∀ a, 0 ≤ c a) (v : Summable (moment d c))
include u v

theorem converges (D : Finset Site) (i : Site) : Summable (term D d c i) := by
  apply v.of_nonneg_of_le
  · intro a
    unfold term
    split <;> simp [u]
  · intro a
    have p : 1 ≤ HalfMoment.weight (d a) := by
      simpa only [HalfMoment.weight,Real.sqrt_one] using Real.sqrt_le_sqrt (one (d a))
    apply le_trans _ (le_mul_of_one_le_left (u a) p)
    unfold term
    split <;> simp [u]

theorem dual (D : Finset Site) (z : Site → ℝ) :
    ∑ i ∈ D, field D d c i * z i ≤
      (∑' a, moment d c a) * √(perimeter D) * √(∑ i ∈ D, (z i)^2) := by
  let g := fun i a => term D d c i a * z i
  have s (i) (_ : i ∈ D) : Summable (g i) := (converges u v D i).mul_right _
  have e : ∑ i ∈ D, field D d c i * z i = ∑' a, ∑ i ∈ D, g i a := by
    rw [Summable.tsum_finsetSum s]
    simp only [field,g,tsum_mul_right]
  rw [e,← tsum_mul_right,← tsum_mul_right]
  apply Summable.tsum_le_tsum _ (summable_sum s) ((v.mul_right _).mul_right _)
  intro a
  have eq : ∑ i ∈ D, g i a = c a * ∑ i ∈ exits D (d a), z i := by
    rw [exits,sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold g term
    split <;> simp
  rw [eq,moment]
  exact (mul_le_mul_of_nonneg_left (EdgeBoundary.dual D (d a) z) (u a)).trans
    (le_of_eq (by ring))

theorem square (D : Finset Site) :
    ∑ i ∈ D, (field D d c i)^2 ≤ (∑' a, moment d c a)^2 * perimeter D := by
  let x := ∑ i ∈ D, (field D d c i)^2
  let y := (∑' a, moment d c a) * √(perimeter D)
  have p : 0 ≤ x := sum_nonneg fun i _ => sq_nonneg _
  have q : x ≤ y * √x := by
    simpa only [x,y,pow_two] using dual u v D (field D d c)
  have r : x ≤ y^2 := by
    nlinarith only [q,sq_nonneg (y-√x),Real.sq_sqrt p]
  simpa only [y,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using r

end Dipolar.SurfaceLeak
