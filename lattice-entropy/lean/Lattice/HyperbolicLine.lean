module

public import Lattice.Progression

/-!
# The hyperbolic sine and its zero-scale limit

Every positive solution agrees with a hyperbolic sine, up to a
constant, along the multiples of each positive spacing. The value of
the ratio at any one multiple fixes the scale.
-/

@[expose] public section
noncomputable section
open Real Filter Set Topology
open Lattice.FourPoint Lattice.Progression
namespace Lattice.HyperbolicLine

def model (k x : ℝ) := if k = 0 then x else sinh (k*x)/k

theorem addition (k : ℝ) : Addition (model k) := by
  intro a b c _ _ _
  by_cases q : k = 0
  · simp only [model,q,ite_true]
    ring
  simp only [model,q,ite_false]
  simp only [mul_add,sinh_add,cosh_add]
  field_simp
  linear_combination sinh (k*a)*sinh (k*c) * (cosh_sq_sub_sinh_sq (k*b))

theorem solution {k : ℝ} (p : 0 ≤ k) : Solution (model k) where
  zero := by simp [model]
  pos x h := by
    rcases p.eq_or_lt with l|l
    · simpa [model,← l]
    simp only [model,l.ne',ite_false]
    exact div_pos (sinh_pos_iff.mpr (mul_pos l h)) l
  add := addition k

theorem ratio_eq {k x : ℝ} (p : 0 ≤ k) (h : 0 < x) :
    ratio (model k) x = cosh (k*x) := by
  rcases p.eq_or_lt with l|l
  · simp [ratio,model,← l,h.ne']
  have w := (sinh_pos_iff.mpr (mul_pos l h)).ne'
  simp only [ratio,model,l.ne',ite_false,show k*(2*x) = 2*(k*x) by ring,sinh_two_mul]
  field_simp

theorem derivative (k : ℝ) : HasDerivAt (model k) 1 0 := by
  unfold model
  by_cases q : k = 0
  · simpa [q] using (hasDerivAt_id' (0:ℝ))
  have v := (((hasDerivAt_id' (0:ℝ)).const_mul k).sinh).div_const k
  simpa [q] using v

variable {s : ℝ → ℝ} (u : Solution s) {x : ℝ}
include u

theorem choose (p : 0 < x) : ∃ k : ℝ, 0 ≤ k ∧ ratio s x = cosh (k*x) := by
  have h := lower u p
  exact ⟨arcosh (ratio s x)/x,div_nonneg (arcosh_nonneg h) p.le,
    by rw [div_mul_cancel₀ _ p.ne',cosh_arcosh h]⟩

theorem common {k : ℝ} (a : 0 ≤ k) (h : ratio s 1 = cosh k)
    (n : ℕ) (p : 0 < n) : ratio s (n:ℝ)⁻¹ = ratio (model k) (n:ℝ)⁻¹ := by
  have q : 0 < (n:ℝ)⁻¹ := by positivity
  obtain ⟨v,l,e⟩ := choose u q
  have w := multiples u (solution l) q (e.trans (ratio_eq l q).symm) n p
  rw [mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),h,ratio_eq l zero_lt_one,mul_one] at w
  have g : k = v := cosh_injOn a l w
  rwa [g,ratio_eq l q]

theorem fraction {k : ℝ} (a : 0 ≤ k) (h : ratio s 1 = cosh k)
    (m n : ℕ) (p : 0 < n) : s (m/n)*model k 1 = model k (m/n)*s 1 := by
  have q : 0 < (n:ℝ)⁻¹ := by positivity
  have e := same u (solution a) q (common u a h n p)
  have j := e n
  rw [mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)] at j
  rw [div_eq_mul_inv]
  apply mul_right_cancel₀ (u.pos _ q).ne'
  linear_combination s 1 * (e m) + s (m*(n:ℝ)⁻¹) * j.symm

end Lattice.HyperbolicLine
