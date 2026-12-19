module

public import Lattice.WarmCosineSeries
public import Continuum.Renyi
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth local Chebyshev expansions for scalar entropy

A compactly supported cutoff preserves the scalar test on the interior
spectral interval. The smooth cosine expansion then gives coefficients
with a summable quadratic weight.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical ENat
namespace Lattice.WarmCosine

def cutoff (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) : ContDiffBump (0:ℝ) :=
  ⟨(ρ+1)/2, ((ρ+1)/2+1)/2, by linarith, by linarith⟩

def extension (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (f : ℝ → ℝ) (x : ℝ) :=
  cutoff ρ hρ hρ' x * f x

theorem extension_agrees (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (f : ℝ → ℝ)
    {x : ℝ} (hx : |x| ≤ ρ) : extension ρ hρ hρ' f x = f x := by
  unfold extension
  rw [(cutoff ρ hρ hρ').one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    change |x| ≤ (ρ+1)/2
    linarith),one_mul]

theorem extension_smooth (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, |x| < 1 → ContDiffAt ℝ smoothOrder f x) :
    ContDiff ℝ smoothOrder (extension ρ hρ hρ' f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < 1
  · exact ((cutoff ρ hρ hρ').contDiff.contDiffAt).mul (hf x hx)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have h : ((ρ+1)/2+1)/2 < |x| := by linarith [le_of_not_gt hx]
    have ev : ∀ᶠ t in 𝓝 x, ((ρ+1)/2+1)/2 < |t| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds h
    refine ev.mono fun t ht => ?_
    rw [extension,(cutoff ρ hρ hρ').zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]
      exact ht.le),zero_mul]

/-- A scalar test smooth on the open unit interval admits a weighted
Chebyshev expansion on each compact subinterval centered at zero. -/
theorem local_expansion (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, |x| < 1 → ContDiffAt ℝ smoothOrder f x)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ c : ℕ → ℝ, Summable (fun n => |c n| * ((n:ℝ)+1)^2) ∧
      ∀ x : ℝ, |x| ≤ ρ → HasSum
        (fun n => c n * (Polynomial.Chebyshev.T ℝ (n:ℤ)).eval x) (f x) := by
  obtain ⟨c,hc,hs⟩ := smooth_expansion (extension ρ hρ hρ' f) (extension_smooth ρ hρ hρ' hf)
  refine ⟨c,hc,fun x hx => ?_⟩
  have e := hs x (hx.trans hρ'.le)
  rwa [extension_agrees ρ hρ hρ' f hx] at e

theorem entropy_smooth (α : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ smoothOrder (Continuum.Renyi.entropy α) x := by
  have h₁ : ContDiffAt ℝ smoothOrder (fun t : ℝ => t) x := contDiffAt_id
  have h₂ : ContDiffAt ℝ smoothOrder (fun t : ℝ => 1-t) x := contDiffAt_const.sub h₁
  have q : 0 < 1-x := sub_pos.mpr hx.2
  unfold Continuum.Renyi.entropy
  by_cases he : α = 1
  · simp only [ite_eq_left he]
    exact (h₁.mul (h₁.log hx.1.ne')).neg.sub (h₂.mul (h₂.log q.ne'))
  · simp only [ite_eq_right he]
    have a : ContDiffAt ℝ smoothOrder (fun t : ℝ => t^α) x :=
      h₁.rpow_const_of_ne hx.1.ne'
    have b : ContDiffAt ℝ smoothOrder (fun t : ℝ => (1-t)^α) x :=
      h₂.rpow_const_of_ne q.ne'
    have p : 0 < x^α+(1-x)^α :=
      add_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos q _)
    exact ((a.add b).log p.ne').div_const (1-α)

theorem shifted_entropy_smooth (α : ℝ) (x : ℝ) (hx : |x| < 1) :
    ContDiffAt ℝ smoothOrder (fun t => Continuum.Renyi.entropy α ((1+t)/2)) x := by
  have p : (1+x)/2 ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩
  have a : ContDiffAt ℝ smoothOrder (fun t : ℝ => (1+t)/2) x := by fun_prop
  exact (entropy_smooth α p).comp x a

theorem entropy_expansion (α : ℝ) (_hα : 0 < α) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ c : ℕ → ℝ, Summable (fun n => |c n| * ((n:ℝ)+1)^2) ∧
      ∀ x : ℝ, |x| ≤ ρ → HasSum
        (fun n => c n * (Polynomial.Chebyshev.T ℝ (n:ℤ)).eval x)
        (Continuum.Renyi.entropy α ((1+x)/2)) :=
  local_expansion _ (shifted_entropy_smooth α) ρ hρ hρ'

end Lattice.WarmCosine
#print axioms Lattice.WarmCosine.local_expansion
#print axioms Lattice.WarmCosine.entropy_expansion
