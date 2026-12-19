module

public import Continuum.BlurError

/-!
# A power estimate for a mixed spectral difference

The first cancellation controls replacing one spectrum by a Gaussian
damping. Fubini moves the damped integral to the opposite spectrum,
where the second cancellation controls what remains.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.HeatTransfer Continuum.BlurError
namespace Continuum.DampedPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ σ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {C K t : ℝ}

def matchesAt (ν σ : Measure E) (C : ℝ) :=
  Regular (fun y => deficit ν y - deficit σ y) C

def controlled (μ : Measure E) (K : ℝ) := ∀ δ, 0 ≤ δ → tail μ δ ≤ K*δ

def pair (μ ν : Measure E) (u : ℝ) :=
  ∫ x, deficit ν (u • x) ∂μ

def smooth (μ ν : Measure E) (δ u : ℝ) :=
  ∫ x, damped ν δ (u • x) ∂μ

def costA (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C : ℝ) :=
  6*C + 2*C*(∫ z, ‖z‖ ∂stdGaussian E)

def costB (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C : ℝ) :=
  3*C*(∫ z, ‖z‖^2 ∂stdGaussian E)

def budget (μ : Measure E) (C K : ℝ) := costA E C * K + costB E C * μ.real Set.univ

theorem error_integral (ν σ : Measure E) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (y : E) (δ : ℝ) :
    let F := fun z => deficit ν z - deficit σ z
    F y - (damped ν δ y - damped σ δ y) =
      ∫ z, error F y (δ • z) ∂stdGaussian E := by
  have u (ρ : Measure E) [IsFiniteMeasure ρ] :
      Integrable (fun z => deficit ρ (δ • z)) (stdGaussian E) := by
    simpa only [zero_add] using finite_blur ρ δ 0
  dsimp only [error]
  erw [transfer,transfer,integral_sub (integrable_const _)
    (((finite_blur ν δ y).sub (finite_blur σ δ y)).sub ((u ν).sub (u σ))),
    integral_sub ((finite_blur ν δ y).sub (finite_blur σ δ y)) ((u ν).sub (u σ)),
    integral_sub (finite_blur ν δ y) (finite_blur σ δ y),integral_sub (u ν) (u σ)]
  simp only [blur,zero_add,integral_const,probReal_univ,one_smul]
  ring

theorem pointwise (h : matchesAt ν σ C) (d : 0 ≤ t) (x : E) :
    |(deficit ν (t^3 • x)-deficit σ (t^3 • x)) -
      (damped ν (t^2) (t^3 • x)-damped σ (t^2) (t^3 • x))| ≤
      (costA E C * t^2)*(1-heat (t^2) x) + costB E C * t^4 := by
  let γ := stdGaussian E
  let a := fun z : E => (6*C + 2*C*‖z‖)*t^2*(1-heat (t^2) x)
  let b := fun z : E => 3*C*t^4*‖z‖^2
  have i : Integrable a γ := ((integrable_const _ |>.add
    (moment_one.const_mul (2*C))).mul_const _).mul_const _
  have j : Integrable b γ := moment_two.const_mul _
  have v (ρ : Measure E) [IsFiniteMeasure ρ] :
      Integrable (fun z => deficit ρ (t^2 • z)) γ := by
    simpa only [zero_add] using finite_blur ρ (t^2) 0
  have q := ((finite_blur ν (t^2) (t^3 • x)).sub (finite_blur σ (t^2) (t^3 • x))).sub
    ((v ν).sub (v σ))
  rw [error_integral ν σ (t^3 • x) (t^2),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans (integral_mono
    ((integrable_const _).sub q).norm (i.add j) (fun z => ?_)) ?_)
  · rw [Real.norm_eq_abs]
    exact BlurError.split h d x z
  simp only [Pi.add_apply]
  rw [integral_add i j]
  unfold a b
  rw [integral_mul_const,integral_mul_const,
    integral_add (integrable_const _) (moment_one.const_mul _)]
  simp only [γ,costA,costB,integral_const_mul,integral_const,probReal_univ,one_smul]
  exact le_of_eq (by ring)

theorem damped_int (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (δ u : ℝ) :
    Integrable (fun x => damped ν δ (u • x)) μ :=
  (finite_both μ ν u δ).integral_prod_left

theorem weighted_int (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (δ u : ℝ) :
    Integrable (fun x => heat δ x * deficit ν (u • x)) μ := by
  have h := (finite_both ν μ u δ).integral_prod_right
  have a (y : E) : ∫ x, heat δ y * cost y (u • x) ∂ν = heat δ y * deficit ν (u • y) := by
    simp only [integral_const_mul,swap y,deficit]
  simpa only [a] using h

theorem replace (h : matchesAt ν σ C) (k : controlled μ K) (d : 0 ≤ t) :
    |(pair μ ν (t^3)-pair μ σ (t^3)) -
      (smooth μ ν (t^2) (t^3)-smooth μ σ (t^2) (t^3))| ≤ budget μ C K * t^4 := by
  have a := (Cosine.integral μ ν (t^3)).sub (Cosine.integral μ σ (t^3))
  have b := (damped_int μ ν (t^2) (t^3)).sub (damped_int μ σ (t^2) (t^3))
  have i := (tail_int μ (t^2)).const_mul (costA E C*t^2)
  have j := integrable_const (μ := μ) (costB E C*t^4)
  unfold pair smooth
  rw [← integral_sub (Cosine.integral μ ν _) (Cosine.integral μ σ _),
      ← integral_sub (damped_int μ ν _ _) (damped_int μ σ _ _)]
  erw [← integral_sub a b,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans
    (integral_mono (a.sub b).norm (i.add j) (fun x => ?_)) ?_)
  · rw [Real.norm_eq_abs]
    exact pointwise h d x
  simp only [Pi.add_apply]
  rw [integral_add i j,integral_const_mul,integral_const,smul_eq_mul]
  have u : 0 ≤ costA E C := by
    have z : 0 ≤ ∫ w, ‖w‖ ∂stdGaussian E := integral_nonneg fun _ => norm_nonneg _
    have c : 0 ≤ C := h.nonneg
    unfold costA
    positivity
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (k (t^2) (sq_nonneg t))
    (mul_nonneg u (sq_nonneg t))) _).trans (le_of_eq ?_)
  unfold budget
  ring

theorem remaining (h : matchesAt μ ρ C) (k : controlled ν K) (d : 0 ≤ t) :
    |smooth μ ν (t^2) (t^3) - smooth ρ ν (t^2) (t^3)| ≤ 2*C*K*t^4 := by
  rw [smooth,smooth,dual,dual,← integral_sub (weighted_int ν μ _ _) (weighted_int ν ρ _ _),
    ← Real.norm_eq_abs]
  have i := ((weighted_int ν μ (t^2) (t^3)).sub (weighted_int ν ρ (t^2) (t^3))).norm
  refine (norm_integral_le_integral_norm _).trans (le_trans
    (integral_mono i ((tail_int ν (t^2)).const_mul (2*C*t^2)) (fun x => ?_)) ?_)
  · simp only [← mul_sub,Real.norm_eq_abs]
    exact low h d x
  rw [integral_const_mul]
  have c : 0 ≤ C := h.nonneg
  exact (mul_le_mul_of_nonneg_left (k (t^2) (sq_nonneg t))
    (by positivity : 0 ≤ 2*C*t^2)).trans (le_of_eq (by ring))

theorem mixed_bound {D L M N : ℝ} (h : matchesAt μ ρ C) (l : matchesAt ν σ D)
    (k : controlled μ K) (r : controlled ρ L) (v : controlled ν M) (w : controlled σ N)
    (d : 0 ≤ t) :
    |pair μ ν (t^3)-pair μ σ (t^3) - (pair ρ ν (t^3)-pair ρ σ (t^3))| ≤
      (budget μ D K + budget ρ D L + 2*C*M + 2*C*N)*t^4 := by
  have a := abs_le.mp (replace l k d)
  have b := abs_le.mp (replace l r d)
  have f := abs_le.mp (remaining h v d)
  have g := abs_le.mp (remaining h w d)
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,b.1,b.2,f.1,f.2,g.1,g.2]

end Continuum.DampedPair
