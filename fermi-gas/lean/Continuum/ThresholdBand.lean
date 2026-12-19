module

public import Continuum.ThresholdChart

/-!
# Integrating the level-coordinate estimate over the surface

A chart supplies the ordinary change of variables for all bounded
measurable tests, the change of the Jacobian in the level direction,
and the Taylor remainder of the translated defining function. The
two measures carry the same volume normalization.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum Continuum.ThresholdOverlap
open Continuum.ThresholdProfile Continuum.ThresholdChart
namespace Continuum.ThresholdBand

variable {m : Measure ℝ} [IsProbabilityMeasure m] {K H δ : ℝ}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {σ : Measure X} [IsFiniteMeasure σ]
  {S : SinhWindow.Surface X E} {μ : Measure Ω}
  {g : Ω → ℝ} {q : E → Ω → ℝ} {r : ℝ}

def slope (S : SinhWindow.Surface X E) (y : E) (x : X) := S.speed x * ⟪S.normal x,y⟫

structure Chart (μ : Measure Ω) (σ : Measure X) (S : SinhWindow.Surface X E)
    (g : Ω → ℝ) (q : E → Ω → ℝ) (K r : ℝ) where
  regular : Measurable g
  shift : ∀ y, Measurable (q y)
  positive : 0 < r
  small : K*r ≤ 1/2
  outside : Measure Ω
  compact : IsFiniteMeasure outside
  away : ∀ y, ‖y‖ ≤ r → ∀ᵐ z ∂outside, 0 < g z*q y z ∧
    1 ≤ K*min |g z| |q y z| ∧ |g z-q y z| ≤ K*‖y‖
  point : X → ℝ → Ω
  coordinate : ∀ x, Measurable (point x)
  jac : X → ℝ → ℝ
  measurable : ∀ x, Measurable (jac x)
  level : ∀ x s, jac x s ≠ 0 → g (point x s) = s
  line : ∀ y, ‖y‖ ≤ r → ∀ x, Line K ‖y‖ (slope S y x) (S.speed x)⁻¹
    (jac x) (q y ∘ point x)
  volume : ∀ f : Ω → ℝ, Measurable f → (∀ z, f z ∈ Icc (0:ℝ) 1) →
    Integrable (fun x => ∫ s, jac x s * f (point x s)) σ ∧
    (∫ z, f z ∂μ)/2 =
      (∫ z, f z ∂outside) + ∫ x, ∫ s, jac x s * f (point x s) ∂volume ∂σ

def test (m : Measure ℝ) (δ : ℝ) (g w : Ω → ℝ) (z : Ω) :=
  (survival m δ (g z) - survival m δ (w z))^2

def normal (m : Measure ℝ) (δ : ℝ) (S : SinhWindow.Surface X E) (y : E) (x : X) :=
  RayFormula.gap (fun t => window m (δ/S.speed x*t)) ⟪S.normal x,y⟫

variable (a : Chart μ σ S g q K r) (b : Regular m K)
include a b

omit [BorelSpace E] [IsFiniteMeasure σ] [IsProbabilityMeasure m] in
theorem exterior (p : 0 < δ) {y : E} (l : ‖y‖ ≤ r) :
    |∫ z, test m δ g (q y) z ∂a.outside| ≤ K^6 * ‖y‖^2 * a.outside.real univ := by
  let _ := a.compact
  have k := zero_le_one.trans b.one
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [a.away y l] with z h
  obtain ⟨u,v,w⟩ := h
  have n := off b p u
  let d := survival m δ (g z)-survival m δ (q y z)
  have e : |d| ≤ K^3*‖y‖ := by
    have i := le_mul_of_one_le_left (abs_nonneg d) v
    rw [mul_assoc] at i
    exact i.trans ((mul_le_mul_of_nonneg_left (n.trans
      (mul_le_mul_of_nonneg_left w k)) k).trans_eq (by ring))
  rw [test,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs,mul_pow,← pow_mul] using pow_le_pow_left₀ (abs_nonneg d) e 2

omit [BorelSpace E] [IsFiniteMeasure σ] in
theorem interior (p : 0 < δ) {y : E} (l : ‖y‖ ≤ r) (x : X) :
    |(∫ s, a.jac x s * test m δ g (q y) (a.point x s)) - normal m δ S y x| ≤
      price K * ‖y‖^2 := by
  have v := (compare b p (norm_nonneg y)
    ((mul_le_mul_of_nonneg_left l (zero_le_one.trans b.one)).trans a.small)
    (a.line y l x) (a.measurable x) ((a.shift y).comp (a.coordinate x))).2
  rw [slope,speed (S.positive x)] at v
  have e (s : ℝ) : a.jac x s * test m δ g (q y) (a.point x s) =
      slice m δ (a.jac x) (q y ∘ a.point x) s := by
    by_cases h : a.jac x s = 0
    · simp [slice,h]
    simp [slice,test,a.level x s h]
  simp_rw [e]
  exact v

def cost (a : Chart μ σ S g q K r) := K^6*a.outside.real univ + price K*σ.real univ

theorem local_bound (p : 0 < δ) {y : E} (l : ‖y‖ ≤ r) :
    |(∫ z, test m δ g (q y) z ∂μ)/2 - ∫ x, normal m δ S y x ∂σ| ≤ cost a * ‖y‖^2 := by
  have e := (ThresholdOverlap.monotone m δ).measurable
  have i : Measurable (test m δ g (q y)) :=
    ((e.comp a.regular).sub (e.comp (a.shift y))).pow_const _
  have j : ∀ z, test m δ g (q y) z ∈ Icc (0:ℝ) 1 := by
    intro z
    refine ⟨sq_nonneg _,?_⟩
    have u := ThresholdOverlap.range m δ (g z)
    have v := ThresholdOverlap.range m δ (q y z)
    rw [mem_Icc] at u v
    rw [test,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (by grind)
  obtain ⟨f,w⟩ := a.volume _ i j
  let u := fun x => ∫ s, a.jac x s * test m δ g (q y) (a.point x s)
  have n : Measurable (normal m δ S y) := by
    have s := S.meas
    have t := S.valid
    unfold normal
    simp_rw [gap]
    refine (StronglyMeasurable.integral_prod_right' (ν := m.prod m)
      (f := fun v : X × (ℝ × ℝ) => overlap ⟪S.normal v.1,y⟫
        (δ / S.speed v.1 * (v.2.1-v.2.2))) ?_).measurable
    have st : Measurable (fun x => ⟪S.normal x,y⟫) :=
      ((continuous_id.inner (continuous_const (y := y))).measurable).comp s
    unfold overlap
    apply Measurable.stronglyMeasurable
    simp only [← Real.norm_eq_abs]
    exact (((st.comp measurable_fst).norm.sub (by fun_prop)).max measurable_const)
  have k : ∀ x, ‖u x - normal m δ S y x‖ ≤ price K*‖y‖^2 := by
    intro x
    rw [Real.norm_eq_abs]
    exact interior a b p l x
  have t : Integrable (u - normal m δ S y) σ := (integrable_const _).mono'
    (f.aestronglyMeasurable.sub n.aestronglyMeasurable) (ae_of_all _ k)
  have v : Integrable (normal m δ S y) σ := by
    change Integrable u σ at f
    simpa only [sub_sub_cancel] using f.sub t
  have z := norm_integral_le_of_norm_le_const (f := fun x => u x - normal m δ S y x)
    (ae_of_all σ k)
  rw [integral_sub f v,Real.norm_eq_abs] at z
  rw [w,add_sub_assoc]
  refine (abs_add_le ..).trans ((add_le_add (exterior a b p l) z).trans_eq ?_)
  unfold cost
  ring

end Continuum.ThresholdBand
