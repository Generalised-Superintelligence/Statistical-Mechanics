module

public import Continuum.CauchyPair

/-!
# The angle correction

Pairing the two reference spectra leaves a single exponential integral
for each pair of directions. The chord calculation gives its finite part
also when the directions are perpendicular.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.ExponentialChord Continuum.CauchyPair
namespace Continuum.AngleTerm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def cosine (u v : Sphere E) := |⟪(u:E),(v:E)⟫|
def piece (a t : ℝ) := (rise a t - if t < 1 then t*a else 0) / t^2
def penalty (σ τ : Measure (Sphere E)) :=
  ∫ u, (∫ v, constant (cosine v u) ∂τ) ∂σ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem range (u v : Sphere E) : cosine u v ∈ Icc (0:ℝ) 1 :=
  ⟨abs_nonneg _,(projection u v).trans_eq (unit v)⟩

theorem uniform {a t : ℝ} (h : a ∈ Icc (0:ℝ) 1) (p : 0 < t) :
    |piece a t| ≤ 2*(1+t^2)⁻¹ := by
  have l := ExponentialChord.bounds (mul_nonneg h.1 p.le)
  rw [piece,abs_div,abs_of_pos (sq_pos_of_pos p),← div_eq_mul_inv]
  split
  · rename_i k
    have b : |rise a t - t*a| ≤ t^2 := by
      rw [mul_comm t,rise]
      exact l.2.2.2.trans (pow_le_pow_left₀ (mul_nonneg h.1 p.le)
        (mul_le_of_le_one_left p.le h.2) 2)
    refine ((div_le_one (sq_pos_of_pos p)).mpr b).trans ?_
    rw [one_le_div (by positivity)]
    linarith only [pow_le_one₀ p.le k.le (n := 2)]
  rename_i k
  rw [sub_zero,rise,abs_of_nonneg l.1]
  refine (div_le_div_of_nonneg_right l.2.1 (sq_nonneg _)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [one_le_pow₀ (not_lt.mp k) (n := 2)]

omit [FiniteDimensional ℝ E] in
theorem measurable (u : Sphere E) :
    Measurable (fun p : Sphere E × ℝ => piece (cosine p.1 u) p.2) := by
  have j : Measurable (fun p : Sphere E × ℝ => cosine p.1 u) := by
    apply Continuous.measurable
    unfold cosine
    fun_prop
  unfold piece rise
  refine (measurable_const.sub (j.mul measurable_snd).neg.exp).sub ?_ |>.div (measurable_snd.pow_const 2)
  exact (measurable_snd.mul j).piecewise (measurableSet_Iio.preimage measurable_snd) measurable_const

omit [FiniteDimensional ℝ E] in
theorem integrable (τ : Measure (Sphere E)) [IsFiniteMeasure τ] (u : Sphere E) :
    Integrable (fun p : Sphere E × ℝ => piece (cosine p.1 u) p.2)
      (τ.prod (volume.restrict (Ioi 0))) := by
  refine ((integrable_const (2:ℝ)).mul_prod integrable_inv_one_add_sq.integrableOn).mono'
    (measurable u).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
    (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi)] with w p
  rw [Real.norm_eq_abs]
  exact uniform (range w.1 u) p

theorem read (τ : Measure (Sphere E)) [IsFiniteMeasure τ] (u : Sphere E) {t : ℝ} (p : 0 < t) :
    (∫ v, piece (cosine v u) t ∂τ) =
      (ray (cauchy τ) u t - if t < 1 then t*width τ u else 0) / t^2 := by
  have j (v : Sphere E) :
      1-exp (-|⟪(v:E),t • (u:E)⟫|) = rise (cosine v u) t := by
    rw [real_inner_smul_right,abs_mul,abs_of_pos p,rise,cosine,mul_comm t]
  have i := finite_rise τ (t • (u:E))
  simp only [j] at i
  rw [ray,transform]
  simp only [piece,integral_div,j]
  split
  · have z : Integrable (fun v => cosine v u) τ := finite_width τ u
    rw [integral_sub i (z.const_mul t),integral_const_mul,width]
    rfl
  simp

theorem evaluation (τ : Measure (Sphere E)) [IsFiniteMeasure τ] (u : Sphere E) :
    intercept (cauchy τ) τ u = ∫ v, constant (cosine v u) ∂τ := by
  rw [intercept,finitePart_eq_strict_cutoff]
  have e (v : Sphere E) : constant (cosine v u) = ∫ t in Ioi 0, piece (cosine v u) t := by
    rw [← ExponentialChord.formula (range v u).1,finitePart_eq_strict_cutoff]
    rfl
  simp_rw [e]
  rw [integral_integral_swap (f := fun v t => piece (cosine v u) t) (integrable τ u)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ p => (read τ u p).symm)

theorem correction (σ τ : Measure (Sphere E)) [IsFiniteMeasure σ] [IsFiniteMeasure τ] :
    term σ (cauchy τ) τ = penalty σ τ := by simp only [term,penalty,evaluation]

theorem symmetry (σ τ : Measure (Sphere E)) [IsFiniteMeasure σ] [IsFiniteMeasure τ] :
    slope σ τ = slope τ σ := by
  have h : Integrable (Function.uncurry (fun u v : Sphere E => cosine v u)) (σ.prod τ) :=
    Continuum.Cosine.bounded (by apply Continuous.measurable; unfold Function.uncurry cosine; fun_prop)
      (K := 1) (fun p => by change |cosine p.2 p.1| ≤ 1; rw [abs_of_nonneg (range p.2 p.1).1]; exact (range p.2 p.1).2)
  change (∫ u, (∫ v, cosine v u ∂τ) ∂σ) = ∫ v, (∫ u, cosine u v ∂σ) ∂τ
  rw [integral_integral_swap h]
  simp only [cosine,real_inner_comm]

end Continuum.AngleTerm
