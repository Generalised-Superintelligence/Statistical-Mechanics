module

public import Lattice.LevelVariance

/-!
# Absolute integrability of the thermal adjustment at every fixed scale
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped Classical RealInnerProductSpace
open Continuum.Directions Continuum.Cosine Continuum.SinhWindow
namespace Lattice.CrossDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Surface X E)
variable {ν : Measure E} {τ : Measure (Sphere E)} [IsFiniteMeasure ν] [IsFiniteMeasure τ]
  {M : ℝ}

def slice (s : Surface X E) (D V : E → ℝ) (r : ℝ) (u : X) (t : ℝ) : ℝ :=
  kernel (rate s r u) t * (D (t • s.normal u)-V (t • s.normal u))

theorem weighted_kernel (a t : ℝ) : kernel a t * t^2 = weight (a*t) := by
  unfold kernel weight
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem width_bound (x : E) : |width τ x| ≤ τ.real univ * ‖x‖ := by
  rw [width,← Real.norm_eq_abs,mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs,abs_abs]; exact projection u x)

omit [IsFiniteMeasure ν] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem slice_envelope (model : Models ν τ M) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u t, |slice s (deficit ν) (width τ) r u t| ≤
      B*Continuum.CauchyRay.pdf t := by
  obtain ⟨L,hL⟩ := (data s hr).decay
  let N := max L 0
  let C := M+τ.real univ
  let B := 2*(M+C*N)*π
  have np : 0 ≤ N := le_max_right _ _
  have cp : 0 ≤ C := add_nonneg model.nonneg measureReal_nonneg
  have bp : 0 ≤ B := by unfold B; positivity [model.nonneg]
  refine ⟨B,bp,fun u t => ?_⟩
  let a := rate s r u
  have Kpos : 0 ≤ kernel a t := sq_nonneg _
  have wm := (range (a*t)).2
  have wn := (range (a*t)).1
  have wd : weight (a*t)*|t| ≤ N := (hL (u,t)).trans (le_max_left _ _)
  have hn : ‖t • s.normal u‖ = |t| := by rw [norm_smul,s.unit,Real.norm_eq_abs,mul_one]
  have sq : |deficit ν (t • s.normal u) - width τ (t • s.normal u)| ≤ M*t^2 := by
    have h := model.residue (t • s.normal u)
    rwa [hn,sq_abs] at h
  have dn : |deficit ν (t • s.normal u)| ≤ M*|t| := by
    have h := Continuum.MomentLimit.linear model (L := 1) zero_lt_one (t • s.normal u)
    simpa only [inv_one,one_smul,one_mul,hn] using h
  have lin : |deficit ν (t • s.normal u) - width τ (t • s.normal u)| ≤ C*|t| := by
    have q := width_bound (τ := τ) (t • s.normal u)
    rw [hn] at q
    exact (abs_sub _ _).trans ((add_le_add dn q).trans_eq (by unfold C; ring))
  have small : |slice s (deficit ν) (width τ) r u t| ≤ M := by
    rw [slice,abs_mul,abs_of_nonneg Kpos]
    calc
      _ ≤ kernel a t*(M*t^2) := mul_le_mul_of_nonneg_left sq Kpos
      _ = M*weight (a*t) := by rw [mul_left_comm,weighted_kernel]
      _ ≤ M := mul_le_of_le_one_right model.nonneg wm
  have big : |slice s (deficit ν) (width τ) r u t| * t^2 ≤ C*N := by
    rw [slice,abs_mul,abs_of_nonneg Kpos]
    calc
      _ ≤ (kernel a t*(C*|t|))*t^2 := by gcongr
      _ = C*(weight (a*t)*|t|) := by
        rw [← weighted_kernel a t]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left wd cp
  unfold Continuum.CauchyRay.pdf B
  rw [show 2*(M+C*N)*π*(π⁻¹*(1+t^2)⁻¹) = 2*(M+C*N)/(1+t^2) by
    field_simp [pi_ne_zero]]
  apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
  have nn : 0 ≤ |slice s (deficit ν) (width τ) r u t| := abs_nonneg _
  by_cases h : t^2 ≤ 1
  · nlinarith [mul_le_mul_of_nonneg_left h nn, mul_nonneg cp np]
  · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) nn,model.nonneg]

theorem adjustment_integrable (model : Models ν τ M) {r : ℝ} (hr : 0 < r) :
    (∀ u, Integrable (slice s (deficit ν) (width τ) r u)) ∧
    Integrable (fun u => π⁻¹ * ∫ t, slice s (deficit ν) (width τ) r u t) σ := by
  obtain ⟨B,b,hB⟩ := slice_envelope s model hr
  have hp : Integrable Continuum.CauchyRay.pdf := by
    rw [← funext Continuum.CauchyRay.density]
    exact ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := 1)
  have m : Measurable (fun p : X × ℝ => slice s (deficit ν) (width τ) r p.1 p.2) := by
    have ns : Measurable (fun p : X × ℝ => s.normal p.1) := s.meas.comp measurable_fst
    have v : Measurable (fun p : X × ℝ => s.speed p.1) := s.valid.comp measurable_fst
    have lin : Measurable (fun p : X × ℝ => p.2 • s.normal p.1) := measurable_snd.smul ns
    have a : Measurable (fun p : X × ℝ => rate s r p.1) := by unfold rate; fun_prop
    unfold slice kernel
    exact ((a.div (Real.measurable_sinh.comp (a.mul measurable_snd))).pow_const 2).mul
      (((Continuum.Cosine.limit ν).measurable.comp lin).sub ((width_continuous τ).measurable.comp lin))
  have hi (u : X) : Integrable (slice s (deficit ν) (width τ) r u) := by
    refine (hp.const_mul B).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hB u t
  refine ⟨hi,?_⟩
  apply Continuum.Cosine.bounded (K := π⁻¹ * ∫ t, B*Continuum.CauchyRay.pdf t)
  · exact measurable_const.mul m.stronglyMeasurable.integral_prod_right'.measurable
  intro u
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr pi_pos.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pi_pos.le)
  exact (norm_integral_le_integral_norm _).trans (integral_mono (hi u).norm (hp.const_mul B)
    (fun t => by rw [Real.norm_eq_abs]; exact hB u t))

end Lattice.CrossDifference
