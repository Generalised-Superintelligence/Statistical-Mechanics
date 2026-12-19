module

public import Continuum.Plancherel
public import Continuum.CosineLaw
public import Continuum.BodyRays

/-!
# The spectral measure of an indicator

Use angular frequencies for the spectral measure. Its mass is the
volume of the body. Its cosine deficit at any displacement is exactly
the volume lost by translating the body by that displacement.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory SchwartzMap FourierTransform
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
open Set Continuum.Dilation Continuum.Overlap Continuum.Cosine
namespace Continuum.SpectralBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {S : Set E}

def flag (S : Set E) := S.indicator (fun _ => (1:ℂ))
def weight (S : Set E) (x : E) := ‖𝓕 (flag S) x‖^2
def raw (S : Set E) := volume.withDensity (fun x => ENNReal.ofReal (weight S x))
def angular (S : Set E) := (raw S).map (fun x => (2*π) • x)

variable (m : MeasurableSet S) (b : volume S < ⊤)
include m b

theorem finite : Integrable (flag S) := by
  rw [flag,integrable_indicator_iff m]
  exact integrableOn_const b.ne

theorem square : MemLp (flag S) 2 :=
  memLp_indicator_const _ m.nullMeasurableSet _ (Or.inr b.ne)

theorem integrable : Integrable (weight S) := by
  unfold weight
  simpa using!
    (Plancherel.square (finite m b) (square m b)).integrable_norm_rpow (by norm_num) (by norm_num)

theorem continuous : Continuous (weight S) :=
  (Plancherel.continuous (finite m b)).norm.pow _

theorem spectral : IsFiniteMeasure (angular S) :=
  letI : IsFiniteMeasure (raw S) := isFiniteMeasure_withDensity_ofReal (integrable m b).2
  Measure.isFiniteMeasure_map _ _

theorem formula {f : E → ℝ} (p : Continuous f) :
    ∫ x, f x ∂angular S = ∫ x, weight S x * f ((2*π) • x) := by
  rw [angular,integral_map (by fun_prop) p.aestronglyMeasurable,raw,
    integral_withDensity_eq_integral_toReal_smul (continuous m b).measurable.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top) _]
  have h (x : E) : 0 ≤ weight S x := sq_nonneg _
  simp only [ENNReal.toReal_ofReal (h _),smul_eq_mul]

theorem overlap (v : E) :
    (∫ x, weight S x * cos (2*π*⟪v,x⟫)) = volume.real (stay S v) := by
  let T := (fun x => x+v) ⁻¹' S
  have u : MeasurableSet T := m.preimage (by fun_prop)
  have d : volume T < ⊤ := by rw [show volume T = volume S from measure_preimage_add_right volume v S]; exact b
  have e : flag T = fun x => flag S (x+v) := by
    funext x
    by_cases a : x+v ∈ S <;> simp [flag,T,a]
  have k := Plancherel.product (finite m b) (square m b) (finite u d) (square u d)
  have eq (x : E) : conj (flag S x) * flag T x =
      (stay S v).indicator (fun _ => (1:ℂ)) x := by
    by_cases a : x ∈ S <;> by_cases l : x+v ∈ S <;> simp [flag,T,stay,a,l]
  simp only [eq] at k
  rw [integral_indicator_const (1:ℂ) (show MeasurableSet (stay S v) from m.inter u)] at k
  have z (x : E) :
      conj (𝓕 (flag S) x) * 𝓕 (flag T) x =
        (weight S x:ℂ) * Complex.exp ((2*π*⟪v,x⟫:ℝ)*Complex.I) := by
    rw [e,Plancherel.translate,weight,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  have i : Integrable (fun x => conj (𝓕 (flag S) x) * 𝓕 (flag T) x) := by
    have a := Plancherel.continuous (finite m b)
    have l := Plancherel.continuous (finite u d)
    refine (integrable m b).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [z,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by unfold weight; positivity)]
  have r := integral_re i
  rw [k] at r
  simpa only [z,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero,Complex.real_smul, mul_one] using r

theorem total : ∫ x, weight S x = volume.real S := by
  simpa [stay] using overlap m b 0

theorem deficit_eq (v : E) : deficit (angular S) v = loss volume S v := by
  rw [deficit,formula m b (by unfold cost; fun_prop)]
  have c : Integrable (fun x => weight S x * cos (2*π*⟪v,x⟫)) := by
    have y := continuous m b
    refine (integrable m b).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ weight S x from sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _)
  have e : leave S v = S \ stay S v := by
    ext x
    simp only [leave,stay,mem_sdiff,mem_preimage,mem_inter_iff,add_comm v x]
    tauto
  simp only [cost,real_inner_smul_right,real_inner_comm v,mul_sub,mul_one]
  rw [integral_sub (integrable m b) c,overlap m b,total m b,loss,e]
  exact (measureReal_sdiff inter_subset_left (m.inter (m.preimage (by fun_prop))) b.ne).symm

end Continuum.SpectralBody
