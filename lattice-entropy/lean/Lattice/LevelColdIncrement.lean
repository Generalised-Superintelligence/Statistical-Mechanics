module

public import Lattice.LevelCooling

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped Classical Lattice.Symbol Lattice.Angular
open Lattice.Symbol
open Continuum.ThresholdBand
namespace Lattice.LevelCold

variable {d : Type*} [Fintype d]

theorem square_diff_le {a b c e : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1) :
    |(a-c)^2-(b-e)^2| ≤ 2*(|a-b|+|c-e|) := by
  have h₁ : |a-c| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hc.2],by linarith [ha.2,hc.1]⟩
  have h₂ : |b-e| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1,he.2],by linarith [hb.2,he.1]⟩
  have h₃ : |a-c-(b-e)| ≤ |a-b|+|c-e| := by
    rw [show a-c-(b-e) = (a-b)-(c-e) by ring, sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have h₄ : |a-c+(b-e)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith)
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul h₄ h₃ (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem increment_square_integrable {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (y : EuclideanSpace ℝ d) : Integrable (fun x => (a x-a (x+Angular.rotate y))^2) := by
  have hm := (ha.meas.sub (ha.meas.comp (measurable_id.add_const (Angular.rotate y)))).pow_const 2
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_one₀ (abs_nonneg _)
    change |a x-a (x+Angular.rotate y)| ≤ 1
    have h₁ := ha.bounds x
    have h₂ := ha.bounds (x+Angular.rotate y)
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩

theorem increment_difference {a b : UnitAddTorus d → ℝ} (ha : Occupation a) (hb : Occupation b)
    (y : EuclideanSpace ℝ d) :
    |LocalIncrement.increment a y-LocalIncrement.increment b y| ≤ 2*(∫ x, |a x-b x|) := by
  let z := Angular.rotate y
  let f (x : UnitAddTorus d) := |a x-b x|
  have ht : Integrable f := (ha.integral.sub hb.integral).abs
  have ht' : Integrable (fun x => f (x+z)) := ht.comp_add_right z
  have hA := increment_square_integrable ha y
  have hB := increment_square_integrable hb y
  unfold LocalIncrement.increment
  rw [← sub_div, ← integral_sub hA hB, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc
    _ ≤ ∫ x, |(a x-a (x+z))^2-(b x-b (x+z))^2| := by
      simpa [Real.norm_eq_abs,z] using norm_integral_le_integral_norm
        (fun x => (a x-a (x+z))^2-(b x-b (x+z))^2)
    _ ≤ ∫ x, 2*(f x+f (x+z)) :=
      integral_mono (hA.sub hB).abs ((ht.add ht').const_mul 2)
        (fun x => square_diff_le (ha.bounds x) (hb.bounds x)
          (ha.bounds (x+z)) (hb.bounds (x+z)))
    _ = _ := by rw [integral_const_mul,integral_add ht ht',integral_add_right_eq_self]; unfold f; ring

variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)}
  {g : UnitAddTorus d → ℝ} {K r : ℝ}
variable (a : Chart volume σ S g (ThresholdVariance.shift g) K r)

theorem cooling_increment_bound (hK : 2 ≤ K) {T : ℝ} (hT : 0 < T)
    (y : EuclideanSpace ℝ d) :
    |LocalIncrement.increment (FermiDirac.fermi g T) y -
      LocalIncrement.increment (LevelCooling.cold g) y| ≤ 2*LevelCooling.constant a*T := by
  have h := increment_difference (FermiDirac.admissible a hT) (LevelCooling.cold_admissible a) y
  exact h.trans ((mul_le_mul_of_nonneg_left
    (LevelCooling.distance_bound a hK hT) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

include a in
theorem cooling_increment (hK : 2 ≤ K) (y : EuclideanSpace ℝ d) :
    Tendsto (fun T : ℝ => LocalIncrement.increment (FermiDirac.fermi g T) y) (𝓝[>] 0)
      (𝓝 (LocalIncrement.increment (LevelCooling.cold g) y)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun T : ℝ => 2*LevelCooling.constant a*T) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul
        (2*LevelCooling.constant a)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [Real.norm_eq_abs]
  exact cooling_increment_bound a hK hT y

end Lattice.LevelCold
