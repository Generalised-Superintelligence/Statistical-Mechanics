module

public import Lattice.Surface

/-!
# Cooling at an arbitrary rate

No comparison of the thermal length with the diameter of the sample
is imposed. The Fermi level is required to have zero Haar measure.
Temperatures may be exactly zero on any subsequence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
namespace Lattice.Cooling

variable {d : Type*} [Fintype d]

def seaSet (e : UnitAddTorus d → ℝ) (μ : ℝ) := {t | e t < μ}

def occupation (e : UnitAddTorus d → ℝ) (μ T : ℝ) : UnitAddTorus d → ℝ :=
  if T = 0 then filled (seaSet e μ) else fun t => 1 / (1 + Real.exp ((e t - μ) / T))

variable {e : UnitAddTorus d → ℝ} {μ : ℝ}

omit [Fintype d] in
theorem sea_meas (me : Measurable e) (μ : ℝ) : MeasurableSet (seaSet e μ) :=
  measurableSet_lt me measurable_const

omit [Fintype d] in
theorem valid (me : Measurable e) (μ T : ℝ) : Occupation (occupation e μ T) := by
  unfold occupation
  split
  · exact sea (sea_meas me μ)
  · refine ⟨by fun_prop,fun t => ?_⟩
    have p := Real.exp_pos ((e t - μ) / T)
    exact ⟨by positivity,div_le_self (by norm_num) (by linarith)⟩

omit [Fintype d] in
theorem pointwise {t : UnitAddTorus d} (off : e t ≠ μ) :
    Tendsto (fun T => occupation e μ T t) (𝓝[≥] 0) (𝓝 (filled (seaSet e μ) t)) := by
  rw [← insert_Ioi,nhdsWithin_insert,tendsto_sup]
  constructor
  · simpa only [occupation,ite_true] using tendsto_pure_nhds (fun T => occupation e μ T t) 0
  have eq : (fun T => occupation e μ T t) =ᶠ[𝓝[>] 0]
      fun T => 1 / (1 + Real.exp ((e t - μ) * T⁻¹)) := by
    filter_upwards [self_mem_nhdsWithin] with T ht
    rw [occupation,ite_eq_right (ne_of_gt ht),div_eq_mul_inv (e t - μ)]
  apply Tendsto.congr' eq.symm
  rcases lt_or_gt_of_ne off with lt|gt
  · rw [filled,indicator_of_mem (show t ∈ seaSet e μ from lt)]
    have a := Real.tendsto_exp_atBot.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr lt))
    simpa only [Pi.div_def,Function.comp_def,add_zero,div_one] using
      (tendsto_const_nhds (x := (1:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).add a)
        (by norm_num)
  · rw [filled,indicator_of_notMem (show t ∉ seaSet e μ from lt_asymm gt)]
    have a := Real.tendsto_exp_atTop.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr gt))
    exact tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop a)

theorem limit (null : volume {t | e t = μ} = 0) {T : ℕ → ℝ}
    (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0)) :
    ∀ᵐ t, Tendsto (fun n => occupation e μ (T n) t) atTop (𝓝 (filled (seaSet e μ) t)) := by
  have off : ∀ᵐ t, e t ≠ μ := ae_iff.mpr (by simpa using null)
  exact off.mono fun _ ht => (pointwise ht).comp (tendsto_nhdsWithin_iff.mpr
    ⟨cool,Eventually.of_forall nonneg⟩)

theorem empty_bulk (E : Set (UnitAddTorus d)) : bulk (filled E) = 0 := by
  have z : (fun t => filled E t * (1 - filled E t)) = fun _ => (0:ℝ) := by
    funext t
    by_cases ht : t ∈ E <;> simp [filled,ht]
  rw [bulk,z,integral_zero]

theorem criterion (S : ℕ → Set (d → ℝ)) (m : ∀ n, MeasurableSet (S n))
    (fin : ∀ n, volume (S n) < ⊤) (A : ℕ → (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ n θ, θ ∈ unitCell → ∀ i, i ∈ A n θ ↔ latticeCast i + θ ∈ S n)
    (me : Measurable e) (null : volume {t | e t = μ} = 0) {T : ℕ → ℝ}
    (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (θ : ℕ → d → ℝ)
    (V : (d → ℤ) → ℝ) {C : ℝ}
    (bound : ∀ n h, |crossingDefect (S n) (A n (θ n)) (r n) h| ≤ C)
    (ray : ∀ h, ∀ j : ℕ, 0 < j →
      Tendsto (fun n => r n * volumeLoss (S n) (j • h)) atTop (𝓝 ((j:ℝ) * V h))) :
    Tendsto (fun n => r n * (excess (occupation e μ (T n)) (A n (θ n)) -
      Surface.average (occupation e μ (T n)) (A n))) atTop (𝓝 0) ↔
      ∀ h, weight (coeff (filled (seaSet e μ))) h ≠ 0 → Tendsto (fun n =>
        r n * (crossings (A n (θ n)) h:ℝ)) atTop (𝓝 (V h)) := by
  have hm := sea_meas me μ
  have base := Amplification.variance_criterion S m fin A sample
    (coeff (filled (seaSet e μ))) (hermitian _) (projection hm).summable
    (projection hm).tsum_eq r hr θ V bound ray
  have bridge := replace_symbol S m fin A sample (a := fun n => occupation e μ (T n))
    (fun n => valid me μ _) (sea hm) (limit null nonneg cool) r θ bound
  have simpE (B : Finset (d → ℤ)) : excess (filled (seaSet e μ)) B =
      varianceTrace (coeff (filled (seaSet e μ))) B := by simp [excess,empty_bulk]
  have simpA (B : (d → ℝ) → Finset (d → ℤ)) : Surface.average (filled (seaSet e μ)) B =
      shiftMean (coeff (filled (seaSet e μ))) B := by simp only [Surface.average,simpE,shiftMean]
  simp_rw [simpE,simpA] at bridge
  rw [← base]
  constructor
  · intro x
    simpa only [sub_sub_cancel,sub_zero] using x.sub bridge
  · intro y
    simpa only [sub_add_cancel,add_zero] using bridge.add y

end Lattice.Cooling
