module

public import Lattice.Cooling
public import Lattice.Amplification

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory Set
open Lattice.Crystal Lattice.Sampling Lattice.Symbol

namespace Lattice.SamplingDefect

variable {d α : Type*} [Fintype d] {l : Filter α}

/-- Once the normalized volume loss and the sampled count have limits,
their discrepancy converges to the difference of these limits. -/
theorem defect_limit (S : α → Set (d → ℝ)) (A : α → Finset (d → ℤ))
    (r : α → ℝ) (h : d → ℤ) {V E : ℝ}
    (ray : Tendsto (fun n ↦ r n * volumeLoss (S n) h) l (𝓝 V))
    (count : Tendsto (fun n ↦ r n * (crossings (A n) h : ℝ)) l (𝓝 (V + E))) :
    Tendsto (fun n ↦ crossingDefect (S n) (A n) (r n) h) l (𝓝 E) := by
  simpa only [crossingDefect, mul_sub, add_sub_cancel_left] using count.sub ray

/-- A directional sampling defect is nonnegative whenever the count
has a limit. This uses the continuum ray but no limits for other counts. -/
theorem directional_nonneg [l.NeBot] (S : α → Set (d → ℝ)) (A : α → Finset (d → ℤ))
    (r : α → ℝ) (hr : ∀ n, 0 ≤ r n) (h : d → ℤ) {C V E : ℝ}
    (bound : ∀ n v, |crossingDefect (S n) (A n) (r n) v| ≤ C)
    (ray : ∀ m : ℕ, 0 < m → Tendsto (fun n ↦ r n * volumeLoss (S n) (m • h))
      l (𝓝 ((m : ℝ) * V)))
    (count : Tendsto (fun n ↦ r n * (crossings (A n) h : ℝ)) l (𝓝 (V + E))) : 0 ≤ E := by
  have hvol : Tendsto (fun n ↦ r n * volumeLoss (S n) h) l (𝓝 V) := by
    simpa using ray 1 (by decide)
  have hd := defect_limit S A r h hvol count
  have hn := Amplification.negative_part S A r hr h bound ray
  have hle : -E ≤ 0 := le_of_tendsto_of_tendsto hd.neg hn
    (Eventually.of_forall fun _ ↦ le_max_left _ _)
  linarith

variable {e : UnitAddTorus d → ℝ} {μ : ℝ}

/-- When the individual directional defects have limits, arbitrary-rate
cooling preserves their entire weighted surface discrepancy. The limit
is absolutely summable, and every directional defect is nonnegative. -/
theorem cooling_limit
    (S : ℕ → Set (d → ℝ)) (m : ∀ n, MeasurableSet (S n))
    (fin : ∀ n, volume (S n) < ⊤) (A : ℕ → (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ n θ, θ ∈ unitCell → ∀ i, i ∈ A n θ ↔ latticeCast i + θ ∈ S n)
    (me : Measurable e) (null : volume {t | e t = μ} = 0) {T : ℕ → ℝ}
    (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (θ : ℕ → d → ℝ)
    (V E : (d → ℤ) → ℝ) {C : ℝ}
    (bound : ∀ n h, |crossingDefect (S n) (A n (θ n)) (r n) h| ≤ C)
    (ray : ∀ h, ∀ j : ℕ, 0 < j →
      Tendsto (fun n => r n * volumeLoss (S n) (j • h)) atTop (𝓝 ((j : ℝ) * V h)))
    (count : ∀ h, Tendsto (fun n ↦ r n * (crossings (A n (θ n)) h : ℝ)) atTop (𝓝 (V h + E h))) :
    (∀ h, 0 ≤ E h) ∧ Summable (fun h ↦ weight (coeff (filled (Cooling.seaSet e μ))) h * E h) ∧
    Tendsto (fun n ↦ r n * (Surface.excess (Cooling.occupation e μ (T n)) (A n (θ n)) -
      Surface.average (Cooling.occupation e μ (T n)) (A n))) atTop
      (𝓝 (∑' h, weight (coeff (filled (Cooling.seaSet e μ))) h * E h)) := by
  let a₀ := filled (Cooling.seaSet e μ)
  let w := weight (coeff a₀)
  have ha₀ : Occupation a₀ := sea (Cooling.sea_meas me μ)
  have hw (h : d → ℤ) : 0 ≤ w h := Complex.normSq_nonneg _
  have ws : Summable w := (parseval ha₀).summable
  have hsign (h : d → ℤ) : 0 ≤ E h := directional_nonneg S (fun n ↦ A n (θ n)) r hr h bound (ray h) (count h)
  have hlim (h : d → ℤ) : Tendsto (fun n ↦ crossingDefect (S n) (A n (θ n)) (r n) h)
      atTop (𝓝 (E h)) := defect_limit S (fun n ↦ A n (θ n)) r h
        (by simpa using ray h 1 (by decide)) (count h)
  have hE (h : d → ℤ) : |E h| ≤ C := le_of_tendsto (hlim h).abs (Eventually.of_forall (fun n ↦ bound n h))
  have hdom (n : ℕ) (h : d → ℤ) :
      |w h * crossingDefect (S n) (A n (θ n)) (r n) h| ≤ w h * C := by
    rw [abs_mul, abs_of_nonneg (hw h)]
    exact mul_le_mul_of_nonneg_left (bound n h) (hw h)
  refine ⟨hsign, (ws.mul_right C).of_norm_bounded (fun h ↦ ?_), ?_⟩
  · change ‖w h * E h‖ ≤ w h * C
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw h)]
    exact mul_le_mul_of_nonneg_left (hE h) (hw h)
  have hsum := weightedDefect_tendsto (ws.mul_right C) hdom (fun h ↦ (hlim h).const_mul (w h))
  have hsum' : Tendsto (fun n ↦ r n * (Surface.excess a₀ (A n (θ n)) - Surface.average a₀ (A n)))
      atTop (𝓝 (∑' h, w h * E h)) :=
    hsum.congr' (Eventually.of_forall fun n ↦
      (Surface.discrepancy (S n) (m n) (fin n) (A n) (sample n) ha₀ (r n) (θ n)).symm)
  have hreplace := Surface.replace_symbol S m fin A sample (fun n ↦ Cooling.valid me μ (T n))
    ha₀ (Cooling.limit null nonneg cool) r θ bound
  have hfinal := hreplace.add hsum'
  simpa only [sub_add_cancel, zero_add] using hfinal

end Lattice.SamplingDefect
