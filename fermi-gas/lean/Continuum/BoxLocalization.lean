module

public import Continuum.BoxIncrement

/-!
# Localization of the entropy excess with a uniform power saving
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped Classical Pointwise ENNReal NNReal
open Continuum.Band (Window move)
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin tube)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Rectangles (cell box)
open Continuum.WindowSlice (slice crop cut)
open Continuum.BoxAverage (sample reduced localTerm)
open Continuum.WidthOperator (Valid applyAll)
open Continuum.WidthChange (second Curvature)
open Function (update)
open Continuum.BoxEstimator (estimate probe)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.MixedSlice (remainder density)
namespace Continuum.BoxLocalization

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w v : ι → ℝ}

variable {L η : ℝ} {n : ℕ}

theorem telescope {f : ℝ → ℝ} {a K : ℝ} (j : Tendsto f atTop (𝓝 a)) (p : 0 < η)
    (l : 0 < L) (u : 0 < t) (i : 1 ≤ L*t)
    (h : ∀ {t : ℝ}, 0 < t → 1 ≤ L*t → |f (2*t)-f t| ≤ K*(L*t)^(-η)) :
    |f t-a| ≤ (K/(1-2^(-η)))*(L*t)^(-η) := by
  let z (m : ℕ) := (2:ℝ)^m*t
  have b : (2:ℝ)^(-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos p)
  have q : Tendsto z atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).atTop_mul_const u
  have w (m : ℕ) : dist (f (z m)) (f (z (m+1))) ≤
      K*(L*t)^(-η) * ((2:ℝ)^(-η))^m := by
    have g : z (m+1) = 2*z m := by unfold z;rw [pow_succ];ring
    have e : 0 < z m := by unfold z;positivity
    have y : L*z m = L*t*2^m := by unfold z;ring
    have v : 1 ≤ L*z m := by
      rw [y]
      exact one_le_mul_of_one_le_of_one_le i (one_le_pow₀ (by norm_num))
    rw [dist_comm,Real.dist_eq,g]
    refine (h e v).trans_eq ?_
    rw [y,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num),
      mul_comm (m:ℝ),Real.rpow_mul_natCast (by norm_num),mul_assoc]
  have r := dist_le_of_le_geometric_of_tendsto₀ _ _ b w (j.comp q)
  have e : z 0 = t := by simp [z]
  rw [e,Real.dist_eq] at r
  exact r.trans_eq (by ring)

theorem uniform (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {t L : ℝ}, 0 < t → 0 < L → 1 ≤ L*t →
      |estimate b α D (scale Γ L) t - value α D (scale Γ L)| ≤
        K * L^n * (L*t)^(-η) := by
  obtain ⟨η,K,a,k,g⟩ := BoxIncrement.bound b p s h d
  have c : (2:ℝ)^(-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos a)
  obtain ⟨M,v⟩ := TubeVariation.smooth s
  refine ⟨η,K/(1-2^(-η)),a,div_nonneg k (sub_nonneg.mpr c.le),?_⟩
  intro t L u l i
  have z := telescope (BoxEstimator.limit b α D (scale Γ L) p v) a l u i
    (K := K*L^n) (fun x y => g x y)
  exact z.trans_eq (by ring)

/-- The only terms at resolution r depend on a fixed window, the center z,
and the part of the spatial set visible at scale t = r / L. -/
def response (α : ℝ) (Γ X : Window E) (r : ℝ) (U : Set E) (h : MeasurableSet U) :=
  value α (cut X h) (scale Γ r) - U.indicator (fun _ => value α X (scale Γ r)) 0

def layer (α : ℝ) (D Γ X : Window E) (r t : ℝ) (z : E) :=
  response α Γ X r (GraphTube.pull D.region z t) (D.measurable.preimage (by fun_prop))

def model (α : ℝ) (D Γ : Window E) (n : ℕ) (r t : ℝ) :=
  applyAll (fun w => (∫ z, layer α D Γ (box b w) r t z) / t) / r^n

theorem layer_eq (D Γ X : Window E) (z : E) (L t : ℝ) :
    layer α D Γ X (L*t) t z = localTerm α D (scale Γ L) X t z := by
  have k : scale (scale Γ L) t = scale Γ (L*t) := by
    apply Rectangles.ext
    intro v
    change v ∈ t • L • Γ.region ↔ v ∈ (L*t) • Γ.region
    rw [smul_smul,mul_comm]
  unfold layer response localTerm
  rw [k]
  simp [indicator,GraphTube.pull,slice]

theorem equality (p : 0 < α) (v : Variation D A)
    (d : Module.finrank ℝ E = n+1) (Γ : Window E) (L : ℝ) (u : 0 < t) :
    model b α D Γ n (L*t) t = estimate b α D (scale Γ L) t / L^n := by
  simp_rw [model,layer_eq,BoxAverage.integral α D (scale Γ L) _ p u v]
  rw [estimate,applyAll,applyAll,← BoxEstimator.card b,d]
  unfold BoxEstimator.probe
  simp_rw [div_eq_inv_mul,WidthOperator.factor]
  rw [mul_pow,pow_succ t]
  simp only [mul_inv_rev]
  ring

theorem approximation (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {L r : ℝ}, 0 < L → 1 ≤ r →
      |value α D (scale Γ L) / L^n - model b α D Γ n r (r/L)| ≤ K * r^(-η) := by
  obtain ⟨η,K,a,k,g⟩ := uniform b p s h d
  obtain ⟨M,v⟩ := TubeVariation.smooth s
  refine ⟨η,K,a,k,?_⟩
  intro L r l i
  have q := zero_lt_one.trans_le i
  have u : 0 < r/L := by positivity
  have e : L*(r/L) = r := mul_div_cancel₀ _ l.ne'
  have w := equality b p v d Γ L u
  rw [e] at w
  have c := g u l (by rwa [e])
  rw [e] at c
  rw [w,← sub_div,abs_div,abs_of_pos (by positivity : 0 < L^n),abs_sub_comm,
    div_le_iff₀ (by positivity : 0 < L^n)]
  exact c.trans_eq (by ring)

end Continuum.BoxLocalization
