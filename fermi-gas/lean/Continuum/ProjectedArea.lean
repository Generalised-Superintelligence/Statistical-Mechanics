module

public import Continuum.ShiftLayer

/-!
# Uniform quadratic expansion of the translation deficit
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.GraphAtlas (Atlas)
open Continuum.GraphTaylor (normal)
open Continuum.HeightIntegral (strip fibres)
open Continuum.GraphTube (tube Thin)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.GraphWeights (Good Partition)
open Continuum.SurfacePatch (base direction jac weight)
open Continuum.GraphLayer (Layer width segment line)
open Continuum.LocalFibres (Fits portion)
open Continuum.GraphArea (area)
open Continuum.Dilation (leave loss)
open Continuum.Band (finite)
open Continuum.ShiftLayer (flux)
open Continuum.SpectralBody (angular deficit_eq)
open Continuum.Directions (Models)
namespace Continuum.ProjectedArea

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {S : Finset (Patch D.region)} (a : Partition S)

def half (a : Partition S) := (2:ℝ≥0∞)⁻¹ • area a

instance half_finite (a : Partition S) : IsFiniteMeasure (half a) := by
  refine ⟨?_⟩
  rw [half,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by norm_num)) (measure_lt_top _ _)

theorem even (D : Window E) (v : E) :
    loss volume D.region (-v) = loss volume D.region v := by
  rw [← deficit_eq D.measurable (finite D),← deficit_eq D.measurable (finite D)]
  simp only [Cosine.deficit,Cosine.cost,inner_neg_right,Real.cos_neg]

theorem average (v : E) :
    Directions.width (half a) v =
      ((∫ u, flux v u ∂area a) + (∫ u, flux (-v) u ∂area a))/2 := by
  have k (x : E) : Integrable (flux x) (area a) :=
    (ShiftLayer.continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (fun u : Sphere E => |⟪(u:E),v⟫_ℝ|) = fun u => flux v u + flux (-v) u := by
    ext u
    simp only [flux,inner_neg_right]
    rcases le_total 0 ⟪(u:E),v⟫_ℝ with h|h
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
  rw [Directions.width,half,integral_smul_measure,e,integral_add (k _) (k _),smul_eq_mul]
  norm_num
  ring

theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v : E, ‖v‖ ≤ 1 →
      |loss volume D.region (t • v) / t - Directions.width (half a) v| ≤ C*t := by
  obtain ⟨C,k,g⟩ := ShiftLayer.asymptotic a
  refine ⟨C,k,?_⟩
  filter_upwards [g] with t h
  intro v w
  have i := h v w
  have j := h (-v) (by rwa [norm_neg])
  rw [smul_neg,even] at j
  rw [average]
  rw [abs_le] at i j ⊢
  constructor <;> linarith

theorem linear (h : WindowVariation.Variation D K) (x : E) :
    loss volume D.region x ≤ K*‖x‖ := by
  have k := h x
  rw [TubeVariation.identity] at k
  refine (measureReal_mono ?_ ?_).trans k
  · intro y i
    exact mem_symmDiff.mpr (Or.inl ⟨i.1,fun j => i.2 (by
      change x+y ∈ D.region
      rw [add_comm]
      exact j)⟩)
  apply measure_ne_top_of_subset symmDiff_subset_union
  apply (measure_union_lt_top (finite D) _).ne
  rw [measure_preimage_add_right]
  exact finite D

theorem shift (h : WindowVariation.Variation D K) (x y : E) :
    |loss volume D.region (x+y)-loss volume D.region x| ≤ K*‖y‖ := by
  have d := ConvexSpectrum.subadditive (finite D) (x+y) (-y)
  rw [add_neg_cancel_right,even] at d
  have b := linear h y
  have f := ConvexSpectrum.subadditive (finite D) x y
  rw [abs_le]
  constructor <;> linarith

theorem quadratic (h : WindowVariation.Variation D K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |loss volume D.region x - Directions.width (half a) x| ≤
      C*‖x‖^2 := by
  obtain ⟨C,c,b⟩ := uniform a
  obtain ⟨r,p,g⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp b
  change 0 < r at p
  let B := |K|+(half a).real univ
  have k : 0 ≤ B := add_nonneg (abs_nonneg _) measureReal_nonneg
  refine ⟨max C (B/r),c.trans (le_max_left _ _),?_⟩
  intro x
  by_cases z : x = 0
  · simp [z,loss,leave,Directions.width]
  have i := norm_pos_iff.mpr z
  rcases lt_or_ge ‖x‖ r with l|l
  · let u := ‖x‖⁻¹ • x
    have e : ‖x‖ • u = x := smul_inv_smul₀ i.ne' _
    have q := g (show ‖x‖ ∈ Ioo 0 r from ⟨i,l⟩) u (ConvexSpectrum.unit x z)
    have y := Directions.scale (half a) u i.le
    rw [e] at q y
    rw [div_sub' i.ne',abs_div] at q
    rw [y]
    rw [abs_of_pos i,div_le_iff₀ i] at q
    exact q.trans (by rw [pow_two,← mul_assoc];gcongr;exact le_max_left _ _)
  have a' : |Directions.width (half a) x| ≤ ‖x‖*(half a).real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_abs];exact Directions.projection u x)
  have e := (abs_sub _ _).trans (add_le_add
    ((abs_of_nonneg (show 0 ≤ loss volume D.region x from measureReal_nonneg)).le.trans
      (linear h x)) a')
  refine e.trans ?_
  calc
    _ ≤ B*‖x‖ := by
      unfold B
      rw [add_mul,mul_comm ((half a).real _)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) i.le) le_rfl
    _ ≤ (B/r)*‖x‖^2 := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((div_mul_cancel₀ _ p.ne').symm.le.trans (mul_le_mul_of_nonneg_left l (by positivity))) i.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem models (s : Smooth D.region) :
    ∃ K : ℝ, Models (angular D.region) (half a) K := by
  obtain ⟨M,m⟩ := TubeVariation.smooth s
  obtain ⟨C,c,b⟩ := quadratic a m
  refine ⟨max M C,c.trans (le_max_right _ _),?_,?_⟩
  · intro x y
    rw [deficit_eq D.measurable (finite D),deficit_eq D.measurable (finite D)]
    exact (shift m x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  intro x
  rw [deficit_eq D.measurable (finite D)]
  exact (b x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Continuum.ProjectedArea
