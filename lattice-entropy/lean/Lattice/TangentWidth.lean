module

public import Lattice.RootCompact
public import Continuum.Directions

/-!
# Directional widths and surface mass on a tangent hyperplane
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Continuum.Directions (Sphere width)
open scoped RealInnerProductSpace
namespace Lattice.TangentWidth

def gap (x y : ℝ) := |x+y| + |x-y| - |x+x|

theorem cap (x y : ℝ) : ‖gap x y‖ ≤ 2*|y| := by
  rw [Real.norm_eq_abs,gap,abs_le]
  have s := abs_add_le (x+y) (x-y)
  rw [show x+y+(x-y) = x+x by ring] at s
  have t : |x+x| = 2*|x| := by rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · linarith [abs_nonneg y]
  · linarith [abs_add_le x y,abs_sub x y]

theorem flat {x : ℝ} (a : x ≠ 0) (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, gap (n*x) y = 0 := by
  have p := abs_pos.mpr a
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (|y| / |x|)] with n hn
  have t : |y| < |(n:ℝ)*x| := by
    rw [abs_mul,abs_of_nonneg (a := (n:ℝ)) (Nat.cast_nonneg n)]
    exact (div_lt_iff₀ p).mp hn
  unfold gap
  rcases le_total 0 ((n:ℝ)*x) with s|s
  · rw [abs_of_nonneg s] at t
    rw [abs_of_nonneg (by linarith [neg_le_abs y]),abs_of_nonneg (by linarith [le_abs_self y]),
      abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos s] at t
    rw [abs_of_nonpos (by linarith [le_abs_self y]),abs_of_nonpos (by linarith [neg_le_abs y]),
      abs_of_nonpos (by linarith)]
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {σ : Measure (Sphere E)} [IsFiniteMeasure σ]

def NoTie (σ : Measure (Sphere E)) (h : E) :=
  ∀ᵐ u : Sphere E ∂σ, ⟪(u:E),h⟫ ≠ 0

def excess (σ : Measure (Sphere E)) (v w : E) :=
  width σ v + width σ w - width σ (v+w)

theorem integral_form (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (x y : E) :
    excess σ (x+y) (x-y) = ∫ u : Sphere E, gap ⟪(u:E),x⟫ ⟪(u:E),y⟫ ∂σ := by
  rw [excess,width,width,width,← integral_add' (Continuum.Directions.finite_width _ _)
    (Continuum.Directions.finite_width _ _),← integral_sub
    (Integrable.add (Continuum.Directions.finite_width _ _) (Continuum.Directions.finite_width _ _))
    (Continuum.Directions.finite_width _ _)]
  apply integral_congr_ae
  filter_upwards with u
  rw [show x+y+(x-y)=x+x by abel]
  simp only [gap,Pi.add_apply,inner_add_right,inner_sub_right]

theorem zero {h : E} (good : NoTie σ h) (v : E) :
    Tendsto (fun n : ℕ => excess σ ((n:ℝ) • h + v) ((n:ℝ) • h - v))
      atTop (𝓝 0) := by
  have a : Tendsto
      (fun n : ℕ => ∫ u : Sphere E, gap ((n:ℝ)*⟪(u:E),h⟫) ⟪(u:E),v⟫ ∂σ)
      atTop (𝓝 (∫ _ : Sphere E, (0:ℝ) ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => 2*|⟪(u:E),v⟫|)
      (fun n => Continuous.aestronglyMeasurable ?_)
      ((Continuum.Directions.finite_width σ v).const_mul 2)
      (fun _ => Eventually.of_forall fun _ => cap _ _) ?_
    · unfold gap
      fun_prop
    · filter_upwards [show ∀ᵐ u : Sphere E ∂σ, ⟪(u:E),h⟫ ≠ 0 from good] with u hu
      exact tendsto_nhds_of_eventually_eq (flat hu _)
  rw [integral_zero] at a
  simpa only [integral_form,real_inner_smul_right] using a

#print axioms zero

end Lattice.TangentWidth
