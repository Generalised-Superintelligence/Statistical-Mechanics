module

public import Continuum.BoxAverage

/-!
# The large scale limit of an individual box measurement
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
namespace Continuum.GrowingMask

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem radius (D : Window E) : ∃ R : ℝ, 0 < R ∧ ∀ y ∈ D.region, ‖y‖ ≤ R := by
  obtain ⟨R,k⟩ := (isBounded_iff_subset_closedBall (0:E)).mp D.bounded
  refine ⟨max R 1,lt_max_of_lt_right zero_lt_one,fun y i => ?_⟩
  exact (dist_zero_right y).ge.trans ((mem_closedBall.mp (k i)).trans (le_max_left R 1))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem local_const {S : Set E} {x : E} (h : x ∉ frontier S) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closedBall x r, y ∈ S ↔ x ∈ S := by
  obtain ⟨r,p,w⟩ := Metric.mem_nhds_iff.mp (isClosed_frontier.isOpen_compl.mem_nhds h)
  refine ⟨r/2,by positivity,?_⟩
  have k := mem_closedBall_self (x := x) (show 0 ≤ r/2 by positivity)
  rcases PatchFlatness.boundary x (r/2) S with a|a|⟨z,b,c⟩
  · exact fun y i => iff_of_true (a i) (a k)
  · exact fun y i => iff_of_false (a i) (a k)
  exact (w ((closedBall_subset_ball (show r/2 < r by linarith)) b) c).elim

theorem member (D X : Window E) (x y : E) (h : 0 < t) :
    y ∈ (crop D X (-(t • x)) t).region ↔ y ∈ D.region ∧ t⁻¹ • y+x ∈ X.region := by
  rw [WindowSlice.crop_mem y h,sub_neg_eq_add,smul_add,inv_smul_smul₀ h.ne']

theorem eventual (D Γ : Window E) (p : 0 < α) {x : E} (h : x ∉ frontier X.region) :
    ∀ᶠ t : ℝ in atTop, value α (crop D X (-(t • x)) t) Γ =
      X.region.indicator (fun _ => value α D Γ) x := by
  obtain ⟨r,q,k⟩ := local_const h
  obtain ⟨R,g,b⟩ := radius D
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (R/r)] with t u l
  have z (y : E) (i : y ∈ D.region) : t⁻¹ • y+x ∈ X.region ↔ x ∈ X.region := by
    apply k
    rw [mem_closedBall,dist_add_self_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr u),
      inv_mul_le_iff₀ u]
    exact (b y i).trans ((div_le_iff₀ q).mp l)
  by_cases f : x ∈ X.region
  · have w : crop D X (-(t • x)) t = D := by
      apply Rectangles.ext
      intro y
      rw [member D X _ _ u]
      exact ⟨And.left,fun i => ⟨i,(z y i).mpr f⟩⟩
    rw [w,indicator_of_mem f]
  rw [indicator_of_notMem f]
  apply TraceExcess.void p
  refine eq_empty_iff_forall_notMem.mpr (fun y j => ?_)
  rw [member D X _ _ u] at j
  exact f ((z y j.1).mp j.2)

theorem uniform (D X Γ : Window E) (p : 0 < α) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : E,
      ‖value α (crop D X (-(t • x)) t) Γ‖ ≤ g x := by
  obtain ⟨M,_,b⟩ := TraceModulus.bounded D Γ p
  obtain ⟨R,a,f⟩ := radius D
  obtain ⟨S,c,g⟩ := radius X
  let T := closedBall (0:E) (R+S)
  refine ⟨T.indicator (fun _ => M),(integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne),?_⟩
  intro t u x
  have l := zero_lt_one.trans_le u
  by_cases w : x ∈ T
  · have k := b (X := crop D X (-(t • x)) t) inter_subset_left (r := 1) le_rfl
    have e : scale Γ 1 = Γ := by cases Γ; simp [scale]
    rw [e,one_pow,mul_one] at k
    rwa [Real.norm_eq_abs,indicator_of_mem w]
  rw [indicator_of_notMem w]
  have v : (crop D X (-(t • x)) t).region = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun y i => w ?_)
    rw [member D X x y l] at i
    rw [show T = closedBall (0:E) (R+S) from rfl,mem_closedBall,dist_zero_right]
    calc
      _ = ‖-(t⁻¹ • y)+(t⁻¹ • y+x)‖ := by rw [neg_add_cancel_left]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by
        rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr l)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ u)).trans
          (f y i.1)) (g _ i.2))
  rw [TraceExcess.void p v,norm_zero]

theorem rescale (D X Γ : Window E) (α : ℝ) (p : 0 < t) :
    (∫ x : E, value α (crop D X (-(t • x)) t) Γ) = sample α D Γ X t / t^Module.finrank ℝ E := by
  let f := fun z => value α (crop D X z t) Γ
  have k := volume.integral_comp_smul_of_nonneg (fun z => f (-z)) t (hR := p.le)
  rw [integral_neg_eq_self,smul_eq_mul,inv_mul_eq_div] at k
  exact k

theorem limit (Γ : Window E) (p : 0 < α) (v : Variation D A)
    (m : volume (frontier X.region) = 0) :
    Tendsto (fun t : ℝ => sample α D Γ X t / t^Module.finrank ℝ E) atTop
      (𝓝 (volume.real X.region * value α D Γ)) := by
  obtain ⟨g,i,b⟩ := uniform D X Γ p
  let F (t : ℝ) (x : E) := value α (crop D X (-(t • x)) t) Γ
  have c (t : ℝ) : Continuous (F t) :=
    (SliceContinuity.continuous v p X Γ t).comp (continuous_const.smul continuous_id).neg
  have a : ∀ᵐ x : E, x ∉ frontier X.region := by simpa [ae_iff] using m
  have w := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := F) (f := X.region.indicator (fun _ => value α D Γ)) g
    (Eventually.of_forall fun t => (c t).aestronglyMeasurable)
    ((eventually_ge_atTop (1:ℝ)).mono fun t h => ae_of_all _ (b t h)) i
    (a.mono fun _ h => tendsto_const_nhds.congr' ((eventual D Γ p h).mono fun _ u => u.symm))
  rw [integral_indicator X.measurable,setIntegral_const,smul_eq_mul] at w
  exact w.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun t h => rescale D X Γ α h))

theorem reduced_limit (Γ : Window E) (p : 0 < α) (v : Variation D A)
    (m : volume (frontier X.region) = 0) :
    Tendsto (fun t : ℝ => reduced α D Γ X t / t^Module.finrank ℝ E) atTop
      (𝓝 (volume.real X.region * value α D Γ)) := by
  have g := (limit Γ p v m).sub ((EntropyDensity.remainder X Γ p).const_mul
    (volume.real D.region))
  rw [mul_zero,sub_zero] at g
  exact g.congr' (Eventually.of_forall (fun t => by dsimp only [reduced];ring))

end Continuum.GrowingMask
