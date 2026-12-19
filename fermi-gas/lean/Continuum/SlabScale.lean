module

public import Continuum.SlabIncrement

/-!
# Uniform dyadic bounds with one fixed physical width
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin)
open Continuum.Band (Window move)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.WindowVariation (Variation)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthOperator (Valid applyAll slope delta)
open Continuum.WidthChange (Curvature second)
open Continuum.AxisSection (axis sectionValue)
open Continuum.NormalMix (energy)
open Continuum.FaceScale (density)
open Continuum.SlabIncrement (sample)
namespace Continuum.SlabScale

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X Y Z Γ W : Window E} {n : ℕ} {α η K R M r s t a L : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w : ι → ℝ} {i : ι} {u : Sphere E}

omit [Fintype ι] in
theorem linear {F : (ι → ℝ) → ℝ} (h : Curvature F M) (i : ι)
    (u : 0 ≤ a) (v : a ≤ 1) :
    Curvature (fun w => w i * F (update w i a)) (4*M) := by
  have m := h.1
  refine ⟨by positivity,?_⟩
  intro w k j x l r
  by_cases e : i = j
  · subst j
    simp only [second,update_self,update_idem]
    rw [show (x+2)*F (update w i a)+x*F (update w i a)-
      ((x+1)*F (update w i a)+(x+1)*F (update w i a)) = 0 by ring,abs_zero]
    positivity
  have d : second (fun w => w i * F (update w i a)) w j x =
      w i * second F (update w i a) j x := by
    simp only [second,update_of_ne e,update_comm (Ne.symm e)]
    ring
  rw [d,abs_mul,abs_of_nonneg (k i).1]
  exact mul_le_mul (k i).2 (h.2 _ (WidthOperator.change k i ⟨u,by linarith⟩) j x l r)
    (abs_nonneg _) (by norm_num)

theorem curvature (e : NormalMix.estimate b α Γ M) (m : 0 ≤ M) (i : ι)
    (u : 0 ≤ a) (v : a ≤ 1) :
    Curvature (sample b α Γ i a) (5*M) := by
  have h := NormalMix.curvature b e m
  refine ⟨by positivity,?_⟩
  intro w k j x l r
  have d : second (sample b α Γ i a) w j x =
      second (fun w => w i * energy b α Γ (update w i a)) w j x -
      a * second (energy b α Γ) w j x := by
    simp only [second,sample,energy,sectionValue]
    ring
  rw [d]
  refine (abs_sub _ _).trans ((add_le_add ((linear h i u v).2 w k j x l r) ?_).trans_eq
    (show 4*M+M = 5*M by ring))
  rw [abs_mul,abs_of_nonneg u]
  exact (mul_le_mul v (h.2 w k j x l r) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem double (p : 0 < α) (Γ : Window E) (r : ℝ) (w : ι → ℝ) :
    energy b α (scale Γ r) ((2:ℝ) • w) = energy b α (scale Γ (2*r)) w := by
  have j : scale (scale Γ r) 2 = scale Γ (2*r) := by
    apply Rectangles.ext
    intro x
    change x ∈ (2:ℝ) • r • Γ.region ↔ x ∈ (2*r) • Γ.region
    rw [smul_smul]
  rw [energy,← Rectangles.scale_box b w (by norm_num : (0:ℝ)<2),
    ScalarChange.dilation (by norm_num) p,j]
  rfl

theorem rescale (p : 0 < α) (Γ : Window E) (r L : ℝ) (i : ι) (w : ι → ℝ) :
    sample b α (scale Γ r) i (L/r) ((2:ℝ) • w) =
      2 * sample b α (scale Γ (2*r)) i (L/(2*r)) w := by
  have j : update ((2:ℝ) • w) i (L/r) = (2:ℝ) • update w i (L/(2*r)) := by
    ext z
    by_cases e : z = i
    · simp only [e,update_self,Pi.smul_apply,smul_eq_mul]
      rw [mul_comm (2:ℝ) r,div_mul_eq_div_div,mul_div_cancel₀ _ (by norm_num)]
    simp [e]
  change ((2:ℝ) • w) i * energy b α (scale Γ r) (update ((2:ℝ) • w) i (L/r)) -
    L/r * energy b α (scale Γ r) ((2:ℝ) • w) =
    2*(w i * energy b α (scale Γ (2*r)) (update w i (L/(2*r))) -
      L/(2*r)*energy b α (scale Γ (2*r)) w)
  rw [j,double b p,double b p,Pi.smul_apply,smul_eq_mul,mul_comm (2:ℝ) r,div_mul_eq_div_div]
  ring

def slabValue (α : ℝ) (Γ : Window E) (n : ℕ) (i : ι) (L r : ℝ) :=
  applyAll (sample b α (scale Γ r) i (L/r)) / r^n

theorem step (p : 0 < α) (Γ : Window E) (i : ι)
    (d : Module.finrank ℝ E = n+1) (m : 0 ≤ M) (q : 0 < r)
    (l : 0 ≤ L) (k : L ≤ r) (e : NormalMix.estimate b α (scale Γ r) M) :
    |slabValue b α Γ n i L (2*r) - slabValue b α Γ n i L r| ≤
      4^Fintype.card ι * (5*M) / r^n := by
  have g := WidthChange.simultaneous
    (curvature b e m i (div_nonneg l q.le) ((div_le_one q).mpr k))
  simp_rw [rescale b p] at g
  unfold applyAll at g
  rw [WidthOperator.factor,← BoxEstimator.card b,d,pow_succ,
    mul_comm ((2:ℝ)^n),mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)] at g
  rw [slabValue,slabValue,mul_pow,div_mul_eq_div_div,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < r^n),← BoxEstimator.card b,d]
  exact div_le_div_of_nonneg_right g (by positivity)

end Continuum.SlabScale
