module

public import Continuum.GraphLayer

/-!
# Exact normal-coordinate formula for a weighted boundary layer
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
namespace Continuum.LocalFibres

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

def portion (P : Patch U) (f F : E → ℝ) (t : ℝ) (y : E) :=
  fibres P.G (fun z => f z * F z) y / t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bound (h : Good P f) (y : E) : ‖f y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (h.range y).1]
  exact (h.range y).2

theorem product (v : Layer U R t M F) (h : Good P f) : Integrable (fun z => f z * F z) :=
  v.int.bdd_mul (GraphWeights.cont h).aestronglyMeasurable (ae_of_all _ (bound h))

theorem integral (v : Layer U R t M F) (h : Good P f) (p : t*width P R ≤ P.r) :
    Integrable (portion P f F t) ∧
    (∫ y in base P, portion P f F t y) = (∫ z, f z * F z)/t := by
  obtain ⟨a,b⟩ := HeightIntegral.along P.G ((GraphWeights.cont h).measurable.mul v.measured)
    (product v h)
  refine ⟨a.div_const t,?_⟩
  exact portion_formula.trans (congrArg (fun r : ℝ => r / t) b)
where
  portion_formula : (∫ y in base P, portion P f F t y) =
      (∫ y, fibres P.G (fun z => f z * F z) y)/t := by
    rw [← integral_div]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y i
    have w : fibres P.G (fun z => f z * F z) y = 0 := by
      by_contra j
      exact i (GraphLayer.support v h p j)
    rw [portion,w,zero_div]

theorem along (u : 0 < t) (v : Layer U R t M F) (h : Good P f)
    (p : t*width P R ≤ P.r) (j : y ∈ base P) :
    portion P f F t y =
      ∫ s in segment P R, f (line P t y s) * F (line P t y s) := by
  let q := fun s : ℝ => f (foot P.G y+s • P.G.e)*F (foot P.G y+s • P.G.e)
  have e := volume.integral_comp_smul_of_nonneg q t (hR := u.le)
  rw [Module.finrank_self,pow_one,smul_eq_mul,inv_mul_eq_div] at e
  rw [portion,fibres,indicator_of_mem j.1,
    setIntegral_eq_integral_of_forall_compl_eq_zero (GraphLayer.cutoff u v h p y)]
  exact e.symm

theorem line_int (v : Layer U R t M F) (P : Patch U) (y : E) :
    IntegrableOn (fun s => F (line P t y s)) (segment P R) := by
  have k : Continuous (line P t y) := by unfold line;fun_prop
  apply IntegrableOn.of_bound (measure_Icc_lt_top) (v.measured.comp k.measurable).aestronglyMeasurable M
  exact ae_of_all _ fun s => by rw [Real.norm_eq_abs];exact v.bound _

theorem freeze (u : 0 < t) (v : Layer U R t M F) (h : Good P f)
    (p : t*width P R ≤ P.r) (j : y ∈ base P)
    {N : ℝ≥0} (l : LipschitzWith N f) (r : 0 < R) :
    |portion P f F t y - f (foot P.G y)*(∫ s in segment P R, F (line P t y s))| ≤
      2*(N:ℝ)*(width P R)^2*(t*M) := by
  have q := line_int v P y
  have k : IntegrableOn (fun s => f (line P t y s) * F (line P t y s)) (segment P R) :=
    Integrable.bdd_mul q ((GraphWeights.cont h).comp
      (show Continuous (line P t y) by unfold line;fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun _ => bound h _)
  rw [along u v h p j,← integral_const_mul,← integral_sub k (q.const_mul _),← Real.norm_eq_abs]
  have a (s : ℝ) (w : s ∈ segment P R) :
      ‖f (line P t y s)*F (line P t y s)-f (foot P.G y)*F (line P t y s)‖ ≤
        (N:ℝ)*(t*width P R)*M := by
    rw [← sub_mul,norm_mul,← dist_eq_norm,Real.norm_eq_abs]
    refine mul_le_mul ((l.dist_le_mul _ _).trans ?_) (v.bound _) (abs_nonneg _) ?_
    · rw [line,dist_eq_norm,add_sub_cancel_left,norm_smul,P.G.unit,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos u]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_le.mpr w) u.le) N.coe_nonneg
    unfold width
    positivity
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top a).trans_eq ?_
  have w : 0 ≤ width P R := mul_nonneg P.K.coe_nonneg r.le
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

def Fits (P : Patch U) (R t : ℝ) (F : E → ℝ) (φ : Sphere E → ℝ) (B : ℝ) :=
  ∀ y ∈ base P, |(∫ s in segment P R, F (line P t y s)) -
    jac P (foot P.G y)*φ (direction P y)| ≤ B

theorem comparison (u : 0 < t) (v : Layer U R t M F) (h : Good P f)
    (p : t*width P R ≤ P.r) (j : y ∈ base P) {N : ℝ≥0}
    (l : LipschitzWith N f) (r : 0 < R)
    (e : Fits P R t F φ A) :
    |portion P f F t y - weight P f y * φ (direction P y)| ≤
      2*(N:ℝ)*(width P R)^2*(t*M) + A := by
  refine (abs_sub_le _ _ _).trans (add_le_add (freeze u v h p j l r) ?_)
  rw [weight,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (h.range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.range _).2).trans (e y j)

end Continuum.LocalFibres
