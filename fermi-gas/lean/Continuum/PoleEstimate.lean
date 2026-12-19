module

public import Continuum.ImageDomain

/-!
# Finite transverse probes for the concentration of an even integrand
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere width)
open Continuum.GraphArea (area)
open Continuum.ProjectedArea (half)
open Continuum.TwoFaces (flip)
open Continuum.LinearChange (image dual)
open Continuum.ExcessLimit (coefficient)
open Continuum.PlanarDensity (Represents)
open Continuum.Dilation (leave loss)
namespace Continuum.PoleEstimate

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {φ : Sphere E → ℝ} {u v : Sphere E} {ε : ℝ}

abbrev Tangent (u : Sphere E) := {y : E // ⟪(u:E),y⟫_ℝ = 0}

def test (x : E) (z : Sphere E) := |⟪(z:E),x⟫_ℝ|

theorem regular (x : E) : Continuous (test x) := by unfold test;fun_prop

theorem diagonal (u : Sphere E) : test (u:E) u = 1 := by
  simp [test]

theorem separate (a : v ≠ u) (b : v ≠ flip u) :
    ∃ y : Tangent u, ⟪(v:E),(y:E)⟫_ℝ ≠ 0 := by
  let c := ⟪(u:E),(v:E)⟫_ℝ
  let y := (v:E)-c • (u:E)
  have j : ⟪(u:E),y⟫_ℝ = 0 := by
    simp [y,inner_sub_right,real_inner_smul_right,c]
  refine ⟨⟨y,j⟩,?_⟩
  intro h
  have k : ⟪y,y⟫_ℝ = 0 := by
    change ⟪(v:E)-c • (u:E),y⟫_ℝ = 0
    rw [inner_sub_left,real_inner_smul_left,j,mul_zero,sub_zero]
    exact h
  have e : (v:E) = c • (u:E) := sub_eq_zero.mp (inner_self_eq_zero.mp k)
  have l : |c| = 1 := by
    have w := congrArg norm e
    rw [Directions.unit,norm_smul,Directions.unit,mul_one,Real.norm_eq_abs] at w
    exact w.symm
  rcases eq_or_eq_neg_of_abs_eq l with g|g
  · rw [g,one_smul] at e
    exact a (Subtype.ext e)
  rw [g,neg_one_smul] at e
  exact b (Subtype.ext e)

theorem single (even : ∀ v, φ (flip v) = φ v) (p : 0 < ε)
    (u v : Sphere E) :
    ∃ y : Tangent u, |φ v - φ u * test (u:E) v| <
      ε * test (u:E) v + test (y:E) v := by
  by_cases a : v = u
  · subst v
    exact ⟨⟨0,by simp⟩,by simp [diagonal,show test (0:E) u = 0 by simp [test],p]⟩
  by_cases b : v = flip u
  · subst v
    have e : test (u:E) (flip u) = 1 := by
      change |⟪-(u:E),(u:E)⟫_ℝ| = 1
      rw [inner_neg_left,abs_neg]
      exact diagonal u
    exact ⟨⟨0,by simp⟩,by simp [e,even,show test (0:E) (flip u) = 0 by simp [test],p]⟩
  obtain ⟨y,h⟩ := separate a b
  let m := |φ v - φ u * test (u:E) v|
  let c := (m+1)/⟪(v:E),(y:E)⟫_ℝ
  refine ⟨⟨c • (y:E),by rw [real_inner_smul_right,y.property,mul_zero]⟩,?_⟩
  have w : test (c • (y:E)) v = |m+1| := by
    rw [test,real_inner_smul_right,show c * ⟪(v:E),(y:E)⟫_ℝ = m+1 from div_mul_cancel₀ _ h]
  have e : 0 ≤ ε * test (u:E) v := mul_nonneg p.le (abs_nonneg _)
  exact (lt_add_one m).trans_le ((le_abs_self _).trans
    (w.ge.trans (le_add_of_nonneg_left e)))

variable [FiniteDimensional ℝ E]

theorem cover (h : Continuous φ) (e : ∀ v, φ (flip v) = φ v) (p : 0 < ε)
    (u : Sphere E) :
    ∃ J : Finset (Tangent u), ∀ v : Sphere E, |φ v - φ u * test (u:E) v| ≤
      ε * test (u:E) v + ∑ y ∈ J, test (y:E) v := by
  let U (y : Tangent u) := {v : Sphere E | |φ v - φ u * test (u:E) v| <
    ε * test (u:E) v + test (y:E) v}
  have o (y) : IsOpen (U y) :=
    isOpen_lt (h.sub (continuous_const.mul (regular _))).abs
      ((continuous_const.mul (regular _)).add (regular _))
  have c : (univ : Set (Sphere E)) ⊆ ⋃ y, U y :=
    fun v _ => mem_iUnion.mpr (single e p u v)
  obtain ⟨J,j⟩ := isCompact_univ.elim_finite_subcover U o c
  refine ⟨J,fun v => ?_⟩
  obtain ⟨y,k,z⟩ := mem_iUnion₂.mp (j (mem_univ v))
  exact le_trans (le_of_lt z) (add_le_add (le_refl _)
    (Finset.single_le_sum (f := fun y : Tangent u => test (y:E) v)
      (fun _ _ => abs_nonneg _) k))

variable [MeasurableSpace E] [BorelSpace E]

theorem integral (h : Continuous φ) (e : ∀ v, φ (flip v) = φ v) (p : 0 < ε)
    (u : Sphere E) :
    ∃ J : Finset (Tangent u), ∀ (μ : Measure (Sphere E)) [IsFiniteMeasure μ],
      |(∫ v, φ v ∂μ) - φ u * width μ (u:E)| ≤
        ε * width μ (u:E) + ∑ y ∈ J, width μ (y:E) := by
  obtain ⟨J,j⟩ := cover h e p u
  refine ⟨J,?_⟩
  intro μ _
  have a (x : E) : Integrable (test x) μ := WidthIntegral.integrable μ (regular x)
  have b : Integrable (fun v => φ v - φ u * test (u:E) v) μ :=
    (WidthIntegral.integrable μ h).sub ((a _).const_mul _)
  have c : Integrable (fun v => ∑ y ∈ J, test (y:E) v) μ :=
    integrable_finsetSum _ (fun y _ => a (y:E))
  have w := abs_integral_le_integral_abs.trans
    (integral_mono b.abs (((a (u:E)).const_mul ε).add c) j)
  simp only [Pi.add_apply,integral_sub (WidthIntegral.integrable μ h) ((a _).const_mul _),
    integral_add ((a (u:E)).const_mul ε) c,
    integral_finsetSum J (f := fun y : Tangent u => test (y:E)) (fun y _ => a (y:E)),
    integral_const_mul] at w
  exact w

end Continuum.PoleEstimate
