module

public import Continuum.PoleEstimate

/-!
# Recovering a directional density by degenerating the dual linear map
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
open Continuum.PoleEstimate (Tangent)
namespace Continuum.RankOneLimit

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Window E} {α : ℝ} {n : ℕ}
variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
variable {φ ψ : Sphere E → ℝ} {u v : Sphere E} {x y : E} {r t c ε : ℝ}

variable (a : Partition S)

def response (α : ℝ) (D Γ : Window E) (n : ℕ) (L : E ≃ₗ[ℝ] E) :=
  coefficient α (image L D) Γ n / |LinearMap.det L.toLinearMap|

theorem control (s : Smooth D.region) (b : Represents α Γ n φ) (p : 0 < ε)
    (u : Sphere E) :
    ∃ J : Finset (Tangent u), ∀ L : E ≃ₗ[ℝ] E,
      |response α D Γ n L - φ u * width (half a) (L.symm u)| ≤
      ε * width (half a) (L.symm u) + ∑ y ∈ J, width (half a) (L.symm y) := by
  obtain ⟨J,g⟩ := PoleEstimate.integral b.continuous b.even p u
  refine ⟨J,fun L => ?_⟩
  have h := ImageDomain.smooth L s
  obtain ⟨V,⟨w⟩⟩ := GraphVariance.chart h
  have j := g (half w)
  have m := abs_pos.mpr (LinearChange.nonsingular L)
  have l := div_le_div_of_nonneg_right j m.le
  rw [← b.formula w h,← abs_of_pos m,← abs_div,abs_abs,sub_div,add_div,Finset.sum_div,mul_div_assoc,mul_div_assoc ε] at l
  simp_rw [ImageDomain.projection L a w s,mul_div_cancel_left₀ _ m.ne'] at l
  exact l

theorem threshold (x : ℝ) (p : 0 < ε) : ∃ r : ℝ, 0 < r ∧ r*x < ε := by
  have v : 0 < |x|+1 := by positivity
  refine ⟨ε/(|x|+1),by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ v]
  exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (lt_add_one _)) p

theorem limit (s : Smooth D.region) (b : Represents α Γ n φ)
    (u v : Sphere E) (L : ℝ → E ≃ₗ[ℝ] E)
    (l : ∀ x : E, Tendsto (fun t => (L t).symm x) (𝓝[>] (0:ℝ))
      (𝓝 (⟪(u:E),x⟫_ℝ • (v:E)))) :
    Tendsto (fun t => response α D Γ n (L t)) (𝓝[>] (0:ℝ))
      (𝓝 (φ u * width (half a) (v:E))) := by
  have j (x : E) := ((Directions.width_continuous (half a)).tendsto _).comp (l x)
  have g : Tendsto (fun t => width (half a) ((L t).symm u)) (𝓝[>] (0:ℝ))
      (𝓝 (width (half a) (v:E))) := by simpa [Function.comp_def] using j (u:E)
  apply Metric.tendsto_nhds.mpr
  intro δ k
  obtain ⟨r,p,y⟩ := threshold (width (half a) (v:E)) k
  obtain ⟨J,w⟩ := control a s b p u
  have o : Tendsto (fun t => ∑ z ∈ J, width (half a) ((L t).symm z)) (𝓝[>] (0:ℝ))
      (𝓝 0) := by
    have i (z : Tangent u) : Tendsto (fun t => width (half a) ((L t).symm z)) (𝓝[>] (0:ℝ))
        (𝓝 0) := by
      have e := j (z:E)
      rw [z.property,zero_smul,show width (half a) 0 = 0 by simp [width]] at e
      exact e
    simpa using tendsto_finsetSum J (fun z _ => i z)
  have f := ((g.const_mul r).add o).add ((g.const_mul (φ u)).sub_const
    (φ u * width (half a) (v:E))).abs
  rw [sub_self,abs_zero,add_zero,add_zero] at f
  filter_upwards [f.eventually (gt_mem_nhds y)] with t z
  rw [Real.dist_eq]
  exact ((abs_sub_le _ (φ u * width (half a) ((L t).symm u)) _).trans
    (add_le_add (w _) le_rfl)).trans_lt z

end Continuum.RankOneLimit
