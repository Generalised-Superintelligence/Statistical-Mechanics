module

public import Continuum.AreaRigidity

/-!
# The open unit ball as a reference pair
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
open Continuum.RankOnePath (path)
open Continuum.RankOneLimit (response)
open Continuum.CauchyPair (slope)
namespace Continuum.RoundWindow

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {φ : Sphere E → ℝ} {u v : Sphere E} {ε : ℝ}

def radicand (u : Sphere E) (x : E) := 1-‖x‖^2 + ⟪(u:E),x⟫_ℝ^2

theorem vertical (u : Sphere E) (x : E) (s : ℝ) :
    radicand u (x + s • (u:E)) = radicand u x := by
  rw [radicand,radicand,norm_add_sq_real,real_inner_smul_right,real_inner_comm (u:E) x,
    norm_smul,Real.norm_eq_abs,Directions.unit,mul_one,sq_abs,
    inner_add_right,real_inner_smul_right]
  simp
  ring

def chart (u : Sphere E) : Graph E where
  e := (u:E)
  unit := Directions.unit u
  g := fun x => ⟪(u:E),x⟫_ℝ - Real.sqrt (radicand u x)
  continuous := by unfold radicand;fun_prop
  height := by
    intro x s
    rw [vertical,inner_add_right,real_inner_smul_right]
    simp
    ring

theorem differentiable (u : Sphere E) : ContDiffAt ℝ 2 (chart u).g (u:E) := by
  have e : ContDiffAt ℝ 2 (fun y : E => ⟪(u:E),y⟫_ℝ) (u:E) :=
    contDiffAt_const.inner ℝ contDiffAt_id
  have d : ContDiffAt ℝ 2 (radicand u) (u:E) :=
    (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).add (e.pow 2)
  exact e.sub (d.sqrt (by simp [radicand]))

theorem side (u : Sphere E) :
    ∀ᶠ x in 𝓝 (u:E), x ∈ ball (0:E) 1 ↔ (chart u).g x < 0 := by
  have j : Continuous (fun x : E => ⟪(u:E),x⟫_ℝ) := by fun_prop
  filter_upwards [j.continuousAt.eventually (lt_mem_nhds
    (show 0 < ⟪(u:E),(u:E)⟫_ℝ by simp))] with x h
  change 0 < ⟪(u:E),x⟫_ℝ at h
  change x ∈ ball (0:E) 1 ↔ ⟪(u:E),x⟫_ℝ - Real.sqrt (radicand u x) < 0
  rw [mem_ball,dist_zero_right,sub_neg,Real.lt_sqrt h.le,radicand]
  constructor <;> intro k <;> nlinarith [norm_nonneg x]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def reference (E : Type u) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] :
    Window E := ⟨ball 0 1,measurableSet_ball,isBounded_ball⟩

omit [FiniteDimensional ℝ E] in
theorem smooth : Smooth (reference E).region := by
  intro x h
  change x ∈ frontier (ball (0:E) 1) at h
  rw [frontier_ball _ one_ne_zero] at h
  let u : Sphere E := ⟨x,h⟩
  exact ⟨chart u,differentiable u,side u⟩

theorem nonzero [Nontrivial E] {S : Finset (Patch (reference E).region)} (a : Partition S) :
    CauchyPair.slope (half a) (half a) ≠ 0 := by
  have e : (reference E).region.Nonempty := ⟨0,mem_ball_self zero_lt_one⟩
  have j := GraphVariance.positive a a smooth smooth isOpen_ball isOpen_ball e e
  intro k
  rw [VarianceArea.logarithmic,GeometricExpansion.leading,k,mul_zero,mul_zero] at j
  exact lt_irrefl _ j

theorem direction [Nontrivial E] {S : Finset (Patch (reference E).region)} (a : Partition S) :
    ∃ v : Sphere E, width (half a) (v:E) ≠ 0 := by
  by_contra! h
  apply nonzero a
  simp [CauchyPair.slope,h]

def covering (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Finset (Patch (reference E).region) :=
  (GraphVariance.chart (D := reference E) smooth).choose

def atlas (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Partition (covering E) :=
  Classical.choice (GraphVariance.chart (D := reference E) smooth).choose_spec

end Continuum.RoundWindow
