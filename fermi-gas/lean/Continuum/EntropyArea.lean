module

public import Continuum.ExcessLimit

/-!
# Two-term entropy asymptotics with a local representation of the correction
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
open Continuum.WindowSlice (cut slice)
open Continuum.WindowVariation (Variation)
open Continuum.BoxLocalization (layer model)
open Continuum.Band (finite)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.FlatSlice (profile)
open Continuum.WidthOperator (applyAll Valid slope delta)
open Continuum.TangentBound (rate)
open Continuum.SurfaceModel (flat)
open Continuum.TwoScaleLimit (Approx)
open Continuum.ProjectedArea (half)
open Continuum.TraceExcess (weight)
open Continuum.VarianceResolvent (variance)
open Continuum.VarianceArea (logarithmic)
namespace Continuum.EntropyArea

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
  (a : Partition S) (b : Partition T)

def leading (α : ℝ) := weight α * logarithmic (half a) (half b)

def constant (α : ℝ) (n : ℕ) :=
  weight α * VarianceArea.coefficient D.region Γ.region (half a) (half b) +
  ExcessLimit.coefficient α D Γ n

theorem decomposition (p : 0 < α) (d : Module.finrank ℝ E = n+1)
    (l : 0 < L) (D Γ : Window E) :
    Band.trace (scale D L) Γ (Renyi.entropy α) / L^n =
      weight α * NumberVariance.normalized D.region Γ.region L +
      ExcessLimit.normalized α D Γ n L := by
  have v : Band.trace (scale D L) Γ variance / L^n =
      NumberVariance.normalized D.region Γ.region L := by
    rw [VarianceDensity.count,NumberVariance.normalized,d,pow_succ]
    change CountKernel.variance (L • D.region) Γ.region / _ = _
    field_simp
  rw [← v,ExcessLimit.normalized,← ScalarChange.dilation l.ne' p,
    value,TraceExcess.excess]
  ring

theorem combine {A B X Y w C K ε : ℝ} (l : 1 ≤ L) (p : 0 ≤ w)
    (c : 0 ≤ C) (k : 0 ≤ K)
    (u : |X-A| ≤ C/L^(1/3:ℝ)) (v : |Y-B| ≤ K*L^(-ε)) :
    |w*X+Y-(w*A+B)| ≤ (w*C+K)*L^(-min (1/3:ℝ) ε) := by
  have g := Real.rpow_le_rpow_of_exponent_le l (neg_le_neg (min_le_left (1/3:ℝ) ε))
  have j := Real.rpow_le_rpow_of_exponent_le l (neg_le_neg (min_le_right (1/3:ℝ) ε))
  rw [Real.rpow_neg (zero_le_one.trans l)] at g
  rw [add_sub_add_comm,← mul_sub,add_mul,mul_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ (v.trans (mul_le_mul_of_nonneg_left j k)))
  rw [abs_mul,abs_of_nonneg p]
  rw [div_eq_mul_inv] at u
  exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left g c)) p

/-- The constant has a convergent surface formula in ExcessLimit.local_formula.
Its evaluation in terms of the one-dimensional interval constant is separate. -/
theorem expansion (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      |Band.trace (scale D L) Γ (Renyi.entropy α) / L^n -
       (leading a b α * Real.log L + constant a b α n)| ≤ C * L^(-ε) := by
  obtain ⟨C,c,j⟩ := GraphVariance.prediction a b s h
  obtain ⟨ε,K,u,k,g⟩ := ExcessLimit.remainder p s h d
  have v := TraceExcess.positive p
  refine ⟨min (1/3:ℝ) ε,weight α*C+K,lt_min (by norm_num) u,by positivity,?_⟩
  filter_upwards [g,eventually_ge_atTop (1:ℝ)] with L e l
  rw [decomposition p d (zero_lt_one.trans_le l),leading,constant,mul_assoc,
    ← add_assoc,← mul_add]
  exact combine l v.le c k (j L l) e

end Continuum.EntropyArea
