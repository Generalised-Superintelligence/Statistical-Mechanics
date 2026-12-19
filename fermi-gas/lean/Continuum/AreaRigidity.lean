module

public import Continuum.RankOnePath

/-!
# Rigidity of the directional coefficient under Fourier duality and linear changes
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
namespace Continuum.AreaRigidity

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Window E} {α : ℝ} {n : ℕ}
variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
variable {φ ψ : Sphere E → ℝ} {u v : Sphere E} {x y : E} {r t c ε : ℝ}

variable (a : Partition S) (b : Partition T)

/-- Taking a singular limit in the exact covariance law determines the
dependence on both normal directions, including nonparallel ones. -/
theorem product (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1)
    (f : Represents α Γ n φ) (g : Represents α D n ψ) (u v : Sphere E) :
    φ u * width (half a) (v:E) = ψ v * width (half b) (u:E) := by
  have i := RankOnePath.limit u v (path u v) (RankOnePath.formula u v)
  have j := RankOnePath.limit v u (fun t => dual (path u v t)) (RankOnePath.dual_formula u v)
  apply tendsto_nhds_unique (RankOneLimit.limit a s f u v _ i)
  apply (RankOneLimit.limit b h g v u _ j).congr'
  exact Eventually.of_forall fun t => by
    simp only [response,ImageDomain.covariance (path u v t) p s h d,LinearChange.determinant]

theorem directional (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) (g : Represents α D n ψ)
    (v : Sphere E) (w : width (half a) (v:E) ≠ 0) (f : Represents α Γ n φ) (u : Sphere E) :
    φ u = (ψ v / width (half a) (v:E)) * width (half b) (u:E) := by
  rw [div_mul_eq_mul_div,eq_div_iff w]
  exact product a b p s h d f g u v

theorem calibration (p : 0 < α) (s : Smooth D.region)
    (d : Module.finrank ℝ E = n+1) (g : Represents α D n ψ)
    (v : Sphere E) (w : width (half a) (v:E) ≠ 0)
    {X : Window E} {V : Finset (Patch X.region)} (c : Partition V)
    (m : Smooth X.region) (h : Smooth Γ.region) :
    coefficient α X Γ n = (ψ v / width (half a) (v:E)) * slope (half c) (half b) := by
  obtain ⟨φ,f⟩ := PlanarDensity.exists_density p h d
  rw [f.formula c m,CauchyPair.slope,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (directional a b p s h d g v w f))

end Continuum.AreaRigidity
