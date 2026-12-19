module

public import Lattice.EdgeVariance
public import Lattice.PulseLaw
public import Continuum.SmoothFormula

/-!
# The cold geometric expression in the paper’s two scalar constants
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical RealInnerProductSpace ContDiff Lattice.Symbol ENNReal
open Continuum.CauchyPair (factor)
open Continuum.GeometricExpansion (leading part)
open Continuum.Directions (Sphere)
open Continuum.AngleTerm (cosine penalty)
open Continuum.Dilation (loss)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region)
open Lattice.LevelChart (Coordinates lift)
open Lattice.PulseConstant (constant)
open Lattice.LayerTransfer (variance)
open Lattice.LevelCold (normals seaSet)
open Lattice.CoolVariance (profile atZero)
open Lattice.PulseLaw (excess)
namespace Lattice.EdgeFormula

variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {D : Set (d → ℝ)} {α L T : ℝ}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))}

/-- The scalar b_f in the leading term. -/
def b (f : ℝ → ℝ) := WarmU.U f 0 1 / π^2

theorem entropy_b (hα : 0 < α) : b (entropy α) = (1+α⁻¹)/6 := by
  rw [b,Pulse.ends hα,Continuum.TraceExcess.weight]
  field_simp

theorem variance_b : b variance = 1/π^2 := by
  simp [b,WarmBoundary.U_variance]

/-- The normal measures are the half-area measures.  The torus measure
also includes the inverse volume of one angular period cell. -/
def geometry (p q : EuclideanSpace ℝ d → ℝ)
    (σ ρ : Measure (Sphere (EuclideanSpace ℝ d))) (f : ℝ → ℝ) (L : ℝ) :=
  factor*π^2 * (b f * ((∫ u, part q ρ (u:EuclideanSpace ℝ d) ∂σ) +
      (∫ v, part p σ (v:EuclideanSpace ℝ d) ∂ρ)) +
    ∫ u, (∫ v, cosine v u *
      (constant f + b f * log L - 2*b f + b f*log (cosine v u)) ∂ρ) ∂σ)

theorem angular (p q : EuclideanSpace ℝ d → ℝ)
    (σ ρ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (f : ℝ → ℝ) (L : ℝ) :
    geometry p q σ ρ f L =
      π^2*(constant f - b f*(1+eulerMascheroniConstant))*leading σ ρ +
      π^2*b f * (leading σ ρ*log L + Continuum.GeometricExpansion.constant p q σ ρ) := by
  rw [geometry,← Continuum.SmoothFormula.angular σ ρ (constant f + b f * log L) (b f),
    leading,Continuum.GeometricExpansion.constant]
  ring

/-- The expression in the cold estimate. At positive T the only
additional term is the thermal integral of the spatial deficit. -/
def cold (D : Set (d → ℝ)) (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d)))
    (f : ℝ → ℝ) (L T : ℝ) :=
  geometry (VarianceArea.periodic (seaSet g)) (loss volume (region D))
    (normals x.σ x.S) ((2:ℝ≥0∞)⁻¹ • τ) f L -
    if T = 0 then 0 else π^2*b f*CrossPsi.psi x.σ x.S (loss volume (region D)) (L*T)

variable [IsFiniteMeasure τ]

theorem split (x : Coordinates g) (f : ℝ → ℝ) :
    cold D x τ f L T = π^2*(constant f - b f*(1+eulerMascheroniConstant)) *
      leading (normals x.σ x.S) ((2:ℝ≥0∞)⁻¹ • τ) + π^2*b f * profile D x τ L T := by
  let _ : IsFiniteMeasure ((2:ℝ≥0∞)⁻¹ • τ) := ⟨by rw [smul_apply,smul_eq_mul];finiteness⟩
  rw [cold,angular,profile,atZero,VarianceArea.coefficient]
  split <;> ring

theorem variance_formula (x : Coordinates g) :
    cold D x τ variance L T = profile D x τ L T := by
  rw [split,EdgeVariance.formula,variance_b]
  field_simp
  ring

theorem entropy_formula (x : Coordinates g) (hα : 0 < α) :
    cold D x τ (entropy α) L T = CoolRate.law D x τ α (excess x τ α) L T := by
  rw [split,b,Pulse.ends hα,CoolRate.law,excess,EdgeVariance.formula]
  field_simp

#print axioms variance_formula
#print axioms entropy_formula

end Lattice.EdgeFormula
