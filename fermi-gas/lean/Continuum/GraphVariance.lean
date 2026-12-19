module

public import Continuum.ProjectedArea
public import Continuum.VarianceArea

/-!
# Two-term variance asymptotics for disconnected, nonconvex windows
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
open Continuum.Dilation (leave loss)
open Continuum.Band (finite)
open Continuum.ShiftLayer (flux)
open Continuum.SpectralBody (angular deficit_eq)
open Continuum.Directions (Models)
open Continuum.ProjectedArea (half)
open Continuum.VarianceArea (logarithmic coefficient)
open Continuum.VarianceResolvent (variance)
open Continuum.CountKernel (unitMass)
namespace Continuum.GraphVariance

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
  (a : Partition S) (b : Partition T)

omit [BorelSpace E] in
theorem chart (h : Smooth D.region) : ∃ S : Finset (Patch D.region), Nonempty (Partition S) := by
  obtain ⟨S,c⟩ := GraphAtlas.atlas D.bounded h
  exact ⟨S,GraphWeights.exists_partition c⟩

theorem prediction (s : Smooth D.region) (h : Smooth Γ.region) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |NumberVariance.normalized D.region Γ.region L -
        (logarithmic (half a) (half b)*Real.log L +
          coefficient D.region Γ.region (half a) (half b))| ≤ C / L^(1/3:ℝ) := by
  let _ := SpectralBody.spectral D.measurable (finite D)
  let _ := SpectralBody.spectral Γ.measurable (finite Γ)
  obtain ⟨_,m⟩ := ProjectedArea.models a s
  obtain ⟨_,p⟩ := ProjectedArea.models b h
  obtain ⟨C,c,g⟩ := PairedExpansion.expansion p m
  have u : 0 < unitMass E := by unfold unitMass;positivity
  refine ⟨unitMass E*C,mul_nonneg u.le c,?_⟩
  intro L r
  have j := g L r
  rw [GeometricExpansion.identity (deficit_eq Γ.measurable (finite Γ))
    (deficit_eq D.measurable (finite D))] at j
  rw [NumberVariance.formula_normalized D.measurable (finite D) Γ.measurable (finite Γ)
    (zero_lt_one.trans_le r),logarithmic,coefficient,mul_assoc,← mul_add,← mul_sub,
    abs_mul,abs_of_pos u,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left j u.le

theorem link (D Γ : Window E) (d : Module.finrank ℝ E = n+1) (l : 0 < L) :
    Band.trace D (scale Γ L) variance / L^n =
      NumberVariance.normalized D.region Γ.region L := by
  rw [SignedDuality.exchange _ _ CutTrace.fluctuation,VarianceDensity.count,
    NumberVariance.normalized,NumberVariance.exchange D.measurable (finite D) Γ.measurable
      (finite Γ) l,d,pow_succ]
  change CountKernel.variance (L • Γ.region) D.region / _ = _
  field_simp

theorem expansion (s : Smooth D.region) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |Band.trace D (scale Γ L) variance / L^n -
        (logarithmic (half a) (half b)*Real.log L +
          coefficient D.region Γ.region (half a) (half b))| ≤ C / L^(1/3:ℝ) := by
  obtain ⟨C,k,f⟩ := prediction a b s h
  exact ⟨C,k,fun L r => by rw [link D Γ d (zero_lt_one.trans_le r)];exact f L r⟩

theorem projection (s : Smooth D.region) :
    GeometricExpansion.Projection (loss volume D.region) (half a) := by
  obtain ⟨_,m⟩ := ProjectedArea.models a s
  have w := TangentMeasure.represents m
  unfold TangentMeasure.Represents at w
  simp_rw [deficit_eq D.measurable (finite D)] at w
  exact w

theorem positive [Nontrivial E] (s : Smooth D.region) (h : Smooth Γ.region)
    (u : IsOpen D.region) (v : IsOpen Γ.region) (x : D.region.Nonempty)
    (y : Γ.region.Nonempty) : 0 < logarithmic (half a) (half b) := by
  let _ := SpectralBody.spectral D.measurable (finite D)
  let _ := SpectralBody.spectral Γ.measurable (finite Γ)
  obtain ⟨_,m⟩ := ProjectedArea.models a s
  obtain ⟨_,p⟩ := ProjectedArea.models b h
  obtain ⟨C,c,g⟩ := PairedExpansion.expansion p m
  obtain ⟨_,i⟩ := PositiveLoss.coercive u D.bounded x
  obtain ⟨_,j⟩ := PositiveLoss.coercive v Γ.bounded y
  simp_rw [GeometricExpansion.identity (deficit_eq Γ.measurable (finite Γ))
    (deficit_eq D.measurable (finite D))] at g
  exact mul_pos (show 0 < unitMass E by unfold unitMass;positivity) (FirstMoment.strict i j c g)

end Continuum.GraphVariance
