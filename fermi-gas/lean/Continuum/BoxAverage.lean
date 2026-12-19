module

public import Continuum.SliceContinuity

/-!
# Spatial averaging and subtraction of the full-space contribution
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
namespace Continuum.BoxAverage

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable (α : ℝ) (D Γ X : Window E)

def sample (t : ℝ) := ∫ z : E, value α (crop D X z t) Γ

def reduced (t : ℝ) := sample α D Γ X t - volume.real D.region * value α X (scale Γ t)

def localTerm (t : ℝ) (z : E) := value α (slice D X z t) (scale Γ t) -
    D.region.indicator (fun _ => value α X (scale Γ t)) z

theorem dilation (r t : ℝ) (hr : r ≠ 0) (ha : 0 < α) : reduced α D Γ (scale X r) t = reduced α D Γ X (t*r) := by
  have e (p : r ≠ 0) (a : 0 < α) :
      value α (scale X r) (scale Γ t) = value α X (scale Γ (t*r)) := by
    rw [ScalarChange.dilation p a]
    have h : scale (scale Γ t) r = scale Γ (t*r) := by
      apply Rectangles.ext
      intro x
      change x ∈ r • t • Γ.region ↔ x ∈ (t*r) • Γ.region
      rw [smul_smul,mul_comm]
    rw [h]
  simp_rw [reduced,sample,WindowSlice.scaled,e hr ha]

theorem translate (a : E) (h : 0 < α) (p : 0 < t) :
    reduced α D Γ (move X a) t = reduced α D Γ X t := by
  simp_rw [reduced,sample,WindowSlice.translate D X _ a p,TraceExcess.move h]
  rw [integral_add_right_eq_self (fun z => value α (crop D X z t) Γ) (t • a)]

theorem point (z : E) (h : 0 < α) (p : 0 < t) :
    localTerm α D Γ X t z = value α (crop D X z t) Γ -
      D.region.indicator (fun _ => value α X (scale Γ t)) z := by
  have k := WindowSlice.energy (r := 1) D Γ X z p h
  have j : scale Γ 1 = Γ := by cases Γ; simp [scale]
  rw [j,one_mul] at k
  rw [localTerm,k]

theorem integrable (h : 0 < α) (p : 0 < t) (v : Variation D A) :
    Integrable (localTerm α D Γ X t) := by
  have eq := funext (fun z => point α D Γ X z h p)
  change Integrable (fun z => localTerm α D Γ X t z)
  rw [eq]
  exact (SliceContinuity.integrable v h X Γ t).sub
    ((integrable_indicator_iff D.measurable).mpr
      (integrableOn_const (C := value α X (scale Γ t)) (Band.finite D).ne))

theorem integral (h : 0 < α) (p : 0 < t) (v : Variation D A) :
    (∫ z, localTerm α D Γ X t z) = reduced α D Γ X t := by
  simp_rw [point α D Γ X _ h p]
  rw [integral_sub (SliceContinuity.integrable v h X Γ t)
    ((integrable_indicator_iff D.measurable).mpr
      (integrableOn_const (C := value α X (scale Γ t)) (Band.finite D).ne)),
    integral_indicator D.measurable,setIntegral_const,smul_eq_mul]
  rfl

end Continuum.BoxAverage
