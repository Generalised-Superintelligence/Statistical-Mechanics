module

public import Continuum.RoundWindow

/-!
# A single shape-independent constant for the entropy minus the variance term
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
open Continuum.RoundWindow (reference atlas)
open Continuum.SurfaceModel (flat)
namespace Continuum.UniversalExcess

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Window E} {α : ℝ} {n : ℕ}
variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
variable {φ ψ : Sphere E → ℝ} {u v : Sphere E} {x y : E} {r t c ε : ℝ}

variable (a : Partition S) (b : Partition T)

def scalar (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α : ℝ) (n : ℕ) :=
  coefficient α (reference E) (reference E) n /
    CauchyPair.slope (half (atlas E)) (half (atlas E))

theorem rigidity (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    coefficient α D Γ n = scalar E α n * CauchyPair.slope (half a) (half b) := by
  have _ : Nontrivial E := Module.finrank_pos_iff.mp (by rw [d];omega)
  have m := RoundWindow.smooth (E := E)
  obtain ⟨ψ,g⟩ := PlanarDensity.exists_density p (Γ := reference E) m d
  obtain ⟨v,w⟩ := RoundWindow.direction (atlas E)
  have j := AreaRigidity.calibration (atlas E) (atlas E) p m d g v w (atlas E) m m
  rw [scalar,j,mul_div_cancel_right₀ _ (RoundWindow.nonzero _)]
  exact AreaRigidity.calibration (atlas E) b p m d g v w a s h

theorem calibration (p : 0 < α) (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r →
      |flat (stdOrthonormalBasis ℝ E) (atlas E) α (reference E) n r /
        CauchyPair.slope (half (atlas E)) (half (atlas E)) - scalar E α n| ≤ K*r^(-η) := by
  have m := RoundWindow.smooth (E := E)
  obtain ⟨η,K,_,_,u,k,_,_,g,_⟩ := ExcessLimit.expansion (stdOrthonormalBasis ℝ E)
    (atlas E) p m (Γ := reference E) m d
  let q := CauchyPair.slope (half (atlas E)) (half (atlas E))
  refine ⟨η,K/|q|,u,div_nonneg k (abs_nonneg _),?_⟩
  intro r j
  rw [scalar,← sub_div,abs_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (g r j) (abs_nonneg _)

/-- It suffices to evaluate the excess for a pair of balls. The converse is
included to specify exactly which scalar the general formula requires. -/
theorem test (p : 0 < α) (d : Module.finrank ℝ E = n+1) (c : ℝ) :
    scalar E α n = c ↔
    ∀ {D Γ : Window E} {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
      (a : Partition S) (b : Partition T), Smooth D.region → Smooth Γ.region →
      coefficient α D Γ n = c * CauchyPair.slope (half a) (half b) := by
  constructor
  · intro e D Γ S T a b s h
    rw [rigidity a b p s h d,e]
  intro j
  have _ : Nontrivial E := Module.finrank_pos_iff.mp (by rw [d];omega)
  rw [scalar,j (atlas E) (atlas E) RoundWindow.smooth RoundWindow.smooth,
    mul_div_cancel_right₀ _ (RoundWindow.nonzero _)]

theorem expansion (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      |Band.trace (scale D L) Γ (Renyi.entropy α) / L^n -
       (EntropyArea.leading a b α * Real.log L +
        (TraceExcess.weight α * VarianceArea.coefficient D.region Γ.region (half a) (half b) +
         scalar E α n * CauchyPair.slope (half a) (half b)))| ≤ C * L^(-ε) := by
  simpa only [EntropyArea.constant,rigidity a b p s h d] using EntropyArea.expansion a b p s h d

end Continuum.UniversalExcess
