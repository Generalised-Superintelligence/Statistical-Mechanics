module

public import Continuum.IntervalArea
public import Continuum.ChordEntropyConstant

/-!
# Smooth-window entropy in terms of directional finite parts

The measures on the sphere carry half the surface area. The correction
from the two reference Cauchy spectra is combined with the one-dimensional
interval excess, giving the angular logarithm in the entropy formula.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.ProjectedArea (half)
open Continuum.CauchyPair (slope factor)
open Continuum.AngleTerm (cosine penalty)
open Continuum.Directions (Sphere)
open Continuum.GeometricExpansion (part)
open Continuum.Dilation (loss)
open Continuum.TraceExcess (weight)
open Continuum.CountKernel (unitMass)
open Continuum.Renyi (entropy)
namespace Continuum.SmoothFormula

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cosine_continuous :
    Continuous (fun w : Sphere E × Sphere E => cosine w.2 w.1) := by
  unfold cosine
  fun_prop

theorem chord_continuous : Continuous ExponentialChord.constant := by
  have h : Continuous (fun x : ℝ => x*(1-Real.eulerMascheroniConstant)-x*Real.log x) :=
    (continuous_id.mul continuous_const).sub Real.continuous_mul_log
  convert h using 1
  ext x
  unfold ExponentialChord.constant
  ring

variable (σ τ : Measure (Sphere E)) [IsFiniteMeasure σ] [IsFiniteMeasure τ]

theorem cosine_integrable :
    Integrable (fun w : Sphere E × Sphere E => cosine w.2 w.1) (σ.prod τ) :=
  cosine_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem chord_integrable :
    Integrable (fun w : Sphere E × Sphere E => ExponentialChord.constant (cosine w.2 w.1))
      (σ.prod τ) :=
  (chord_continuous.comp cosine_continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem penalty_symmetry : penalty σ τ = penalty τ σ := by
  unfold penalty
  rw [integral_integral_swap (f := fun u v : Sphere E =>
    ExponentialChord.constant (cosine v u)) (chord_integrable σ τ)]
  simp only [cosine,real_inner_comm]

theorem angular (r β : ℝ) :
    (r-β*(1+Real.eulerMascheroniConstant)) * slope σ τ - β * penalty σ τ =
      ∫ u, (∫ v, cosine v u * (r-2*β+β*Real.log (cosine v u)) ∂τ) ∂σ := by
  let f := fun w : Sphere E × Sphere E => cosine w.2 w.1
  let g := fun w : Sphere E × Sphere E => ExponentialChord.constant (cosine w.2 w.1)
  let R := r-β*(1+Real.eulerMascheroniConstant)
  have a : Integrable f (σ.prod τ) := cosine_integrable σ τ
  have b : Integrable g (σ.prod τ) := chord_integrable σ τ
  have h : (fun w : Sphere E × Sphere E =>
      cosine w.2 w.1 * (r-2*β+β*Real.log (cosine w.2 w.1))) =
      fun w => R*f w-β*g w := by
    funext w
    dsimp [R,f,g]
    unfold ExponentialChord.constant
    ring
  have c : Integrable (fun w => R*f w-β*g w) (σ.prod τ) :=
    (a.const_mul R).sub (b.const_mul β)
  have i : (∫ w, f w ∂(σ.prod τ)) = slope σ τ := by
    rw [integral_prod _ a]
    rfl
  have j : (∫ w, g w ∂(σ.prod τ)) = penalty σ τ := by
    rw [integral_prod _ b]
    rfl
  calc
    _ = ∫ w, (R*f w-β*g w) ∂(σ.prod τ) := by
      rw [integral_sub (a.const_mul R) (b.const_mul β),integral_const_mul,
        integral_const_mul,i,j]
    _ = _ := by
      rw [← h,integral_prod _ (h.symm ▸ c)]

variable {D Γ : Window E} {α : ℝ} {n : ℕ}
variable {S : Finset (Patch D.region)} {T : Finset (Patch Γ.region)}
variable (a : Partition S) (b : Partition T)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem normalization (d : Module.finrank ℝ E = n+1) :
    weight α * unitMass E * factor = ((2*Real.pi)^n)⁻¹ * ChordEntropy.b α := by
  unfold weight unitMass factor ChordEntropy.b
  rw [d,pow_succ]
  field_simp [Real.pi_ne_zero]
  ring

theorem formula (d : Module.finrank ℝ E = n+1)
    (k : IntervalExcess.constant α = ChordEntropy.paperConstant α -
      ChordEntropy.b α * (1+Real.eulerMascheroniConstant)) (L : ℝ) :
    EntropyArea.leading a b α * Real.log L +
      (weight α * VarianceArea.coefficient D.region Γ.region (half a) (half b) +
       ((2*Real.pi)^n)⁻¹ * IntervalExcess.constant α * slope (half a) (half b)) =
    ((2*Real.pi)^n)⁻¹ * ChordEntropy.b α *
      ((∫ v, part (loss volume D.region) (half a) (v:E) ∂(half b)) +
       (∫ u, part (loss volume Γ.region) (half b) (u:E) ∂(half a))) +
    ((2*Real.pi)^n)⁻¹ *
      (∫ u, (∫ v, cosine v u * (ChordEntropy.b α * Real.log L +
        ChordEntropy.paperConstant α-2*ChordEntropy.b α +
        ChordEntropy.b α * Real.log (cosine v u)) ∂(half b)) ∂(half a)) := by
  rw [EntropyArea.leading,VarianceArea.logarithmic,GeometricExpansion.leading,
    VarianceArea.coefficient,GeometricExpansion.constant]
  calc
    _ = (weight α * unitMass E * factor) *
        (slope (half b) (half a) * Real.log L +
          ((∫ v, part (loss volume D.region) (half a) (v:E) ∂(half b)) +
           (∫ u, part (loss volume Γ.region) (half b) (u:E) ∂(half a)) -
           penalty (half b) (half a))) +
        ((2*Real.pi)^n)⁻¹ * IntervalExcess.constant α * slope (half a) (half b) := by ring
    _ = _ := by
      rw [normalization d,AngleTerm.symmetry (half b) (half a),
        penalty_symmetry (half b) (half a),k,← angular]
      ring

/-- A power remainder for the surface formula, using half-area measures. -/
theorem expansion (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1)
    (k : IntervalExcess.constant α = ChordEntropy.paperConstant α -
      ChordEntropy.b α * (1+Real.eulerMascheroniConstant)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      |Band.trace (scale D L) Γ (entropy α) / L^n -
        (((2*Real.pi)^n)⁻¹ * ChordEntropy.b α *
          ((∫ v, part (loss volume D.region) (half a) (v:E) ∂(half b)) +
           (∫ u, part (loss volume Γ.region) (half b) (u:E) ∂(half a))) +
        ((2*Real.pi)^n)⁻¹ *
          (∫ u, (∫ v, cosine v u * (ChordEntropy.b α * Real.log L +
            ChordEntropy.paperConstant α-2*ChordEntropy.b α +
            ChordEntropy.b α * Real.log (cosine v u)) ∂(half b)) ∂(half a)))| ≤ C * L^(-ε) := by
  obtain ⟨ε,C,e,c,g⟩ := IntervalArea.expansion a b p s h d
  refine ⟨ε,C,e,c,?_⟩
  filter_upwards [g] with L l
  rwa [← formula a b d k L]

#print axioms expansion

end Continuum.SmoothFormula
