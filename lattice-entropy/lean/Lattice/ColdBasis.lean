module

public import Lattice.ColdBasisSpan
public import Lattice.ColdTransfer

/-!
# Rényi entropy from the higher Bernoulli cumulants

The finite-polynomial limit, weighted polynomial approximation, and
uniform control of the variance together give the entropy excess limit.
The comparison functional needs only the stated spectral representations
and rank costs at the chosen exponent.
-/

@[expose] public section
noncomputable section
open scoped Classical Polynomial
open Set Filter Topology MeasureTheory
open Lattice.ColdPolynomial Lattice.ColdTransfer Lattice.Symbol Lattice.Crystal
open Lattice.ConvexSample Lattice.Rescale
namespace Lattice.ColdBasis

universe u
variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Set (UnitAddTorus d)}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If every higher cumulant has zero normalized discrepancy, the entropy
has the same normalized discrepancy as its scalar multiple of variance. -/
theorem entropy_reduced_limit (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
    (G : ℝ → (ℝ → ℝ) → ℝ) (h : RankControl H bnd m G)
    (hgen : ∀ n : ℕ, Tendsto (fun L : ℝ =>
      delta bnd m G (cumulant (Finset.univ : Finset (Fin (n+3)))).eval L) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun L : ℝ => delta bnd m G (Continuum.Renyi.entropy α) L -
      Continuum.TraceExcess.weight α * delta bnd m G LayerTransfer.variance L) atTop (𝓝 0) := by
  obtain ⟨q,hq,approx⟩ := ColdTransfer.simultaneous.{u} hα
  obtain ⟨M,hM,control⟩ := h q hq
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(6*(M+1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨P,hP₀,hP₁,hMass,hRank⟩ := approx η hη
  change |mass P - Continuum.TraceExcess.weight α| ≤ η at hMass
  have hp := Metric.tendsto_nhds.mp (polynomial_reduced_limit op bnd m G h hgen P hP₀ hP₁)
    (ε/2) (by positivity)
  filter_upwards [control,eventually_gt_atTop (0:ℝ),hp] with L hL hpos hPoly
  have hVar := variance_bound op bnd m G hpos hq hL
  have hApprox : |delta bnd m G (Continuum.Renyi.entropy α) L - delta bnd m G P.eval L| ≤ η*M := by
    apply delta_pair_bound op bnd m G hpos
    intro θ hθ
    obtain ⟨A,B,hA,hB,hCost⟩ := hL θ hθ
    have hTrace := hRank hA hB hCost
    rw [abs_mul,abs_of_pos (areaInv_positive (d := d) hpos)]
    exact (mul_le_mul_of_nonneg_left hTrace (areaInv_positive (d := d) hpos).le).trans_eq (by
      field_simp [(areaInv_positive (d := d) hpos).ne'])
  rw [Real.dist_eq,sub_zero] at hPoly ⊢
  have hCoeff : |(mass P - Continuum.TraceExcess.weight α) * delta bnd m G LayerTransfer.variance L| ≤ η*(2*M) := by
    rw [abs_mul]
    exact mul_le_mul hMass hVar (abs_nonneg _) hη.le
  let a := delta bnd m G (Continuum.Renyi.entropy α) L
  let b := delta bnd m G P.eval L
  let v := delta bnd m G LayerTransfer.variance L
  let c := mass P
  let w := Continuum.TraceExcess.weight α
  change |a-b| ≤ η*M at hApprox
  change |b-c*v| < ε/2 at hPoly
  change |(c-w)*v| ≤ η*(2*M) at hCoeff
  change |a-w*v| < ε
  have t₁ := abs_sub_le a b (w*v)
  have t₂ := abs_sub_le b (c*v) (w*v)
  rw [← sub_mul] at t₂
  have hηeq : η*(6*(M+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hApprox,hPoly,hCoeff,t₁,t₂,hηeq,hη]

end Lattice.ColdBasis
