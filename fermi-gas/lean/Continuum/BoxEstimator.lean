module

public import Continuum.GrowingMask
public import Continuum.WidthChange

/-!
# A box approximation with a dimension-independent dilation identity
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
open Continuum.BoxAverage (sample reduced localTerm)
open Continuum.WidthOperator (Valid applyAll)
open Continuum.WidthChange (second Curvature)
open Function (update)
namespace Continuum.BoxEstimator

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w v : ι → ℝ}

variable (α : ℝ) (D Γ : Window E)

def probe (t : ℝ) (w : ι → ℝ) := reduced α D Γ (box b w) t

def estimate (t : ℝ) := applyAll (probe b α D Γ t) / t^Fintype.card ι

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem card (b : OrthonormalBasis ι ℝ E) : Module.finrank ℝ E = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis

theorem factor (t : ℝ) :
    estimate b α D Γ t =
      applyAll (fun w => probe b α D Γ t w / t^Fintype.card ι) := by
  simp_rw [estimate,div_eq_inv_mul,applyAll,WidthOperator.factor]

theorem limit (p : 0 < α) (v : Variation D A) :
    Tendsto (estimate b α D Γ) atTop (𝓝 (value α D Γ)) := by
  have h (w : ι → ℝ) (a : Valid w) :
      Tendsto (fun t : ℝ => probe b α D Γ t w / t^Fintype.card ι) atTop
        (𝓝 ((∏ i, w i)*value α D Γ)) := by
    have q := GrowingMask.reduced_limit Γ p v (BoxTube.negligible b w)
    rw [card b,Rectangles.mass b (show 0 ≤ w from fun i => (a i).1)] at q
    exact q
  have q := WidthOperator.all_limit (B := fun t w => probe b α D Γ t w / t^Fintype.card ι)
    (F := fun w => (∏ i, w i)*value α D Γ) h
  rw [WidthOperator.volume] at q
  exact q.congr' (Eventually.of_forall fun t => (factor b α D Γ t).symm)

theorem step {M : ℝ} (p : 0 < α) (u : 0 < t) (h : Curvature (probe b α D Γ t) M) :
    |estimate b α D Γ (2*t) - estimate b α D Γ t| ≤
      4^Fintype.card ι * M / t^Fintype.card ι := by
  have a : probe b α D Γ (2*t) = fun w => probe b α D Γ t ((2:ℝ) • w) := by
    ext w
    rw [probe,probe,← Rectangles.scale_box b w (by norm_num : (0:ℝ)<2),
      BoxAverage.dilation _ _ _ _ _ _ (by norm_num) p,mul_comm]
  rw [estimate,estimate,a,mul_pow,div_mul_eq_div_div,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < t^Fintype.card ι)]
  exact div_le_div_of_nonneg_right (WidthChange.simultaneous h) (by positivity)

end Continuum.BoxEstimator
