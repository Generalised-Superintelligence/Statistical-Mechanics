module

public import Continuum.MixedBound

/-!
# Power savings for a change in the resolution of the box approximation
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
open Continuum.BoxEstimator (estimate probe)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.MixedSlice (remainder density)
namespace Continuum.BoxIncrement

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w v : ι → ℝ}

variable {L η : ℝ} {n : ℕ}

theorem second_diff (D Γ : Window E) (p : 0 < α) (u : 0 < t)
    (w : ι → ℝ) (i : ι) (a : ℝ) (l : 1 ≤ a) :
    second (probe b α D Γ t) w i a =
      MixedSlice.diff (fun Q => reduced α D Γ Q t)
        (first b w i) (last b w i a) (middle b w i a) := by
  obtain ⟨x,y,z⟩ := AxisSlab.joins b w i a l
  rw [MixedSlice.diff,x,y,z,AxisSlab.middle,slab,slab,
    BoxAverage.translate _ _ _ _ _ p u,BoxAverage.translate _ _ _ _ _ p u,
    add_sub_cancel_right,show a+2-1 = a+1 by ring]
  rfl

theorem curvature (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {t L : ℝ}, 0 < t → 1 ≤ L*t →
      Curvature (probe b α D (scale Γ L) t) (K*t*(L*t)^n*(L*t)^(-η)) := by
  obtain ⟨η,K,a,k,g⟩ := MixedBound.uniform p s h d (BoxTube.cost E ι)
    (W := outer b) (fun R => BoxTube.origin b _ R)
  refine ⟨η,K,a,k,?_⟩
  intro t L u v
  have r := zero_lt_one.trans_le v
  refine ⟨by positivity,?_⟩
  intro w j i c y z
  rw [second_diff b D _ p u w i c y]
  exact g (AxisSlab.cuts b w i c y z j) (AxisSlab.gap b w i c y)
    (AxisSlab.thin b w i _ _) (AxisSlab.thin b w i _ _) (AxisSlab.thin b w i _ _) u v

theorem bound (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {t L : ℝ}, 0 < t → 1 ≤ L*t →
      |estimate b α D (scale Γ L) (2*t) - estimate b α D (scale Γ L) t| ≤
        K * L^n * (L*t)^(-η) := by
  obtain ⟨η,K,a,k,g⟩ := curvature b p s h d
  refine ⟨η,4^Fintype.card ι*K,a,by positivity,?_⟩
  intro t L u v
  have j := BoxEstimator.step b α D (scale Γ L) p u (g u v)
  refine j.trans_eq ?_
  rw [← BoxEstimator.card b,d,mul_pow,pow_succ t]
  field_simp

end Continuum.BoxIncrement
