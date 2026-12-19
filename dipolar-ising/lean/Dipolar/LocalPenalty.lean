module

public import Dipolar.GradientPrice

/-!
# Localizing a continuous nonnegative penalty

Finite periodization passes any stationary inequality with a
continuous nonnegative local cost to any finite set of translates
in the changed configuration.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.TiledSquare Dipolar.FiniteChange Dipolar.CellChange
open Dipolar.PeriodizeChange Dipolar.PatternTable Dipolar.Corners
open Dipolar.PlaneEnergy (energy)
namespace Dipolar.LocalPenalty

variable {p n : ℕ} {A F : Finset Site} {b : Site} {x y : Config}
  {J E : ℝ} {P : Config → Prop} {f : Config → ℝ}

theorem count (t : Fits n b A) (y : Config) (v : ∀ x, 0 ≤ f x) :
    (∑ i ∈ A, f (shift i (insertAt n b y))) ≤ area n * ∫ x, f x ∂(average n b y) := by
  let g (i : Site) := f (shift i (tile n (shift (-b) y)))
  have h : A.image (fun i => i+b) ⊆ SpectralLaw.box n := by
    intro j hj
    obtain ⟨i,r,rfl⟩ := mem_image.mp hj
    exact t i r
  have e : (∑ i ∈ A, f (shift i (insertAt n b y))) =
      ∑ i ∈ A.image (fun i => i+b), g i := by
    rw [sum_image (fun _ _ _ _ e => add_right_cancel e)]
    simp only [g,insertAt,shift_add]
  rw [CellChange.average,integrate,mul_div_cancel₀ _ (area_pos n).ne',e]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => v _

theorem limit (r : 0 < p) (h : Continuous f) (y : Config) (A : Finset Site) :
    Tendsto (fun m => ∑ i ∈ A, f (shift i (insertAt (size p m) (offset m) y)))
      atTop (𝓝 (∑ i ∈ A, f (shift i y))) := by
  have t : Tendsto (fun m => insertAt (size p m) (offset m) y) atTop (𝓝 y) := by
    exact tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' ((copies r y i).mono fun _ v => v.symm)
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (h.comp (continuous_shift i)).continuousAt.tendsto.comp t

theorem transfer (g : ClosedUnderShifts P) (u : Exact J E P) (k : P x)
    (r : Repeats x) (t : Agrees F x y) (h : Continuous f) (v : ∀ x, 0 ≤ f x)
    (m : ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      (∫ z, f z ∂μ) ≤ energy μ J 0 - E) (A : Finset Site) :
    (∑ i ∈ A, f (shift i y)) ≤ difference J F x y := by
  obtain ⟨p,w,d⟩ := r
  apply le_of_tendsto_of_tendsto (limit w h y A) (PeriodizeChange.limit w J F x y)
  filter_upwards [fits w F,fits w A] with j l b
  rw [formula J l t,background g u k _ (d _ (aligned w j))]
  exact (count b y v).trans (mul_le_mul_of_nonneg_left
    (m (law (size p j) (shift (-(offset j)) y)) inferInstance (invariant (size p j) (shift (-(offset j)) y))) (area_pos _).le)

variable {h : ℕ}

theorem price (w : LinePhase.band true J h) (k : family true J x) (t : Agrees F x y)
    (A : Finset Site) : (∑ i ∈ A, GradientPrice.price (shift i y)) ≤ difference J F x y := by
  have e : Exact J (CheckerBound.reference J h) (family true J) := by
    rw [← staggered w]
    exact fun _ _ inv q => CheckerLaw.sufficient inv (Or.inr w) q 0
  have r : Repeats x := by
    obtain ⟨d,_,s,v,z,rfl⟩ := k
    exact Peierls.rectangular s v z
  have l := w.2.2.trans (LinePhase.below_width true w.1 |>.le)
  exact transfer (PatternTable.closed _ _) e k r t GradientPrice.continuous_price
    GradientPrice.nonnegative (fun _ _ inv =>
      GradientPrice.stationary inv (Or.inr w) (l.trans (LinePhase.width_lt _).le)) A

end Dipolar.LocalPenalty
