module

public import Dipolar.StrongPlaquette

/-!
# Energy cost of an arbitrary set of unbalanced squares

We compare with the stationary bound on a torus containing both the
changed spins and the marked squares, then let the period go to infinity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.SpectralLaw Dipolar.TiledSquare Dipolar.FiniteChange Dipolar.CellChange
open Dipolar.PeriodizeChange Dipolar.PatternTable Dipolar.Corners
open Dipolar.PlaneEnergy Dipolar.StrongPlaquette
namespace Dipolar.SquareCharge

variable {p n : ℕ} {A F : Finset Site} {b : Site} {x y : Config}

theorem unit {x : Config} (e : total x ≠ 0) : 1 ≤ penalty x := by
  have q := field_point x
  unfold penalty at q ⊢
  have t : 2 ≤ |total x| := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr e)
    nlinarith only [q,sq_abs (total x)]
  nlinarith only [t,sq_abs (total x)]

theorem marked (r : 0 < p) (a : ∀ i ∈ A, total (shift i y) ≠ 0) :
    ∀ᶠ m in atTop, ∀ i ∈ A, 1 ≤ penalty (shift i (insertAt (size p m) (offset m) y)) := by
  refine A.eventually_all.mpr fun i hi => ?_
  filter_upwards [copies r y i,copies r y (east+i),copies r y (north+i),
    copies r y (east+north+i)] with m h j k l
  apply unit
  have z := a i hi
  simp only [total,spin,shift_apply,zero_add,h,j,k,l] at z ⊢
  exact z

theorem count (y : Config) (t : Fits n b A)
    (k : ∀ i ∈ A, 1 ≤ penalty (shift i (insertAt n b y))) :
    (A.card:ℝ) ≤ area n * SpectralGap.cost (pair (average n b y)) := by
  let g (i : Site) := penalty (shift i (tile n (shift (-b) y)))
  have e : SpectralGap.cost (pair (average n b y)) = (∑ i ∈ SpectralLaw.box n, g i) / area n := by
    rw [CellChange.average,← Corners.mean (invariant n (shift (-b) y))]
    exact integrate n (shift (-b) y) penalty
  have u : (A.card:ℝ) ≤ ∑ i ∈ A, g (i+b) := by
    have l : ∑ _ ∈ A, (1:ℝ) ≤ ∑ i ∈ A, g (i+b) := by
      refine sum_le_sum fun i hi => ?_
      have v := k i hi
      rw [insertAt,shift_add] at v
      exact v
    simpa only [sum_const,nsmul_eq_mul,mul_one] using l
  have h : A.image (fun i => i+b) ⊆ SpectralLaw.box n := by
    intro j hj
    obtain ⟨i,r,rfl⟩ := mem_image.mp hj
    exact t i r
  rw [e,mul_div_cancel₀ _ (area_pos n).ne']
  refine u.trans ?_
  rw [← sum_image (f:=g) (fun _ _ _ _ e => add_right_cancel e)]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => div_nonneg (sq_nonneg _) (by norm_num)

theorem background_exact : Exact c₁ (bulk neel c₁) (family true c₁) := by
  have w : LinePhase.band true c₁ 1 :=
    (GibbsStability.widths (by decide : 0 < 1) true).mpr (.inl rfl)
  rw [← staggered w]
  intro μ pr inv t
  have q := CheckerLaw.sufficient inv (Or.inr w) t 0
  simpa only [CheckerBound.reference,LineGain.gain,LineGain.unit,sub_self,sub_zero] using q

theorem lower (k : family true c₁ x) (t : Agrees F x y)
    (a : ∀ i ∈ A, total (shift i y) ≠ 0) :
    91/400 * (A.card:ℝ) ≤ difference c₁ F x y := by
  have r : Repeats x := by
    obtain ⟨d,_,s,v,z,rfl⟩ := k
    exact Peierls.rectangular s v z
  obtain ⟨p,w,d⟩ := r
  apply ge_of_tendsto (PeriodizeChange.limit w c₁ F x y)
  filter_upwards [fits w F,fits w A,marked w a] with j f b l
  rw [formula c₁ f t,background (PatternTable.closed _ _) background_exact k _ (d _ (aligned w j))]
  have q := count y b l
  have z := StrongPlaquette.stationary (invariant (size p j) (shift (-(offset j)) y))
  apply (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 91/400)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr z) (area_pos _).le

end Dipolar.SquareCharge
