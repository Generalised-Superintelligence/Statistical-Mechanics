module

public import Continuum.RankBound

/-!
# Cost of a summable family of rank-one expansions
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.RankExpansion (Resolves)
open Continuum.RankBound (Cost)
namespace Continuum.RankSum

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {q : ℝ} {ι : Type u}

theorem ordinary {w : ι → ℝ} (a : 0 < q) (b : q ≤ 1) (p : ∀ i, 0 ≤ w i)
    (h : Summable fun i => w i^q) : Summable w := by
  refine h.of_norm_bounded_eventually ?_
  filter_upwards [h.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with i k
  change w i^q < (1:ℝ) at k
  rw [Real.norm_of_nonneg (p i)]
  rcases (p i).eq_or_lt with z|z
  · simp [← z,Real.zero_rpow a.ne']
  have d : w i ≤ 1 := le_of_not_gt fun t => k.not_ge (Real.one_le_rpow t.le a.le)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge z d b

theorem sum {D : ι → H →L[ℂ] H} {M : ι → ℝ} (a : 0 < q) (b : q ≤ 1)
    (h : ∀ i, Cost (D i) q (M i)) (n : Summable M) (s : HasSum D A) :
    Cost A q (∑' i, M i) := by
  unfold Cost at h
  choose I w x y d v l using h
  let c (r : Σ i, I i) := w r.1 r.2
  let f (r : Σ i, I i) := x r.1 r.2
  let g (r : Σ i, I i) := y r.1 r.2
  have p (r : Σ i, I i) : 0 ≤ c r := (d r.1).pos _
  have t : Summable fun i => ∑' j, w i j ^ q :=
    n.of_nonneg_of_le (fun i => tsum_nonneg fun j => Real.rpow_nonneg ((d i).pos j) _) l
  have z : Summable fun r => c r ^ q :=
    (summable_sigma_of_nonneg (fun r => Real.rpow_nonneg (p r) q)).mpr ⟨v,t⟩
  have o := ordinary a b p z
  have fl (r : Σ i, I i) : ‖f r‖ ≤ 1 := (d r.1).left _
  have gr (r : Σ i, I i) : ‖g r‖ ≤ 1 := (d r.1).right _
  refine ⟨_,c,f,g,⟨p,fl,gr,o,s.sigma_of_hasSum (fun i => (d i).expansion) ?_⟩,z,?_⟩
  · refine o.of_norm_bounded fun r => ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (p r),norm_rankOne]
    exact mul_le_of_le_one_right (p r) ((mul_le_of_le_one_left (norm_nonneg _) (fl r)).trans (gr r))
  rw [z.tsum_sigma]
  exact t.tsum_le_tsum l n

end Continuum.RankSum
