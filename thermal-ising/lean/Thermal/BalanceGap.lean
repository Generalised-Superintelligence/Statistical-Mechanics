module

public import Thermal.BalanceTest
public import Thermal.ExchangeBox

/-!
# A lower bound on the gap above a pressure tangent

A Gibbs state at P need not be a Gibbs state at Q. Any local failure of
the Q equations can be charged to the distance from the supporting line.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open Thermal.Specification Thermal.BlockSupport Thermal.BalanceTest
open Thermal.ExchangeBox Thermal.Pure Thermal.Mixing Thermal.Grid Thermal.WeakLimit

namespace Thermal.BalanceGap

variable {I : Type} [DecidableEq I] (P Q : Pair I) (g : I → Config I → ℝ)
    (A : Finset I) {β G C t : ℝ}

def gainTest (β t : ℝ) (x : Config I) :=
  ∑ i ∈ A, (rowGain P Q i x + t * charge Q β g i x)

def boundaryCost := 5 * (leak P A + leak Q A) / 2

theorem conditional (η : Config I) (temp : 0 < β) (nonneg : 0 ≤ t)
    (size : ∀ i x, g i x ∈ Set.Icc 0 G)
    (osc : ∀ i x, total Q β g A x - total Q β g A (Specification.flip i x) ≤ C) :
    Gibbs.free β (freeScore P A) + resample P β A (gainTest P Q g A β t) η ≤
      Gibbs.free β (freeScore Q A) + A.card * (β * max C 0 * G * t^2) + boundaryCost P Q A := by
  let p := pinnedScore P A η
  let q := pinnedScore Q A η
  let k := tilt Q β g A η t
  have hp (y) : |p y - freeScore P A y| ≤ leak P A := by
    simpa only [inside_patch] using! inside_error P A (patch A η y)
  have hq (y) : |q y - freeScore Q A y| ≤ leak Q A := by
    simpa only [inside_patch] using! inside_error Q A (patch A η y)
  have fp := (abs_le.mp (Grid.free_lipschitz p _ temp hp)).1
  have fq := (abs_le.mp (Grid.free_lipschitz q _ temp hq)).2
  let d := 3 * (leak P A + leak Q A) / 2
  have bound (y) : gainTest P Q g A β t (patch A η y) ≤ k y - p y + d := by
    have s := row_gain_bound P Q A (patch A η y)
    rw [gain,inside_patch,inside_patch] at s
    unfold k tilt gainTest total d
    rw [sum_add_distrib,← mul_sum]
    change _ ≤ q y + _ - p y + _
    linarith only [s,(abs_le.mp (hp y)).2,(abs_le.mp (hq y)).1]
  have a : resample P β A (gainTest P Q g A β t) η ≤ Gibbs.avg β p (fun y => k y - p y + d) := by
    simp only [resample,weights]
    exact Gibbs.mono β p bound
  rw [Gibbs.add,Gibbs.const] at a
  have w := cost Q g A η temp nonneg size osc
  change Gibbs.free β k ≤ Gibbs.free β q + _ at w
  unfold boundaryCost
  unfold d at a
  linarith only [a,fp,fq,w,Gibbs.support β p k temp]

theorem continuous_test (β t : ℝ) (cg : ∀ i, Continuous (g i)) (i : I) :
    Continuous (fun x => rowGain P Q i x + t * charge Q β g i x) :=
  (((continuous_row P i).sub (continuous_row Q i)).div_const _).add
    (continuous_const.mul (((cg i).comp (continuous_flip i)).sub
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_row Q i))).mul (cg i))))

theorem block [Countable I] {μ : Law I} {a : ℝ} (law : IsGibbs P β μ)
    (temp : 0 < β) (nonneg : 0 ≤ t)
    (cg : ∀ i, Continuous (g i)) (size : ∀ i x, g i x ∈ Set.Icc 0 G)
    (osc : ∀ i x, total Q β g A x - total Q β g A (Specification.flip i x) ≤ C)
    (lower : ∀ i, a ≤ ∫ x, (rowGain P Q i x + t * charge Q β g i x) ∂(μ : Measure (Config I))) :
    Gibbs.free β (freeScore P A) + A.card * a ≤
      Gibbs.free β (freeScore Q A) + A.card * (β * max C 0 * G * t^2) + boundaryCost P Q A := by
  let f := gainTest P Q g A β t
  have h : A.card * a ≤ ∫ x, f x ∂(μ : Measure (Config I)) := by
    unfold f gainTest
    rw [integral_finsetSum A (fun i _ => (continuous_test P Q g β t cg i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := A) fun i _ => lower i
  have cont : Continuous f := continuous_finsetSum _ fun i _ => continuous_test P Q g β t cg i
  rw [law _ _ cont] at h
  rw [add_comm,← le_sub_iff_add_le]
  apply h.trans
  refine (integral_mono
    ((continuous_resample P β A cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const _) (fun x => le_sub_iff_add_le.mpr
      ((add_comm _ _).le.trans (conditional P Q g A x temp nonneg size osc)))).trans ?_
  rw [integral_const,probReal_univ,one_smul]

theorem limit {d : ℕ} [NeZero d] {s J K a : ℝ} (hs : (d:ℝ) < s)
    (g : Site d → Config (Site d) → ℝ)
    {μ : Law (Site d)} (law : IsGibbs (inversePower hs J) β μ)
    (temp : 0 < β) (nonneg : 0 ≤ t)
    (cg : ∀ i, Continuous (g i)) (size : ∀ i x, g i x ∈ Set.Icc 0 G)
    (osc : ∀ A i x, total (inversePower hs K) β g A x -
      total (inversePower hs K) β g A (Specification.flip i x) ≤ C)
    (lower : ∀ i, a ≤ ∫ x, (rowGain (inversePower hs J) (inversePower hs K) i x +
      t * charge (inversePower hs K) β g i x) ∂(μ : Measure (Config (Site d)))) :
    pressureLimit d s J β 0 + a ≤ pressureLimit d s K β 0 + β * max C 0 * G * t^2 := by
  have right := ((free_limit hs K temp).add_const (β * max C 0 * G * t^2)).add
    ((((leak_limit hs J).add (leak_limit hs K)).const_mul 5).div_const 2)
  rw [add_zero,mul_zero,zero_div,add_zero] at right
  apply le_of_tendsto_of_tendsto ((free_limit hs J temp).add_const a) right
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n positive
  have h := block _ _ g (ExchangeBox.cube d n) law temp nonneg cg size (osc _) lower
  have c : (ExchangeBox.cube d n).card = Fintype.card (Box d n) := by
    simpa using (Fintype.card_congr (index d n)).symm
  have z : (Fintype.card (Box d n) : ℝ) ≠ 0 := by rw [Grid.count]; positivity
  rw [c,boundaryCost] at h
  have b := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card (Box d n)))
  rw [add_div,mul_div_cancel_left₀ _ z,add_div,add_div,mul_div_cancel_left₀ _ z,
    div_right_comm _ (2:ℝ),mul_div_assoc,add_div] at b
  exact b

end Thermal.BalanceGap
