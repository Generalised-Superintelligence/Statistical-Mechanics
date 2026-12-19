module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A differentiable pressure from the finite two-copy bound

The volume is indexed by a natural number. The scale R is fixed while taking
the volume limit. An ultrafilter selects supporting slopes simultaneously
at all fields. The response bound makes this selection continuous, hence
the derivative. No interchange of derivatives and volume limits is assumed.
-/

@[expose] public section
open Filter Topology Set
namespace Thermal.Response

def Supports (p m : ℝ → ℝ) : Prop :=
  ∀ x y, p x + (y - x) * m x ≤ p y

def Bound (m A : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ x y : ℝ,
    A R * (m y - m x)^2 ≤ K + 2 * R * (y - x) * (m y - m x)

private lemma slope_sandwich {p m : ℝ → ℝ} (h : Supports p m)
    {x y : ℝ} (xy : x ≠ y) :
    min (m x) (m y) ≤ slope p x y ∧ slope p x y ≤ max (m x) (m y) := by
  rw [slope_def_field]
  rcases lt_or_gt_of_ne xy with pos | neg
  · have hxy := sub_pos.mpr pos
    exact ⟨(min_le_left ..).trans ((le_div_iff₀ hxy).mpr (by linarith [h x y])),
      ((div_le_iff₀ hxy).mpr (by linarith [h y x])).trans (le_max_right ..)⟩
  · have hyx := sub_neg.mpr neg
    exact ⟨(min_le_right ..).trans ((le_div_iff_of_neg hyx).mpr (by linarith [h y x])),
      ((div_le_iff_of_neg hyx).mpr (by linarith [h x y])).trans (le_max_left ..)⟩

theorem derivative {p m : ℝ → ℝ} (support : Supports p m) (cont : Continuous m)
    (x : ℝ) : HasDerivAt p (m x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hx : Tendsto m (𝓝[≠] x) (𝓝 (m x)) := (cont.tendsto x).mono_left nhdsWithin_le_nhds
  have const : Tendsto (fun _ : ℝ => m x) (𝓝[≠] x) (𝓝 (m x)) := tendsto_const_nhds
  have low := const.min hx
  have high := const.max hx
  rw [min_self] at low
  rw [max_self] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (slope_sandwich support (Ne.symm hy)).1
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (slope_sandwich support (Ne.symm hy)).2

theorem continuous {m A : ℝ → ℝ} {K : ℝ} (unit : ∀ x, |m x| ≤ 1)
    (bound : Bound m A K) (large : ∀ c : ℝ, ∃ R > 0, c < A R) :
    Continuous m := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨R, r, big⟩ := large ((|K| + 4) / ε^2)
  have hA : 0 < A R := lt_trans (by positivity) big
  refine ⟨1 / R, by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have size : |m y - m x| ≤ 2 :=
    (abs_sub ..).trans (by linarith [unit y, unit x])
  have hsmall : R * |y - x| < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ r).mp hy
  have err : 2 * R * (y - x) * (m y - m x) ≤ 4 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos r, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left size (show 0 ≤ R * |y-x| by positivity)]
  by_contra! far
  have low := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le far 2) hA.le
  rw [sq_abs] at low
  linarith [(div_lt_iff₀ (by positivity : 0 < ε^2)).mp big, le_abs_self K, bound R r x y]

/-- All the finite input is at nonzero cut scale. The error need only vanish
at each such scale and the finite pressures need only converge pointwise. -/
theorem regular {p : ℕ → ℝ → ℝ} {m : ℕ → ℝ → ℝ} {P A : ℝ → ℝ}
    {K : ℝ} {err : ℝ → ℕ → ℝ}
    (limit : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (P x)))
    (support : ∀ n, Supports (p n) (m n)) (unit : ∀ n x, |m n x| ≤ 1)
    (large : ∀ c : ℝ, ∃ R > 0, c < A R)
    (vanish : ∀ R > 0, Tendsto (err R) atTop (𝓝 0))
    (estimate : ∀ n R, 0 < R → ∀ x y,
      A R * (m n y - m n x)^2 ≤ K + 2 * R * (y - x) * (m n y - m n x) + err R n) :
    ContDiff ℝ 1 P ∧ Bound (deriv P) A K := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let F : Filter ℕ := u
  have hF : F ≤ atTop := Ultrafilter.of_le _
  have : F.NeBot := by unfold F; infer_instance
  have extract (x : ℝ) : ∃ b : ℝ, |b| ≤ 1 ∧ Tendsto (fun n => m n x) F (𝓝 b) := by
    let v := u.map (fun n => m n x)
    have h : (v : Filter ℝ) ≤ 𝓟 (Icc (-1) 1) := by
      rw [le_principal_iff]
      exact mem_map.mpr (Eventually.of_forall fun n => abs_le.mp (unit n x))
    obtain ⟨b,hb,hb'⟩ := isCompact_Icc.ultrafilter_le_nhds v h
    exact ⟨b, abs_le.mpr hb, hb'⟩
  choose M mag conv using extract
  have lim (x) := (limit x).mono_left hF
  have hs : Supports P M := by
    intro x y
    exact le_of_tendsto_of_tendsto' ((lim x).add ((conv x).const_mul (y-x)))
      (lim y) (fun n => support n x y)
  have hb : Bound M A K := by
    intro R r x y
    have d := (conv y).sub (conv x)
    have right := (tendsto_const_nhds (x := K) |>.add
      (d.const_mul (2 * R * (y-x)))).add ((vanish R r).mono_left hF)
    rw [add_zero] at right
    exact le_of_tendsto_of_tendsto' ((d.pow 2).const_mul (A R)) right
      (fun n => estimate n R r x y)
  have hc := continuous mag hb large
  have hd := derivative hs hc
  have eq : deriv P = M := funext fun x => (hd x).deriv
  rw [contDiff_one_iff_deriv, eq]
  exact ⟨⟨fun x => (hd x).differentiableAt, hc⟩, hb⟩

end Thermal.Response
#print axioms Thermal.Response.regular
