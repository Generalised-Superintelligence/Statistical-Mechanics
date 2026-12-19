module

public import Continuum.Subdivision

/-!
# Directional first variation without a change of coordinates

The supremum of the normalized losses is their limit at the origin.
A single chord controls the error. An interior ball gives the same
constant for every direction in the unit ball.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open Continuum.Dilation Continuum.Overlap
namespace Continuum.FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} {v c : E} {t b : ℝ}

def slopes (μ : Measure E) (S : Set E) (v : E) :=
  (fun s : ℝ => loss μ S (s • v) / s) '' Ioi 0

def variation (μ : Measure E) (S : Set E) (v : E) := sSup (slopes μ S v)

def rate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) :=
  ((Module.finrank ℝ E:ℝ) + 1) / b

def remainder (μ : Measure E) (S : Set E) (b : ℝ) := rate E b * (rate E b * μ.real S)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem available (μ : Measure E) (S : Set E) (v : E) : (slopes μ S v).Nonempty :=
  ⟨_,1,zero_lt_one,rfl⟩

theorem slope_bound (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c+b • v ∈ S) (pb : 0 < b) :
    rate E b * μ.real S ∈ upperBounds (slopes μ S v) := by
  rintro _ ⟨s,p,rfl⟩
  change 0 < s at p
  rw [div_le_iff₀ p,rate]
  exact (linear_bound cv op fin hc hv pb p).trans_eq (by ring)

theorem upper_estimate (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c+b • v ∈ S) (pb : 0 < b) (pt : 0 < t) :
    loss μ S (t • v) ≤ t * variation μ S v ∧
      0 ≤ variation μ S v ∧ variation μ S v ≤ rate E b * μ.real S := by
  have lim := slope_bound cv op fin hc hv pb
  have q : loss μ S (t • v) / t ≤ variation μ S v :=
    le_csSup ⟨_,lim⟩ ⟨t,pt,rfl⟩
  rw [mul_comm]
  exact ⟨(div_le_iff₀ pt).mp q,(div_nonneg measureReal_nonneg pt.le).trans q,
    csSup_le (available _ _ _) lim⟩

theorem lower_estimate (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c+b • v ∈ S) (pt : 0 < t) (lt : t < b) :
    (1-t/b)^Module.finrank ℝ E * t * variation μ S v ≤ loss μ S (t • v) := by
  have den := mul_pos (pow_pos (sub_pos.mpr ((div_lt_one (pt.trans lt)).mpr lt))
    (Module.finrank ℝ E)) pt
  rw [mul_comm,← le_div_iff₀ den]
  apply csSup_le (available _ _ _)
  rintro _ ⟨s,p,rfl⟩
  rw [le_div_iff₀ den,mul_comm]
  exact Subdivision.compare cv op fin hc hv pt lt p

theorem quadratic (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c+b • v ∈ S) (pb : 0 < b) (pt : 0 < t) :
    |loss μ S (t • v) - t * variation μ S v| ≤ remainder μ S b * t^2 := by
  obtain ⟨upper,pv,q⟩ := upper_estimate cv op fin hc hv pb pt
  have pr : 0 < rate E b := by unfold rate; positivity
  rw [abs_of_nonpos (sub_nonpos.mpr upper),neg_sub]
  have low : (1 - rate E b * t) * t * variation μ S v ≤ loss μ S (t • v) := by
    by_cases lt : t < b
    · refine le_trans ?_ (lower_estimate cv op fin hc hv pt lt)
      apply mul_le_mul_of_nonneg_right _ pv
      apply mul_le_mul_of_nonneg_right _ pt.le
      have a := (div_lt_one pb).mpr lt
      have q := one_add_mul_le_pow (show -2 ≤ -(t/b) by linarith) (Module.finrank ℝ E)
      rw [← sub_eq_add_neg] at q
      rw [rate,div_mul_eq_mul_div,mul_div_assoc]
      linarith only [q,show 0 < t/b by positivity]
    · have one : 1 ≤ rate E b * t := by
        rw [rate,div_mul_eq_mul_div,le_div_iff₀ pb,one_mul]
        exact (le_of_not_gt lt).trans (le_mul_of_one_le_left pt.le (by simp))
      exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr one) pt.le) pv).trans measureReal_nonneg
  unfold remainder
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q pr.le) (sq_nonneg t)
  linarith only [low,m]

theorem derivative (cv : Convex ℝ S) (op : IsOpen S) (fin : μ S < ⊤)
    (hc : c ∈ S) (hv : c+b • v ∈ S) (pb : 0 < b) :
    Tendsto (fun t : ℝ => loss μ S (t • v) / t) (𝓝[>] 0) (𝓝 (variation μ S v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z : Tendsto (fun t : ℝ => remainder μ S b * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul (remainder μ S b)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin] with t pt
  change 0 < t at pt
  rw [Real.norm_eq_abs,div_sub' pt.ne',abs_div,abs_of_pos pt,div_le_iff₀ pt]
  rw [mul_assoc,← sq]
  exact quadratic cv op fin hc hv pb pt

end Continuum.FirstVariation
