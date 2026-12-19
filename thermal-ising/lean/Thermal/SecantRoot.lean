module

public import Thermal.Cutoff

/-!
# Tuning a crossing by a contraction on the strip

The fixed point equation is z = p₀(z) - p₁(z) for the two pressures
relative to their respective reference patterns. Small slopes of
secants suffice, including at nondifferentiable points.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Thermal.SecantRoot

def strip (x r : ℝ) := Icc (x-r) (x+r)

theorem mem {x r y : ℝ} : y ∈ strip x r ↔ |y-x| ≤ r := by
  rw [strip,mem_Icc,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

theorem center {r : ℝ} (v : 0 ≤ r) (x : ℝ) : x ∈ strip x r := by
  simpa [mem] using v

theorem root {T : ℝ → ℝ} {x r d : ℝ} (a : d ≤ r) (b : |T x - x| ≤ d/2)
    (c : ∀ y ∈ strip x r, ∀ z ∈ strip x r, |T y - T z| ≤ |y-z|/2) :
    ∃ w, |w-x| ≤ d ∧ T w = w ∧ ∀ y ∈ strip x r, T y = y → y = w := by
  have z : 0 ≤ d := by linarith only [b,abs_nonneg (T x - x)]
  have i : strip x d ⊆ strip x r := fun _ h => mem.mpr ((mem.mp h).trans a)
  have cont : ContinuousOn T (strip x d) := by
    refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
    intro y p t q
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    exact (c y (i p) t (i q)).trans (half_le_self (abs_nonneg _))
  have maps (y : ℝ) (p : y ∈ strip x d) : T y ∈ strip x d := by
    apply mem.mpr
    refine (abs_sub_le _ (T x) _).trans ?_
    linarith only [c y (i p) x (center (z.trans a) x),b,mem.mp p]
  have l : x-d ≤ x+d := by linarith
  have j : 0 ∈ Icc ((x-d)-T (x-d)) ((x+d)-T (x+d)) :=
    ⟨sub_nonpos.mpr (maps _ (left_mem_Icc.mpr l)).1,sub_nonneg.mpr (maps _ (right_mem_Icc.mpr l)).2⟩
  obtain ⟨w,p,g⟩ := intermediate_value_Icc l (continuousOn_id.sub cont) j
  have k : T w = w := (sub_eq_zero.mp g).symm
  refine ⟨w,mem.mp p,k,fun y t f => ?_⟩
  have h := c y t w (i p)
  rw [f,k] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [h]))

def radius (n : ℕ) : ℝ := 1 / ((n+1:ℕ):ℝ)

def step (e : ℝ) (n : ℕ) : ℝ := 4*e/((n+1:ℕ):ℝ)^2

theorem positive (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem fits {e : ℝ} (a : 4*e ≤ 1) (n : ℕ) : step e n ≤ radius n := by
  have h : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  unfold step radius
  rw [pow_two,← div_div]
  exact div_le_div_of_nonneg_right (div_le_one_of_le₀ (a.trans h) (by positivity)) (by positivity)

theorem telescope {e : ℝ} (a : 0 ≤ e) (n : ℕ) :
    step e n ≤ 8*e*radius n - 8*e*radius (n+1) := by
  unfold step radius
  push_cast
  field_simp
  nlinarith only [mul_nonneg a (Nat.cast_nonneg (α := ℝ) n)]

theorem later {e : ℝ} (a : 0 ≤ e) {z : ℕ → ℝ}
    (bound : ∀ n, |z (n+1) - z n| ≤ step e n) (n m : ℕ) (h : n ≤ m) :
    |z m - z n| ≤ 8*e*radius n - 8*e*radius m := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    refine (abs_sub_le _ (z m) _).trans ?_
    linarith only [ih,(bound m).trans (telescope a m)]

theorem walk {e : ℝ} (a : 0 ≤ e) (small : 8*e ≤ 1)
    {good : ℕ → ℝ → Prop} (start : good 0 0)
    (advance : ∀ n x, good n x → |x| ≤ 1 →
      ∃ y, good (n+1) y ∧ |y-x| ≤ step e n) :
    ∃ (z : ℕ → ℝ) (w : ℝ), z 0 = 0 ∧ (∀ n, good n (z n)) ∧
      (∀ n, |z (n+1) - z n| ≤ step e n) ∧ Tendsto z atTop (𝓝 w) ∧
      |w| ≤ 8*e ∧ ∀ n, |w - z n| ≤ 8*e*radius n := by
  let A (n : ℕ) := {x : ℝ // good n x ∧ |x| ≤ 8*e - 8*e*radius n}
  let base : A 0 := ⟨0,start,by simp [radius]⟩
  have cost (n : ℕ) : 0 ≤ 8*e*radius n := mul_nonneg (by positivity) (positive n).le
  have next (n : ℕ) (x : A n) : ∃ y : A (n+1), |y.val-x.val| ≤ step e n := by
    obtain ⟨y,g,b⟩ := advance n x.val x.2.1 (by linarith only [x.2.2,cost n,small])
    have h : |y| ≤ 8*e - 8*e*radius (n+1) := by
      linarith only [abs_sub_le y x.val 0,x.2.2,b,telescope a n,
        show |y-0| = |y| by simp,show |x.val-0| = |x.val| by simp]
    exact ⟨⟨y,g,h⟩,b⟩
  let chain : (n : ℕ) → A n := Nat.rec base (fun n x => (next n x).choose)
  let z (n : ℕ) := (chain n).val
  have bound (n : ℕ) : |z (n+1) - z n| ≤ step e n := (next n (chain n)).choose_spec
  have tail (n m : ℕ) (h : n ≤ m) : |z m - z n| ≤ 8*e*radius n :=
    (later a bound n m h).trans (sub_le_self _ (cost m))
  have limit : Tendsto radius atTop (𝓝 0) := by
    unfold radius
    simpa using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have seq : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0' (fun n => 8*e*radius n) ?_ ?_
    · intro n m h
      rw [Real.dist_eq,abs_sub_comm]
      exact tail n m h
    · simpa using limit.const_mul (8*e)
  obtain ⟨w,p⟩ := cauchySeq_tendsto_of_complete seq
  have dist (n : ℕ) : |w - z n| ≤ 8*e*radius n :=
    le_of_tendsto (p.sub_const (z n)).abs ((eventually_ge_atTop n).mono (tail n))
  refine ⟨z,w,rfl,fun n => (chain n).2.1,bound,p,?_,dist⟩
  simpa [show z 0 = 0 from rfl,radius] using dist 0

end Thermal.SecantRoot
