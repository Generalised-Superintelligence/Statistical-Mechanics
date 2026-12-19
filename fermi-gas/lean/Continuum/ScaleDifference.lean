module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Recovering two coefficients from mixed differences of scale

A summable error for doubling alone could leave a periodic function
of log size. Mixed differences at arbitrary fixed scales exclude that
possibility. Only the estimate at (2,2) enters the error constant.
-/

@[expose] public section
noncomputable section
open Filter Real Topology
namespace Continuum.ScaleDifference

def step (F : ℝ → ℝ) (a x : ℝ) := F (x*a) - F x
def dyadic (x : ℝ) (n : ℕ) := (2:ℝ)^n*x

def bounded (F : ℝ → ℝ) := ∃ M, ∀ x : ℝ, 1 ≤ x → x ≤ 2 → |F x| ≤ M
def mixed (F : ℝ → ℝ) := ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
  ∃ C : ℝ, ∀ x, 1 ≤ x → |step (step F a) b x| ≤ C/x

variable {F : ℝ → ℝ} {x a b C : ℝ}

theorem large (p : 1 ≤ x) : Tendsto (dyadic x) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    (zero_lt_one.trans_le p)

theorem ge (p : 1 ≤ x) (n : ℕ) : 1 ≤ dyadic x n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) p

theorem decay (d : ∀ y, 1 ≤ y → |F y| ≤ C/y) (p : 1 ≤ x) :
    Tendsto (fun n => F (dyadic x n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ ((tendsto_const_nhds (x := C)).div_atTop (large p))
  intro n
  rw [Real.norm_eq_abs]
  exact d _ (ge p n)

theorem geometric (d : ∀ y, 1 ≤ y → |step F 2 y| ≤ C/y) (p : 1 ≤ x) :
    ∀ n : ℕ, dist (F (dyadic x n)) (F (dyadic x (n+1))) ≤ (C/x)*(1/2:ℝ)^n := by
  intro n
  rw [dist_comm,Real.dist_eq,show dyadic x (n+1) = dyadic x n * 2 by unfold dyadic; ring]
  have v := zero_lt_one.trans_le p
  refine (d _ (ge p n)).trans (le_of_eq ?_)
  unfold dyadic
  rw [div_pow,one_pow]
  field_simp

theorem converge (d : ∀ y, 1 ≤ y → |step F 2 y| ≤ C/y) (p : 1 ≤ x) :
    ∃ w, Tendsto (fun n => F (dyadic x n)) atTop (𝓝 w) ∧ |F x-w| ≤ 2*C/x := by
  have r : (1/2:ℝ) < 1 := by norm_num
  obtain ⟨w,h⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ r (geometric d p))
  have k := dist_le_of_le_geometric_of_tendsto _ _ r (geometric d p) h 0
  rw [Real.dist_eq,show dyadic x 0 = x by simp [dyadic]] at k
  exact ⟨w,h,k.trans (le_of_eq (by ring))⟩

theorem slope (m : mixed F) (d : ∀ y, 1 ≤ y → |step (step F 2) 2 y| ≤ C/y) :
    ∃ v, ∀ x, 1 ≤ x → |step F 2 x-v| ≤ 2*C/x := by
  obtain ⟨v,h,_⟩ := converge d le_rfl
  refine ⟨v,fun x p => ?_⟩
  obtain ⟨w,r,l⟩ := converge d p
  obtain ⟨B,g⟩ := m 2 x (by norm_num) p
  have t := (decay g le_rfl).add h
  simp only [step,sub_add_cancel,zero_add,dyadic,mul_one] at t
  exact (tendsto_nhds_unique r t) ▸ l

theorem remove_log (A : ℝ) (m : mixed F) :
    mixed (fun x => F x-A*log x) := by
  intro a b u v
  obtain ⟨M,l⟩ := m a b u v
  refine ⟨M,fun x p => ?_⟩
  have k := zero_lt_one.trans_le p
  have t := zero_lt_one.trans_le u
  have s := zero_lt_one.trans_le v
  refine (le_of_eq (congrArg abs ?_)).trans (l x p)
  simp only [step,log_mul (mul_pos k s).ne' t.ne',log_mul k.ne' t.ne',log_mul k.ne' s.ne']
  ring

theorem limit_mixed (m : mixed F) {g : ℝ → ℝ}
    (r : ∀ x, 1 ≤ x → Tendsto (fun n => F (dyadic x n)) atTop (𝓝 (g x)))
    (u : 1 ≤ a) (v : 1 ≤ b) : g (a*b) = g a + g b - g 1 := by
  obtain ⟨M,l⟩ := m a b u v
  have t := ((r (a*b) (one_le_mul_of_one_le_of_one_le u v)).sub (r b v)).sub
    ((r a u).sub (r 1 le_rfl))
  have k : g (a*b) - g b - (g a - g 1) = 0 := by
    refine tendsto_nhds_unique t ((decay l le_rfl).congr fun n => ?_)
    simp only [step,dyadic,mul_one,show (2:ℝ)^n*b*a = 2^n*(a*b) by ring]
  linarith only [k]

theorem propagate {g : ℝ → ℝ} (period : ∀ y, 1 ≤ y → g (y*2) = g y)
    (m : ∀ a b, 1 ≤ a → 1 ≤ b → g (a*b) = g a + g b - g 1)
    (bnd : bounded g) (p : 1 ≤ x) : g x = g 1 := by
  obtain ⟨M,q⟩ := bnd
  have bound (y : ℝ) (hy : 1 ≤ y) : |g y| ≤ M := by
    obtain ⟨n,l,r⟩ := exists_nat_pow_near hy (by norm_num : (1:ℝ) < 2)
    let z := y/2^n
    have a : 1 ≤ z := (one_le_div (by positivity)).mpr l
    have b : z ≤ 2 := by
      apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
      rw [mul_comm,← pow_succ]
      exact r.le
    have h (k : ℕ) : g (z*2^k) = g z := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,← mul_assoc,period _ (one_le_mul_of_one_le_of_one_le a
          (one_le_pow₀ (by norm_num))),ih]
    have l := h n
    rw [show z*2^n = y from div_mul_cancel₀ _ (by positivity)] at l
    exact l.symm ▸ q z a b
  have pow (n : ℕ) : g (x^n)-g 1 = n*(g x-g 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,m _ _ (one_le_pow₀ p) p,Nat.cast_succ]
      linarith only [ih]
  by_contra ne
  have k := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,e⟩ := exists_nat_gt ((M+M)/|g x-g 1|)
  have d := (abs_sub ..).trans (add_le_add (bound _ (one_le_pow₀ (n := n) p)) (bound 1 le_rfl))
  rw [pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at d
  exact (not_le_of_gt ((div_lt_iff₀ k).mp e)) d

theorem constant (m : mixed F) (bnd : bounded F)
    (d : ∀ y, 1 ≤ y → |step F 2 y| ≤ C/y) :
    ∃ D, ∀ x, 1 ≤ x → |F x-D| ≤ 2*C/x := by
  have h (x : ℝ) : ∃ w, 1 ≤ x →
      Tendsto (fun n => F (dyadic x n)) atTop (𝓝 w) ∧ |F x-w| ≤ 2*C/x := by
    by_cases p : 1 ≤ x
    · obtain ⟨w,l⟩ := converge d p
      exact ⟨w,fun _ => l⟩
    exact ⟨0,fun y => False.elim (p y)⟩
  choose g r using h
  have k (x : ℝ) (p : 1 ≤ x) := (r x p).1
  have t (x : ℝ) (p : 1 ≤ x) : g (x*2) = g x := by
    refine tendsto_nhds_unique (k _ (by linarith only [p]))
      (((k x p).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_)
    simp only [Function.comp_apply,dyadic]
    congr 1
    ring
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (d 1 le_rfl)
  have z : bounded g := by
    obtain ⟨M,v⟩ := bnd
    refine ⟨M+2*C,fun x p u => ?_⟩
    have e := ((r x p).2).trans (div_le_self (by positivity) p)
    linarith only [v x p u,(abs_sub_abs_le_abs_sub (g x) (F x)).trans
      ((abs_sub_comm ..).le.trans e)]
  refine ⟨g 1,fun x p => ?_⟩
  rw [← propagate t (fun a b => limit_mixed m k) z p]
  exact (r x p).2

theorem expansion (m : mixed F) (bnd : bounded F)
    (d : ∀ y, 1 ≤ y → |step (step F 2) 2 y| ≤ C/y) :
    ∃ A D, ∀ x, 1 ≤ x → |F x - (A*log x + D)| ≤ 4*C/x := by
  obtain ⟨v,k⟩ := slope m d
  let A := v/log 2
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have t : A * log 2 = v := div_mul_cancel₀ _ l.ne'
  let G := fun y => F y - A*log y
  have b : bounded G := by
    obtain ⟨M,h⟩ := bnd
    refine ⟨M+|A| * log 2,fun x p q => (abs_sub ..).trans (add_le_add (h x p q) ?_)⟩
    rw [abs_mul,abs_of_nonneg (log_nonneg p)]
    exact mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le p) q) (abs_nonneg _)
  have z (x : ℝ) (p : 1 ≤ x) : |step G 2 x| ≤ 2*C/x := by
    refine (le_of_eq (congrArg abs ?_)).trans (k x p)
    simp only [step,G,log_mul (zero_lt_one.trans_le p).ne' (by norm_num : (2:ℝ) ≠ 0),mul_add,t]
    ring
  obtain ⟨D,r⟩ := constant (remove_log A m) b z
  refine ⟨A,D,fun x p => ?_⟩
  rw [← sub_sub]
  exact (r x p).trans (le_of_eq (by ring))

end Continuum.ScaleDifference
