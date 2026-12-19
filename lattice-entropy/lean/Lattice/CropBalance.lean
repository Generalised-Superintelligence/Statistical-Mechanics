module

public import Continuum.BoxLocalization

/-!
# Balancing the truncation radius against the sampling error
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
namespace Lattice.CropBalance

variable {η β C B : ℝ}

/-- The integer radius works simultaneously for local truncation and finite-stencil errors. -/
theorem select (m : ℕ) (hη : 0 < η) (hβ : 0 < β) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∃ n : ℕ, 1 ≤ n ∧
      C/(n:ℝ)^η + B*(n:ℝ)^m/L^β ≤ K/L^δ := by
  let γ := β / (η + (m:ℝ))
  have hg : 0 < γ := by unfold γ; positivity
  have hor : γ*(m:ℝ) + γ*η = β := by
    have hd : 0 < η + (m:ℝ) := by positivity
    rw [← mul_add, add_comm (m:ℝ),show γ = β / (η+(m:ℝ)) from rfl,div_mul_cancel₀ _ hd.ne']
  refine ⟨γ*η,C+B*(2:ℝ)^m,mul_pos hg hη,by positivity,?_⟩
  intro L hL
  have lp := zero_lt_one.trans_le hL
  let n : ℕ := ⌈L^γ⌉₊
  have hl : 1 ≤ L^γ := Real.one_le_rpow hL hg.le
  have hn : L^γ ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 2*L^γ := by
    dsimp [n]
    linarith [(Nat.ceil_lt_add_one (zero_le_one.trans hl)).le]
  refine ⟨n,by exact_mod_cast hl.trans hn,?_⟩
  rw [add_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_left hc (by positivity)
    rw [Real.rpow_mul lp.le]
    exact Real.rpow_le_rpow (by positivity) hn hη.le
  · refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _) hb)
      (by positivity : 0 ≤ L^β)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast lp.le,← hor,Real.rpow_add lp]
    have p : 0 < L^(γ*(m:ℝ)) := by positivity
    field_simp

#print axioms select

/-- A size-doubling estimate with a limit at each fixed parameter becomes
a quantitative estimate uniform in that parameter. The quality of the
pointwise convergence never enters the constant. -/
theorem rate (m : ℕ) (hη : 0 < η) (hβ : 0 < β) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ (f : ℝ → ℝ) (a : ℝ), Tendsto f atTop (𝓝 a) →
      ∀ (F : ℝ → ℝ), (∀ L : ℝ, 1 ≤ L → ∀ n : ℕ, 1 ≤ n →
        max |f (2*L)-f L| (F L) ≤ C/(n:ℝ)^η+B*(n:ℝ)^m/L^β) →
      ∀ L : ℝ, 1 ≤ L → |f L-a| + F L ≤ K/L^δ := by
  obtain ⟨δ,K,p,q,u⟩ := select m hη hβ hc hb
  have g : 0 < 1-(2:ℝ)^(-δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos p))
  refine ⟨δ,K/(1-(2:ℝ)^(-δ))+K,p,by positivity,?_⟩
  intro f a h F w L hL
  have d (s : ℝ) (hs : 1 ≤ s) : max |f (2*s)-f s| (F s) ≤ K/s^δ := by
    obtain ⟨n,hn,v⟩ := u s hs
    exact (w s hs n hn).trans v
  have e {s : ℝ} (ps : 0 < s) (i : 1 ≤ 1*s) : |f (2*s)-f s| ≤ K*(1*s)^(-δ) := by
    rw [one_mul] at i ⊢
    rw [Real.rpow_neg ps.le,← div_eq_mul_inv]
    exact (le_max_left ..).trans (d s i)
  have t := Continuum.BoxLocalization.telescope h p zero_lt_one
    (zero_lt_one.trans_le hL) (by simpa using hL : 1 ≤ 1*L) e
  rw [one_mul, Real.rpow_neg (zero_le_one.trans hL),← div_eq_mul_inv] at t
  rw [add_div]
  exact add_le_add t ((le_max_right ..).trans (d L hL))

#print axioms rate

end Lattice.CropBalance
