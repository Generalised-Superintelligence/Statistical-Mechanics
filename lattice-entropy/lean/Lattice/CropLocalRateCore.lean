module

public import Lattice.CropLimitBox
public import Lattice.CropTransfer
public import Lattice.PatternDyadic

/-! Quantitative stencil estimates uniformly across valid box widths. -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Real
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
open Lattice.Pattern Lattice.CropBox
open Continuum.WidthOperator
open Continuum.Directions Continuum.SpectralBody

namespace Lattice.CropLocalRate

variable {d : Type*} [Fintype d]

def radius (d : Type*) [Fintype d] (n : ℕ) : ℝ := (4*(Fintype.card d:ℝ)+1)*(n:ℝ)

def price (d : Type*) [Fintype d] (U V : ℝ) : ℝ :=
  U*V*(4:ℝ)^Fintype.card d*((4:ℝ)^Fintype.card d+1)^2*(4*(Fintype.card d:ℝ)+1)^2

theorem radius_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ radius d n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold radius
  calc
    _ ≤ 4*(Fintype.card d:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card d)]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h

theorem price_nonneg {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) : 0 ≤ price d U V := by
  unfold price
  positivity

theorem rect_card_max (n : ℕ) {w : d → ℝ} (hw : Valid w) :
    ((rect n w).card:ℝ) ≤ (4:ℝ)^Fintype.card d*(n:ℝ)^Fintype.card d := by
  have h := Lattice.CropLimit.rect_card_bound n w (fun i => (hw i).1)
  have p : (∏ i : d, w i) ≤ (4:ℝ)^Fintype.card d := by
    calc
      _ ≤ ∏ _ : d, (4:ℝ) := Finset.prod_le_prod₀ (fun i _ => (hw i).1) (fun i _ => (hw i).2)
      _ = _ := by simp
  exact h.trans ((mul_le_mul_of_nonneg_left p (by positivity)).trans_eq (mul_comm _ _))

theorem rect_radius (n : ℕ) {w : d → ℝ} (hw : Valid w)
    {a : Grid d} (ha : a ∈ rect n w) : ‖vec a‖ ≤ radius d n := by
  have hc (i : d) : 0 ≤ (a i:ℝ) ∧ (a i:ℝ) ≤ 4*(n:ℝ) := by
    have h := (Lattice.CropLimit.mem_rect n w a).mp ha i
    refine ⟨by exact_mod_cast h.1,?_⟩
    have hfloor : (a i:ℝ) ≤ (⌊(n:ℝ)*w i⌋:ℤ) := by exact_mod_cast h.2.le
    exact (hfloor.trans (Int.floor_le _)).trans
      ((mul_le_mul_of_nonneg_left (hw i).2 (by positivity)).trans_eq (mul_comm _ _))
  have hl : ‖vec a‖ ≤ (Fintype.card d:ℝ)*(4*(n:ℝ)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ (Fintype.card d:ℝ)*(4*(n:ℝ)) by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (a i:ℝ)^2) ≤ _
    have hd : (Fintype.card d:ℝ) ≤ (Fintype.card d:ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast Nat.le_mul_self (Fintype.card d)
    calc
      _ ≤ ∑ _ : d, (4*(n:ℝ))^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (hc i).1 (hc i).2 2
      _ = (Fintype.card d:ℝ)*(4*(n:ℝ))^2 := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans_eq (by ring)
  exact hl.trans (by unfold radius; nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem cap_rect (q : Finset (Grid d) → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (cap : ∀ A, |q A| ≤ V*A.card) (n : ℕ) (w : d → ℝ) (T : Finset (Grid d))
    (hT : T ⊆ rect n w) : |q T| ≤ V*(rect n w).card :=
  (cap T).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hT) hV)

theorem stencil_price {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    {n : ℕ} (hn : 1 ≤ n) {w : d → ℝ} (hw : Valid w) :
    U*(V*(rect n w).card)*(((rect n w).card:ℝ)+1)^2*(radius d n)^2 ≤
      price d U V*(n:ℝ)^(3*Fintype.card d+2:ℕ) := by
  have hnp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpow : 1 ≤ (n:ℝ)^Fintype.card d := one_le_pow₀ hnp
  have hcard := rect_card_max n hw
  have hsum : ((rect n w).card:ℝ)+1 ≤ ((4:ℝ)^Fintype.card d+1)*(n:ℝ)^Fintype.card d := by
    rw [add_mul,one_mul]
    linarith
  calc
    _ ≤ U*(V*((4:ℝ)^Fintype.card d*(n:ℝ)^Fintype.card d))*
        (((4:ℝ)^Fintype.card d+1)*(n:ℝ)^Fintype.card d)^2*(radius d n)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard hV) hU)
        (pow_le_pow_left₀ (by positivity) hsum 2) (sq_nonneg _) (by positivity)
    _ = _ := by
      unfold radius price
      rw [pow_add,pow_mul]
      ring

theorem normalized_price {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    {n : ℕ} (hn : 1 ≤ n) {w : d → ℝ} (hw : Valid w) {z : ℝ} (hz : 0 < z) :
    (U*(V*(rect n w).card)*(((rect n w).card:ℝ)+1)^2*(radius d n)^2/z)/
        (n:ℝ)^Fintype.card d ≤
      price d U V*(n:ℝ)^(3*Fintype.card d+2:ℕ)/z := by
  have hp : 1 ≤ (n:ℝ)^Fintype.card d := one_le_pow₀ (by exact_mod_cast hn)
  exact (div_le_self (by positivity) hp).trans
    (div_le_div_of_nonneg_right (stencil_price hU hV hn hw) hz.le)

theorem mean_value (q : Finset (Grid d) → ℝ)
    (A : (d → ℝ) → Finset (Grid d)) (n : ℕ) (w : d → ℝ) :
    ShiftTrace.mean (fun B => value q B n w) A =
      ShiftTrace.mean (score q (rect n w) id) A/(n:ℝ)^Fintype.card d :=
  integral_div _ _

#print axioms normalized_price
end Lattice.CropLocalRate
