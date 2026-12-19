module

public import Continuum.RenyiTransform

/-!
# Fractional endpoint weights from two pointwise bounds
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole (line re im)
open Continuum.LogisticResolvent (den R scale slope)
open Continuum.LogisticTransform (ray path)
namespace Continuum.ResolventWeight

def weight (q t : ℝ) := (t*(1-t))^(q-1)

def loss (w : ℝ) := (Real.cos (w/2)^2)⁻¹

variable {t q w : ℝ}

theorem both (k : t ∈ Ioo (0:ℝ) 1) : 0 < t*(1-t) := mul_pos k.1 (sub_pos.mpr k.2)

theorem positive (k : t ∈ Ioo (0:ℝ) 1) (q : ℝ) : 0 < weight q t :=
  Real.rpow_pos_of_pos (both k) _

theorem crude (k : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    Real.exp x / scale x t ^ 2 ≤ (t*(1-t))⁻¹ := by
  rw [← one_div,div_le_div_iff₀ (sq_pos_of_pos
    (LogisticResolvent.scale_pos (Ioo_subset_Icc_self k) x)) (both k)]
  have p := mul_pos (sub_pos.mpr k.2) (Real.exp_pos x)
  unfold scale
  nlinarith only [mul_pos k.1 p,sq_nonneg t,sq_nonneg ((1-t)*Real.exp x)]

theorem vertical (k : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    Real.exp x / scale x t ^ 2 ≤ Real.exp |x| := by
  have d := LogisticResolvent.scale_pos (Ioo_subset_Icc_self k) x
  rcases le_total 0 x with l|l
  · rw [abs_of_nonneg l]
    have s : 1 ≤ scale x t := by
      unfold scale
      nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_exp l) (sub_pos.mpr k.2).le]
    exact div_le_self (Real.exp_nonneg _) (one_le_pow₀ s)
  rw [abs_of_nonpos l,Real.exp_neg,← one_div,div_le_div_iff₀ (sq_pos_of_pos d) (Real.exp_pos _),
    one_mul,← sq]
  have s : Real.exp x ≤ scale x t := by
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr l) k.1.le]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) s 2

theorem balance (k : t ∈ Ioo (0:ℝ) 1) (x : ℝ) (p : q ∈ Icc (0:ℝ) 1) :
    Real.exp x / scale x t ^ 2 ≤ Real.exp (q * |x|) * weight q t := by
  let r := Real.exp x / scale x t ^ 2
  have h : 0 < r := div_pos (Real.exp_pos _)
    (sq_pos_of_pos (LogisticResolvent.scale_pos (Ioo_subset_Icc_self k) x))
  have e : r = r^q * r^(1-q) := by rw [← Real.rpow_add h,add_sub_cancel,Real.rpow_one]
  refine e.le.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg h.le _) (Real.exp_nonneg _))
  · rw [mul_comm,Real.exp_mul]
    exact Real.rpow_le_rpow h.le (vertical k x) p.1
  rw [weight,← neg_sub 1 q,Real.rpow_neg (both k).le,← Real.inv_rpow (both k).le]
  exact Real.rpow_le_rpow h.le (crude k x) (sub_nonneg.mpr p.2)

theorem bound {z : ℂ} (k : t ∈ Ioo (0:ℝ) 1) (a : |z.im| ≤ w)
    (u : w < Real.pi) (p : q ∈ Icc (0:ℝ) 1) :
    ‖slope z t‖ ≤ loss w * (Real.exp (q * |z.re|) * weight q t) := by
  have d := LogisticResolvent.lower a u (Ioo_subset_Icc_self k)
  have c := LogisticResolvent.positive ((abs_nonneg _).trans a) u
  have m := LogisticResolvent.scale_pos (Ioo_subset_Icc_self k) z.re
  rw [LogisticResolvent.slope,norm_div,norm_pow,Complex.norm_exp]
  refine (div_le_div_of_nonneg_left (Real.exp_nonneg _) (sq_pos_of_pos (mul_pos c m))
    (pow_le_pow_left₀ (mul_pos c m).le d 2)).trans ?_
  rw [mul_pow,loss]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (balance k z.re p) (by positivity))
  simp only [div_eq_mul_inv,mul_inv]
  exact le_of_eq (by ring)

end Continuum.ResolventWeight
