module

public import Dipolar.QuarterTurn
public import Dipolar.ExactPowers

/-!
# An exact lower bound on the mixed symbol at (π/2, π/2)

Each monomial integrates to a single inverse three-halves power.
The integer certificate accounts for both signs of the coefficients.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.PlaneKernel Dipolar.ExactPowers Dipolar.QuarterTurn Dipolar.MixedSymbol
namespace Dipolar.QuarterIntegral

def series (l : List Term) (q : ℝ) := (l.map (fun e => (e.2:ℝ) * q^e.1)).sum

theorem monomial {n : ℕ} (h : 0 < n) :
    IntegrableOn (fun s => density s * exp (-s)^n) (Ioi 0) ∧
      (∫ s in Ioi 0, density s * exp (-s)^n) = power n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  simp_rw [← exp_nat_mul,mul_neg]
  constructor
  · have a := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (3:ℝ)/2 - 1)
      (by norm_num) (by norm_num) p
    simpa only [IntegrableOn,density,div_mul_eq_mul_div,rpow_one,neg_mul] using a.div_const gamma
  · simp only [density,div_mul_eq_mul_div]
    rw [integral_div,integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) p,
      gamma,mul_div_cancel_right₀ _ (Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/2)).ne',
      power,one_div,Real.inv_rpow p.le,Real.rpow_neg p.le]

theorem integrate (l : List Term) (h : ∀ e ∈ l, 0 < e.1) :
    IntegrableOn (fun s => density s * series l (exp (-s))) (Ioi 0) ∧
      (∫ s in Ioi 0, density s * series l (exp (-s))) = value l := by
  induction l with
  | nil => simp [series,value,IntegrableOn]
  | cons e l ih =>
    obtain ⟨hi,he⟩ := monomial (h e (List.mem_cons_self ..))
    obtain ⟨i,b⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have a (s : ℝ) : density s * series (e::l) (exp (-s)) =
        (e.2:ℝ) * (density s * exp (-s)^e.1) + density s * series l (exp (-s)) := by
      simp [series,mul_add,mul_left_comm]
    simp_rw [a]
    refine ⟨(hi.const_mul _).add i,?_⟩
    rw [integral_add (hi.const_mul _) i,integral_const_mul,he,b]
    simp [value]

def terms : List Term :=
  [(2,4), (5,-16), (8,16), (10,8), (13,-16), (19,16), (20,-16), (22,-8), (23,16),
   (26,4), (29,-16), (35,16), (37,-16), (38,-8), (40,32), (46,-32), (49,16)]

set_option maxHeartbeats 1000000 in
theorem expand (q : ℝ) : series terms q = tangent q * (2*lower q - tangent q) := by
  norm_num [series,terms,tangent,lower]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_floor : 654/1000 < value terms := by
  have a : 654000000 < certificate terms := by decide +kernel
  have b := bound terms
  have c : (654000000:ℝ) < certificate terms := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

theorem quarter : 654/1000 < symbol (π/2) (π/2) := by
  have p : ∀ e ∈ terms, 0 < e.1 := by simp [terms]
  obtain ⟨i,e⟩ := integrate _ p
  rw [representation]
  refine lt_of_lt_of_le exact_floor (e ▸ ?_ : value terms ≤ _)
  apply integral_mono_ae i (MixedSymbol.integrable _ _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  rw [factorization hs,← sq,expand]
  exact mul_le_mul_of_nonneg_left (minorant hs) (density_nn hs)

end Dipolar.QuarterIntegral
