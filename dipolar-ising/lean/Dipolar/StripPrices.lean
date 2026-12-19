module

public import Dipolar.StripLinks

/-!
# The energy filter

Of the twenty-four entries in the three lists, only single
spins and diagonals across an interface can meet the cutoff.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal)
open Dipolar.TiedBackground Dipolar.ReversalEnergy
open Dipolar.OpenHamiltonian Dipolar.StripShape
open scoped Classical
open Dipolar.StripeStrip
open Dipolar.StencilReading (value)
open Dipolar.FirstBand (s)
open Dipolar.ExactPowers (scale down)
open Dipolar.StripLinks (price)
open Dipolar.StripEnumeration (catalog)
open Dipolar.LimitEnergy (spinCost)
namespace Dipolar.StripPrices

def charge (u : ℕ) (A : Finset Site) : ℤ :=
  A.card * (1860000000:ℤ) + 2 * ∑ i ∈ A, ∑ j ∈ A, price u i j

def low (u : ℕ) (t : List ℕ) :=
  t = [1] ∨ (u ≠ 1 ∧ (t = [1,2] ∨ t = [2,1]))

instance (u : ℕ) (t : List ℕ) : Decidable (low u t) := by unfold low; infer_instance

def valid (u : ℕ) :=
  (catalog u).all (fun t => decide (low u t ∨ 2400000000 < charge u (decode t)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checked {u : ℕ} (h : u < 3) : valid u = true := by
  interval_cases u <;> decide +kernel

variable {x y : Config} {W : Window} {R D : Finset Site}

theorem lower (v : pattern W x) (r : UniformField.constant (s 1) spinCost x)
    (g : Agrees D x y) (p : Site) (t : List ℕ) (b : reversal x y (place p (decode t))) :
    (charge (W.phase p.1) (decode t) : ℝ) ≤ scale * difference (s 1) D x y := by
  have e {i : Site} (h : i ∈ decode t) : 0 ≤ i.1 :=
    (mem_Ico.mp (mem_product.mp (mem_filter.mp h).1).1).1
  rw [FlipEnergy.translated r g p b,charge,mul_add,mul_left_comm (scale:ℝ) 2,
    mul_left_comm (scale:ℝ) (↑(decode t).card)]
  push_cast
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · norm_num [scale]
    linarith only [StripConstants.lower]
  simp only [mul_sum]
  exact sum_le_sum fun i a => sum_le_sum fun j c => StripLinks.bound v p (e a) (e c)

theorem only (v : pattern W x) (u : StripeLaw.optimal (s 1) 1 x)
    (r : UniformField.constant (s 1) spinCost x)
    (a : Agrees D x y) (b : reversal x y R) (n : R.Nonempty)
    (e : difference (s 1) D x y ≤ 12/5) :
    ∃ (p : Site) (t : List ℕ), low (W.phase p.1) t ∧ R = place p (decode t) := by
  obtain ⟨p,t,h,rfl⟩ := exhaust v u a b n e
  refine ⟨p,t,?_,rfl⟩
  have q := of_decide_eq_true (List.all_eq_true.mp (checked (W.bound _)) t h)
  have c := lower v r a p t b
  norm_num [scale] at c
  refine q.resolve_right (fun z => ?_)
  have o : (2400000000:ℝ) < charge (W.phase p.1) (decode t) := by exact_mod_cast z
  linarith only [e,c,o]

end Dipolar.StripPrices
