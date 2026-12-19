module

public import Dipolar.HeatRange

/-!
# Rational enclosures for every jump at intermediate widths
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.TailMoments (width)
open Dipolar.WideScale Dipolar.ScaledMoment Dipolar.WideProfile Dipolar.WidePowers
open Dipolar.HermiteWeights Dipolar.ZeroMode Dipolar.PhysicalMix Dipolar.EdgeMean
open Dipolar.WideIntegrals
open Dipolar.WideEnclosure (C A loc)
open Dipolar.EdgeIntervals (unit Verified Table atIndex)
namespace Dipolar.MiddleTable

variable {h n : ℕ}

theorem satellite (h : ℕ) (w : 1 ≤ n) :
    0 ≤ H h n - C h n ∧ H h n - C h n ≤ (1/40) / (400:ℝ)^(n-1) := by
  have i := HermiteWeights.integrable h w
  have j := integral_add_compl ZeroMode.measurable i
  have e : H h n - C h n = ∫ p in centralᶜ, weighted (raw h n) p ∂law false := by
    rw [H,mean,← j]
    unfold C center
    ring
  rw [e]
  have mass0 : (∫ p in central, amplitude false p ∂law false) = 2 := by simpa using (power 0).2
  have total := integral_add_compl ZeroMode.measurable EdgeMean.mass.1
  rw [mass0,EdgeMean.mass.2] at total
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (s := centralᶜ) (valid false)] with p hp
    exact mul_nonneg hp.1.le (HermiteWeights.bounded h hp.2.1 hp.2.2 w).1
  · let u := 1/(400:ℝ)^(n-1)
    have b : (∫ p in centralᶜ, amplitude false p ∂law false) ≤ 1/40 := by
      linarith only [total,TransverseTail.first.2]
    apply le_trans _ (show (1/40)*u ≤ (1/40)/(400:ℝ)^(n-1) by unfold u;ring_nf;exact le_rfl)
    apply le_trans _ (mul_le_mul_of_nonneg_right b (by unfold u;positivity : 0 ≤ u))
    rw [← integral_mul_const]
    refine integral_mono_ae i.integrableOn (EdgeMean.mass.1.integrableOn.mul_const u) ?_
    filter_upwards [ae_restrict_of_ae (s := centralᶜ) (valid false),
      ae_restrict_of_ae off_center,ae_restrict_mem ZeroMode.measurable.compl] with p hp r c
    apply mul_le_mul_of_nonneg_left _ hp.1.le
    apply le_trans (EdgeIntervals.crude w hp.2.1 h)
    have g := pow_le_pow_left₀ hp.2.1.le (r c) (n-1)
    simpa only [div_pow,one_pow,u] using g

def eval : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a::l, r => a + r * eval l r

def m (h : ℕ) : ℚ := h + 1/2
def u (h n : ℕ) : ℚ := n / m h
def a (h n : ℕ) := 2 / u h n ^ 2 - eval f (u h n) / 100000
def b (h n : ℕ) := eval WideProfile.b (u h n) / 100000

def segment (h n : ℕ) : ℚ × ℚ :=
  if n ≤ h then
    ((a h n - 13/10000)/(m h)^2, (a h n + 13/10000)/(m h)^2 + (1/40)/400^(n-1))
  else
    let j := 2*h+1-n
    ((b h j - 41/100000*u h j)/(m h)^2, (b h j + 41/100000*u h j)/(m h)^2)

theorem ev (l : List ℤ) (s : ℚ) :
    (eval l s : ℝ) = Reciprocal.eval l s := by
  induction l with
  | nil => simp [eval,Reciprocal.eval]
  | cons i t ih => simp only [eval,Reciprocal.eval,Rat.cast_add,Rat.cast_intCast,
      Rat.cast_mul,ih]

theorem cast_m (h : ℕ) : (m h:ℝ) = width h := by norm_num [m,width]
theorem cast_u (h n : ℕ) : (u h n:ℝ) = loc h n := by
  rw [u,Rat.cast_div,Rat.cast_natCast,cast_m,loc]

theorem cast_a (h n : ℕ) : (a h n:ℝ) = A (loc h n) := by
  norm_num [a,A,F,ev,cast_u]
theorem cast_b (h n : ℕ) : (b h n:ℝ) = B (loc h n) := by
  norm_num [b,B,ev,cast_u]

theorem enclosed (t : 20 ≤ h) (p : 1 ≤ n) (q : n ≤ 2*h) :
    ((segment h n).1:ℝ) ≤ H h n ∧ H h n ≤ ((segment h n).2:ℝ) := by
  have d := sq_pos_of_pos (dim h)
  by_cases r : n ≤ h
  · have y := abs_le.mp (WideEnclosure.short_estimate t p r)
    have z := satellite h p
    simp only [segment,ite_eq_left r]
    push_cast
    rw [cast_a,cast_m]
    constructor
    · refine le_trans ((div_le_iff₀ d).mpr ?_) (sub_nonneg.mp z.1)
      linarith only [y.1]
    · refine le_trans (sub_le_iff_le_add'.mp z.2) (add_le_add_left ?_ _)
      apply (le_div_iff₀ d).mpr
      linarith only [y.2]
  have g := WideControl.long_error t (by omega : 1 ≤ 2*h+1-n) (by omega)
  rw [show 2*h+1-(2*h+1-n) = n by omega] at g
  simp only [segment,ite_eq_right r]
  push_cast
  rw [cast_b,cast_m,cast_u]
  constructor
  · apply (div_le_iff₀ d).mpr
    linarith only [(abs_le.mp g).1]
  · apply (le_div_iff₀ d).mpr
    linarith only [(abs_le.mp g).2]

def check (h n : ℕ) (z : Table) :=
  let e := segment h n
  let v := atIndex z n
  decide ((v.1:ℚ) ≤ unit * e.1 ∧ (unit:ℚ) * e.2 ≤ v.2)

def rows (h : ℕ) (z : Table) := (List.range (2*h)).all (fun i => check h (i+1) z)

theorem verified {z : Table} (t : 20 ≤ h) (c : rows h z = true) :
    Verified h z 0 := by
  refine ⟨by omega, fun x => ?_, fun n p q => ?_⟩
  · simpa only [Nat.cast_zero,zero_mul] using
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) unit) (StripeContact.positive (by omega : 1 ≤ h) x)
  have a := List.all_eq_true.mp c (n-1) (List.mem_range.mpr (by omega))
  rw [show n-1+1 = n by omega] at a
  simp only [check,decide_eq_true_eq] at a
  have i := Rat.cast_le (K:=ℝ) |>.mpr a.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr a.2
  push_cast at i j
  have b := enclosed t p q
  exact ⟨i.trans (mul_le_mul_of_nonneg_left b.1 (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg _)).trans j⟩

end Dipolar.MiddleTable
