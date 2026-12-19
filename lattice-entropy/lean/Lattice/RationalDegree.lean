module

public import Lattice.RationalGate

/-!
# Degree certificates for transfer to finite-range multipliers
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real Finset
open Lattice.FlowLogistic (p p_le_one p_nonneg)
open Lattice.RationalCenter Lattice.RationalTail
open Lattice.RationalGate (approx)
namespace Lattice.RationalDegree

/-- Polynomial expressions with an upper bound on their degree. The
induction principle tracks propagation radius without expanding powers. -/
inductive Band : (ℝ → ℝ) → ℕ → Prop
  | const (c : ℝ) : Band (fun _ => c) 0
  | var : Band (fun x => x) 1
  | add {f g : ℝ → ℝ} {n : ℕ} : Band f n → Band g n → Band (fun x => f x+g x) n
  | mul {f g : ℝ → ℝ} {n m : ℕ} : Band f n → Band g m → Band (fun x => f x*g x) (n+m)
  | mono {f : ℝ → ℝ} {n m : ℕ} : Band f n → n ≤ m → Band f m

variable {n m : ℕ} {f g : ℝ → ℝ}

theorem continuous (a : Band f n) : Continuous f := by
  induction a with
  | const => exact continuous_const
  | var => exact continuous_id
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | mono _ _ h => exact h

theorem neg (a : Band f n) : Band (fun x => -f x) n := by
  simpa only [neg_one_mul,zero_add] using (Band.const (-1)).mul a

theorem sub (a : Band f n) (b : Band g n) : Band (fun x => f x-g x) n := by
  simp only [sub_eq_add_neg]
  exact a.add (neg b)

theorem div (a : Band f n) (c : ℝ) : Band (fun x => f x/c) n := by
  simpa only [div_eq_mul_inv,add_zero] using a.mul (Band.const c⁻¹)

theorem power (a : Band f n) (k : ℕ) : Band (fun x => (f x)^k) (n*k) := by
  induction k with
  | zero => simp only [pow_zero,mul_zero];exact Band.const 1
  | succ k h => simpa only [pow_succ,Nat.mul_succ] using h.mul a

theorem sum (f : ℕ → ℝ → ℝ) (k : ℕ) (h : ∀ j < k, Band (f j) n) :
    Band (fun x => ∑ j ∈ range k, f j x) n := by
  induction k with
  | zero => simp only [range_zero,sum_empty];exact (Band.const 0).mono (Nat.zero_le n)
  | succ k ih =>
    simp only [sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h k (by omega))

theorem prod (f : ℕ → ℝ → ℝ) (k : ℕ) (h : ∀ j, Band (f j) n) :
    Band (fun x => ∏ j ∈ range k, f j x) (n*k) := by
  induction k with
  | zero => simp only [range_zero,mul_zero];exact Band.const 1
  | succ k ih =>
    simp only [prod_range_succ,Nat.mul_succ]
    exact ih.mul (h k)

theorem taylor (n : ℕ) : Band (fun x => series n (x/2)) n := by
  refine sum (fun j x => (x/2)^j/j.factorial) n fun j hj => ?_
  exact (div (power (div Band.var 2) j) j.factorial).mono (by omega)

theorem dyads (n : ℕ) (a : Band f 1) :
    Band (fun x => side n (f x)) (2*(n+1)*n) := by
  apply power (f:=fun x => product n (f x))
  apply prod (fun j x => (f x-2^j)^2) (n+1)
  intro j
  exact power (sub a ((Band.const (2^j)).mono (by decide))) 2

def taper (n : ℕ) (x : ℝ) := ((x/(2*n))^n)^2
def middle (n : ℕ) (x : ℝ) := 1+series (6*(2*n)) (x/2)^2
def tail (n : ℕ) (x : ℝ) := side n x+side n (-x)
def top (n : ℕ) (x : ℝ) := tail n x+taper n x*middle n x*side n x
def bottom (n : ℕ) (x : ℝ) := (1+taper n x)*middle n x*tail n x
def radius (n : ℕ) := (n*2+6*(2*n)*2)+2*(n+1)*n

theorem degree (n : ℕ) : Band (top n) (radius n) ∧ Band (bottom n) (radius n) := by
  have h : Band (taper n) (n*2) := by
    unfold taper
    simpa only [one_mul] using power (power (div Band.var (2*n)) n) 2
  have u : Band (middle n) (6*(2*n)*2) :=
    ((Band.const 1).mono (Nat.zero_le _)).add (power (taylor _) 2)
  have v := dyads n Band.var
  have w : Band (tail n) (2*(n+1)*n) := v.add (dyads n (neg Band.var))
  exact ⟨(w.mono (Nat.le_add_left ..)).add ((h.mul u).mul v),
    ((((Band.const 1).mono (Nat.zero_le _)).add h).mul u).mul w⟩

theorem radius_le {n : ℕ} (hn : 1 ≤ n) : radius n ≤ 30*n^2 := by
  unfold radius
  nlinarith [Nat.mul_le_mul_right n hn]

theorem bottom_pos (n : ℕ) (x : ℝ) : 0 < bottom n x := by
  have h : 0 < tail n x := denominator ..
  unfold bottom middle taper
  positivity

theorem fraction (n : ℕ) (x : ℝ) : bottom n x*approx n x = top n x := by
  have t : 0 < tail n x := denominator ..
  have h : 0 < 1+taper n x := by unfold taper; positivity
  have u : 0 < middle n x := by unfold middle; positivity
  change ((1+taper n x)*middle n x*tail n x)*
    (1/(1+taper n x)*(1/middle n x)+(1-1/(1+taper n x))*(side n x/tail n x)) =
    tail n x+taper n x*middle n x*side n x
  field_simp
  ring

theorem approx_continuous (n : ℕ) : Continuous (approx n) := by
  have e : approx n = fun x => top n x/bottom n x := funext fun x =>
    (eq_div_iff (bottom_pos n x).ne').mpr (by rw [mul_comm,fraction])
  rw [e]
  exact (continuous (degree n).1).div (continuous (degree n).2) fun x => (bottom_pos n x).ne'

#print axioms degree
#print axioms fraction

end Lattice.RationalDegree
