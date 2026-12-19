module

public import Thermal.ShapeSum

/-!
# Area and support in the description cost

For an object with j support sites, reserve one bit for each site of
a square of side j+1. Then all possible contents of that square cost
at most one in total after exponentiation. A separate length pays
for the support. Probabilities are summed over fillings first.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullBounds Thermal.ShapeSum
namespace Thermal.FillingCode

variable {I Γ Λ : Type*} [DecidableEq Λ] [DecidableEq I] [Fintype Γ]

def side (j : ℕ) := (j+2)^2

def length (τ : ℝ) (j : ℕ) := (j+1:ℕ) * τ + side j * log 2

def ratio (K τ : ℝ) := K * (64*exp (-τ))

def budget (K τ : ℝ) := amount K (64*exp (-τ))

structure Layout (G : Model I Γ) (s : Γ → Λ) (n : Λ → ℕ) (K : ℝ) : Prop where
  base : 0 ≤ K
  count : growth G s n K
  area : ∀ g, (G.body g).card ≤ side (n (s g))
  fence : ∀ g, (G.fence g).card ≤ 9 * side (n (s g))
  fillings : ∀ l, (group s l).card ≤ 2 ^ side (n l)

def rare (s : Γ → Λ) (n : Λ → ℕ) (τ : ℝ) (f : Γ → ℝ) :=
  ∀ l, ∑ g ∈ group s l, f g ≤ exp (-τ) ^ (n l + 1)

variable {G : Model I Γ} {s : Γ → Λ} {n : Λ → ℕ} {K τ : ℝ} {f : Γ → ℝ}

theorem poly (j : ℕ) : (side j:ℝ) ≤ 4^(j+1) := by
  have q : j+2 ≤ 2^(j+1) := Nat.lt_two_pow_self
  have h := Nat.pow_le_pow_left q 2
  rw [← pow_mul,mul_comm,pow_mul] at h
  exact_mod_cast h

theorem body (u : Layout G s n K) (g : Γ) :
    ((G.body g).card:ℝ)^2 ≤ 64^(n (s g)+1) := by
  have p := (show ((G.body g).card:ℝ) ≤ side (n (s g)) by exact_mod_cast u.area g).trans
    (poly _)
  refine (pow_le_pow_left₀ (by positivity) p 2).trans ?_
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem fence (u : Layout G s n K) (g : Γ) : size G g ≤ 64^(n (s g)+1) := by
  have a : size G g ≤ 9 * (side (n (s g)):ℝ) := by
    unfold size
    exact_mod_cast u.fence g
  have b : (9:ℝ) ≤ 16^(n (s g)+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := n (s g))]
  exact a.trans ((mul_le_mul b (poly _) (by positivity) (by positivity)).trans
    (by rw [← mul_pow]; norm_num))

theorem nn (u : 0 ≤ τ) (j : ℕ) : 0 ≤ length τ j := by
  have a := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold length
  positivity

theorem length_bound (u : 0 ≤ τ) (j : ℕ) : length τ j ≤ (τ+1) * 64^(j+1) := by
  have b := (poly j).trans (pow_le_pow_left₀ (by norm_num) (show (4:ℝ) ≤ 64 by norm_num) _)
  have z : ((j+1:ℕ):ℝ) ≤ (side j:ℝ) := by unfold side; exact_mod_cast (show j+1 ≤ (j+2)^2 by nlinarith)
  have h : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold length
  rw [add_mul,one_mul,mul_comm τ]
  exact add_le_add (mul_le_mul_of_nonneg_right (z.trans b) u)
    ((mul_le_of_le_one_right (by positivity) h).trans b)

theorem cancellation (τ : ℝ) (j : ℕ) :
    2 ^ side j * exp (-length τ j) = exp (-τ)^(j+1) := by
  rw [length,neg_add,exp_add,exp_neg ((side j:ℝ) * _),exp_nat_mul,exp_log (by norm_num),
    ← mul_assoc,mul_comm (2 ^ _ : ℝ),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one,
    ← exp_nat_mul,mul_neg]

theorem code (u : Layout G s n K) (τ : ℝ) :
    rare s n τ (fun g => exp (-length τ (n (s g)))) := by
  intro l
  have e : ∑ g ∈ group s l, exp (-length τ (n (s g))) =
      ∑ _ ∈ group s l, exp (-length τ (n l)) :=
    sum_congr rfl fun g b => by rw [(mem_filter.mp b).2]
  rw [e,sum_const,nsmul_eq_mul,← cancellation]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u.fillings l) (exp_pos _).le

theorem nonnegative (a : 0 ≤ K) (b : ratio K τ < 1) : 0 ≤ budget K τ :=
  mul_nonneg (mul_nonneg a (by positivity)) (inv_nonneg.mpr (sub_nonneg.mpr b.le))

theorem weighted (u : Layout G s n K) (e : ratio K τ < 1)
    (z : ∀ g, 0 ≤ f g) (w : rare s n τ f) (i : I) {L : ℝ} (l : 0 ≤ L)
    {a : Γ → ℝ} (b : ∀ g, a g ≤ L * 64^(n (s g)+1)) :
    ∑ g ∈ hit G i, a g * f g ≤ L * budget K τ := by
  have h := ShapeSum.weighted u.count u.base (exp_pos (-τ)).le
    (R := 64) (by norm_num) e i z (z := fun g => 64^(n (s g)+1))
    (fun _ => by positivity) (fun _ => le_rfl) w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h l)
  rw [mul_sum]
  exact sum_le_sum fun g _ =>
    (mul_le_mul_of_nonneg_right (b g) (z g)).trans (le_of_eq (by ring))

theorem word (u : Layout G s n K) (e : ratio K τ < 1) (i : I) :
    ∑ g ∈ hit G i, exp (-length τ (n (s g))) ≤ budget K τ := by
  have h := weighted u e (fun g => (exp_pos _).le) (code u τ) i
    zero_le_one (a := fun _ => 1)
    (fun g => by rw [one_mul]; exact one_le_pow₀ (by norm_num))
  simpa only [one_mul] using h

theorem cost (u : Layout G s n K) (e : ratio K τ < 1) (t : 0 ≤ τ)
    (z : ∀ g, 0 ≤ f g) (w : rare s n τ f) (i : I)
    {a : Γ → ℝ} {L : ℝ} (l : 0 ≤ L)
    (b : ∀ g, a g ≤ L * size G g) :
    ∑ g ∈ hit G i, (exp (-length τ (n (s g))) + (length τ (n (s g)) + a g)*f g) ≤
      (2+τ+L)*budget K τ := by
  rw [sum_add_distrib]
  have h (g : Γ) : length τ (n (s g)) + a g ≤ (τ+1+L) * 64^(n (s g)+1) := by
    rw [add_mul (τ+1)]
    exact add_le_add (length_bound t _) ((b g).trans (mul_le_mul_of_nonneg_left (fence u g) l))
  exact (add_le_add (word u e i) (weighted u e z w i (by positivity) h)).trans (le_of_eq (by ring))

theorem charge (u : Layout G s n K) (e : ratio K τ < 1)
    (z : ∀ g, 0 ≤ f g) (w : rare s n τ f) (i : I) :
    ∑ g ∈ hit G i, f g * size G g ≤ budget K τ :=
  ShapeSum.weighted u.count u.base (exp_pos _).le (by norm_num : (0:ℝ) ≤ 64)
    e i z (fun g => zero_le_one.trans (one G g)) (fence u) w

theorem layer (u : Layout G s n K) (e : ratio K τ < 1)
    (z : ∀ g, 0 ≤ f g) (w : rare s n τ f) (i : I) (N : ℕ) :
    (N:ℝ)^2 * ∑ g ∈ (hit G i).filter (fun g => (G.body g).card = N), f g ≤ budget K τ := by
  have b := ShapeSum.weighted u.count u.base (exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 64) e i z (fun _ => sq_nonneg _) (body u) w
  rw [mul_sum]
  refine le_trans ?_ b
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun g => (G.body g).card = N) (hit G i))
    (fun g _ _ => mul_nonneg (z g) (sq_nonneg _)))
  exact sum_le_sum fun g t => by rw [(mem_filter.mp t).2,mul_comm]

end Thermal.FillingCode
