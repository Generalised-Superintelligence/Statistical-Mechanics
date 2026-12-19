module

public import Thermal.Gibbs
public import Thermal.Cuts
public import Thermal.Response

/-!
# Two copies of the finite Ising model

The pair sum is ordered and divided by two. We add a swap and the
complementary swap, so the field cost has no dependence on the mask.
-/

@[expose] public section
noncomputable section
open Finset
namespace Thermal.Replica

open Cuts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Spins (ι : Type*) := ι → Bool
abbrev Duo (ι : Type*) := Spins ι × Spins ι

def mag (x : Spins ι) := ∑ i, sign x i
def score (J : ι → ι → ℝ) (b : ℝ) (x : Spins ι) :=
  b * mag x - (1/2 : ℝ) * ∑ i, ∑ j, J i j * pair x i j

def mix (s : Spins ι) (x : Duo ι) : Duo ι :=
  (fun i => if s i then x.2 i else x.1 i,
   fun i => if s i then x.1 i else x.2 i)

def other (s : Spins ι) : Spins ι := fun i => !(s i)
def D (x : Duo ι) (i : ι) := sign x.2 i - sign x.1 i

omit [Fintype ι] [DecidableEq ι] in
lemma inverse (s : Spins ι) : Function.Involutive (mix s) := by
  intro x
  apply Prod.ext <;> funext i <;> cases h : s i <;> simp [mix, h]

omit [Fintype ι] [DecidableEq ι] in
lemma D_abs (x : Duo ι) (i : ι) : |D x i| ≤ 2 := by
  unfold D sign
  split_ifs <;> norm_num

omit [DecidableEq ι] in
lemma D_sum (x : Duo ι) : ∑ i, D x i = mag x.2 - mag x.1 := by
  simp only [D, mag, sum_sub_distrib]

omit [Fintype ι] [DecidableEq ι] in
private lemma pair_exchange (x : Duo ι) (s : Spins ι) (i j : ι) :
    (pair x.1 i j + pair x.2 i j) - (pair (mix s x).1 i j + pair (mix s x).2 i j) =
    ((1 - pair s i j)/2) * (D x i * D x j) := by
  cases a : s i <;> cases b : s j <;>
    simp only [pair, mix, D, sign, a, b, Bool.false_eq_true, ite_false, ite_true] <;> ring

omit [DecidableEq ι] in
private lemma mag_exchange (x : Duo ι) (s : Spins ι) :
    mag (mix s x).1 + mag (mix (other s) x).1 = mag x.1 + mag x.2 ∧
    mag (mix s x).2 + mag (mix (other s) x).2 = mag x.1 + mag x.2 := by
  simp only [mag, ← sum_add_distrib]
  constructor <;> refine sum_congr rfl fun i _ => ?_ <;>
    cases h : s i <;> simp [mix, other, sign, h, add_comm]

omit [DecidableEq ι] in
private lemma pair_total (x : Duo ι) (s : Spins ι) (J : ι → ι → ℝ) :
    ((∑ i, ∑ j, J i j * pair x.1 i j) + (∑ i, ∑ j, J i j * pair x.2 i j)) -
    ((∑ i, ∑ j, J i j * pair (mix s x).1 i j) +
     (∑ i, ∑ j, J i j * pair (mix s x).2 i j)) =
    (1/2 : ℝ) * ∑ i, ∑ j, (J i j * (1 - pair s i j)) * (D x i * D x j) := by
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← mul_add, ← mul_sub, pair_exchange]
  ring

omit [DecidableEq ι] in
theorem exchange (J : ι → ι → ℝ) (a b : ℝ) (s : Spins ι) (x : Duo ι) :
    let h := Gibbs.joint (score J a) (score J b)
    2 * ((h (mix s x) - h x) + (h (mix (other s) x) - h x)) =
    (∑ i, ∑ j, (J i j * (1 - pair s i j)) * (D x i * D x j)) -
      2 * (b - a) * (∑ i, D x i) := by
  have p (i j) : pair (other s) i j = pair s i j := by
    cases f : s i <;> cases g : s j <;> simp [other, pair, sign, f, g]
  have alt := pair_total x (other s) J
  simp only [p] at alt
  dsimp only [Gibbs.joint, score]
  rw [D_sum]
  obtain ⟨l,r⟩ := mag_exchange x s
  linear_combination (pair_total x s J) + alt + 2*a*l + 2*b*r

variable (J : ι → ι → ℝ) (β a b : ℝ)
def combined := Gibbs.joint (score J a) (score J b)
def corr (i j : ι) :=
  Gibbs.avg β (combined J a b) (fun x => D x i * D x j)

def mean (t : ℝ) := Gibbs.avg β (score J t) mag / Fintype.card ι
def pressure (t : ℝ) := Gibbs.free β (score J t) / Fintype.card ι

lemma corr_abs (i j : ι) : |corr J β a b i j| ≤ 4 := by
  apply Gibbs.bounded
  intro x
  rw [abs_mul]
  nlinarith [mul_le_mul (D_abs x i) (D_abs x j) (abs_nonneg _) (by norm_num)]

variable [Nonempty ι]

omit [DecidableEq ι] in
lemma size : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos

lemma mean_unit (t : ℝ) : |mean J β t| ≤ 1 := by
  rw [mean, abs_div, abs_of_pos (size (ι := ι)), div_le_iff₀ (size (ι := ι)), one_mul]
  apply Gibbs.bounded
  intro x
  refine (abs_sum_le_sum_abs ..).trans ?_
  have u (i) : |sign x i| = 1 := by unfold sign; split_ifs <;> norm_num
  simp [u]

lemma supports (temp : 0 < β) : Response.Supports (pressure J β) (mean J β) := by
  intro x y
  have d : (fun t => score J y t - score J x t) = (fun t => (y-x) * mag t) := by
    funext t
    unfold score
    ring
  have h := Gibbs.support β (score J x) (score J y) temp
  rw [d, Gibbs.scale] at h
  unfold pressure mean
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (size (ι := ι)).le

lemma moment :
    Gibbs.avg β (combined J a b) (fun x => ∑ i, D x i) =
    (Fintype.card ι : ℝ) * (mean J β b - mean J β a) := by
  simp_rw [D_sum, combined, Gibbs.sub, Gibbs.marginal_left, Gibbs.marginal_right, mean]
  have c := size (ι := ι)
  field_simp

lemma mask_bound (temp : 0 < β) (s : Spins ι) :
    ∑ i, ∑ j, J i j * (1 - pair s i j) * corr J β a b i j ≤
    2 * (b - a) * ((Fintype.card ι : ℝ) * (mean J β b - mean J β a)) := by
  let h := combined J a b
  have H (v : Spins ι) : Gibbs.avg β h (fun x => h (mix v x) - h x) ≤ 0 :=
    Gibbs.passive β h ((inverse v).toPerm _) temp
  have u : Gibbs.avg β h (fun x => 2 * ((h (mix s x) - h x) +
      (h (mix (other s) x) - h x))) ≤ 0 := by
    rw [Gibbs.scale, Gibbs.add]
    linarith [H s, H (other s)]
  have id (x) : 2 * ((h (mix s x) - h x) + (h (mix (other s) x) - h x)) =
      (∑ i, ∑ j, (J i j * (1 - pair s i j)) * (D x i * D x j)) -
      2 * (b - a) * (∑ i, D x i) := exchange J a b s x
  simp_rw [id] at u
  rw [Gibbs.sub, Gibbs.scale _ _ (2*(b-a)), moment] at u
  simp only [Gibbs.total, Gibbs.scale] at u
  exact sub_nonpos.mp u

/-- Replace the sign product in the mask inequality by any admissible kernel. -/
theorem averaged (temp : 0 < β) {k : ι → ι → ℝ} (ok : Admissible k) :
    ∑ i, ∑ j, J i j * (1 - k i j) * corr J β a b i j ≤
    2 * (b - a) * ((Fintype.card ι : ℝ) * (mean J β b - mean J β a)) := by
  let V i j := J i j * corr J β a b i j
  have id (q : ι → ι → ℝ) :
      (∑ i, ∑ j, J i j * (1 - q i j) * corr J β a b i j) =
        (∑ i, ∑ j, V i j) + ∑ i, ∑ j, (-V i j) * q i j := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold V
    ring
  rw [id, add_comm, ← le_sub_iff_add_le]
  apply ok (fun i j => -V i j)
  intro s
  have h := mask_bound J β a b temp s
  rw [id, add_comm, ← le_sub_iff_add_le] at h
  exact h

end Thermal.Replica
#print axioms Thermal.Replica.averaged
#print axioms Thermal.Replica.supports
