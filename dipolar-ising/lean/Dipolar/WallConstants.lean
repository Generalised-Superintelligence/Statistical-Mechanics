module

public import Dipolar.StaggeredReduction

/-!
# Two short alternating-sum certificates

We need a lower bound on the second staggered coefficient and
an upper bound on the third. The sign of the omitted tail fixes
the direction of rounding in each case.
-/

@[expose] public section
noncomputable section
open Real Dipolar.Wave Dipolar.Periodization Dipolar.KernelBounds
namespace Dipolar.WallConstants

def term (r : ℝ) (n : ℕ) := (-1:ℝ)^n * coefficient r n

theorem transverse {r : ℝ} (p : 1 ≤ r) :
    Summable (term r) ∧ kernel true r = 2 * ∑' n, term r n - term r 0 := by
  let f := fun j : ℤ => mode true j * coefficient r j
  have a (n : ℕ) : f n = term r n := by simp [f,mode,term]
  have b (n : ℕ) : f (-(n:ℤ)) = term r n := by
    rw [← a]
    simp only [f,mode,ite_true,← Real.cos_int_mul_pi,Int.cast_neg,neg_mul,cos_neg,
      coefficient,neg_sq]
  have s : Summable f := mode_sum _ p
  have s₁ : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have s₂ : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have e := Summable.tsum_of_nat_of_neg (f := f) s₁ s₂
  simp_rw [a,b] at e
  refine ⟨s₁.congr a,?_⟩
  change ∑' j, f j = _
  rw [e,two_mul,show f 0 = term r 0 by simpa using a 0]

theorem paired {r : ℝ} (p : 1 ≤ r) (m : ℕ) :
    0 ≤ (-1:ℝ)^m * ∑' n : ℕ, term r (n+m) := by
  let f := fun n => term r (n+m)
  have s : Summable f := (summable_nat_add_iff m).mpr (transverse p).1
  have e : Summable (fun k : ℕ => f (2*k)) := s.comp_injective (by intro i j h; omega)
  have o : Summable (fun k : ℕ => f (2*k+1)) := s.comp_injective (by
    intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  rw [(HasSum.even_add_odd (f := f) e.hasSum o.hasSum).tsum_eq,← e.tsum_add o,← tsum_mul_left]
  refine tsum_nonneg fun n => ?_
  have h : coefficient r (2*(n:ℝ)+1+m) ≤ coefficient r (2*(n:ℝ)+m) := by
    unfold coefficient
    apply rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    nlinarith [(Nat.cast_nonneg (α := ℝ) n),(Nat.cast_nonneg (α := ℝ) m)]
  have t : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  norm_num [f,term,pow_add,pow_mul]
  linear_combination h - (coefficient r (2*(n:ℝ)+m) - coefficient r (2*(n:ℝ)+1+m)) * t

def secondList : List ExactPowers.Term :=
  [(4,1), (5,-2), (8,2), (13,-2), (20,2), (29,-2), (40,2),
   (53,-2), (68,2), (85,-2), (104,2), (125,-2), (148,2), (173,-2),
   (200,2), (229,-2), (260,2), (293,-2), (328,2), (365,-2), (404,2),
   (445,-2), (488,2), (533,-2), (580,2), (629,-2), (680,2), (733,-2),
   (788,2), (845,-2), (904,2), (965,-2)]
def thirdList : List ExactPowers.Term :=
  [(9,-1), (10,2), (13,-2), (18,2), (25,-2), (34,2), (45,-2),
   (58,2), (73,-2), (90,2), (109,-2), (130,2), (153,-2), (178,2),
   (205,-2), (234,2), (265,-2), (298,2), (333,-2), (370,2), (409,-2),
   (450,2), (493,-2), (538,2), (585,-2)]

theorem power (r n : ℕ) : term r n = (-1:ℝ)^n * ExactPowers.power (r^2+n^2) := by
  rw [term,coefficient,ExactPowers.power]
  push_cast
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem second : 616/100000 < kernel true 2 := by
  have h := transverse (by norm_num : (1:ℝ) ≤ 2)
  have e : ExactPowers.value secondList = 2 * ∑ n ∈ Finset.range 32, term 2 n - term 2 0 := by
    rw [show (2:ℝ) = ↑(2:ℕ) by norm_num]
    simp only [power,Finset.sum_range_succ]
    norm_num [ExactPowers.value,secondList]
    ring
  have a : 6160000 < ExactPowers.certificate secondList := by decide +kernel
  have b := ExactPowers.bound secondList
  have c : (6160000:ℝ) < ExactPowers.certificate secondList := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have u := paired (by norm_num : (1:ℝ) ≤ 2) 32
  norm_num at u
  rw [h.2,← h.1.sum_add_tsum_nat_add 32]
  linarith only [e,b,c,u]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem third : kernel true 3 < 22/100000 := by
  have h := transverse (by norm_num : (1:ℝ) ≤ 3)
  have e : ExactPowers.value thirdList = term 3 0 - 2 * ∑ n ∈ Finset.range 25, term 3 n := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num]
    simp only [power,Finset.sum_range_succ]
    norm_num [ExactPowers.value,thirdList]
    ring
  have a : -220000 < ExactPowers.certificate thirdList := by decide +kernel
  have b := ExactPowers.bound thirdList
  have c : (-220000:ℝ) < ExactPowers.certificate thirdList := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have u := paired (by norm_num : (1:ℝ) ≤ 3) 25
  norm_num at u
  rw [h.2,← h.1.sum_add_tsum_nat_add 25]
  linarith only [e,b,c,u]

end Dipolar.WallConstants
