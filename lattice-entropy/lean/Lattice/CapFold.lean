module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# The periodic sum of the transverse volume of a Euclidean ball
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Lattice.CapFold

variable {n : ℕ} {R x : ℝ}

/-- Apart from a constant, the volume of a section perpendicular to
one axis of a ball in dimension n+1. The real square root is zero
on negative arguments. -/
def cap (n : ℕ) (R x : ℝ) := Real.sqrt (R^2 - x^2) ^ n

def fold (n : ℕ) (R x : ℝ) := ∑' j : ℤ, cap n R (x + j)

theorem outside (p : 0 < n) (u : R^2 ≤ x^2) : cap n R x = 0 := by
  rw [cap,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr u),zero_pow p.ne']

theorem inside (u : x^2 ≤ R^2) : cap n R x ^ 2 = (R^2-x^2)^n := by
  rw [cap,← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (sub_nonneg.mpr u)]

theorem nonneg (n : ℕ) (R x : ℝ) : 0 ≤ cap n R x := by unfold cap; positivity

theorem regular (p : 0 < n) (h : x^2 ≠ R^2) :
    AnalyticAt ℝ (fun t : ℝ => cap n R (x+t)) 0 := by
  let g := fun t : ℝ => R^2-(x+t)^2
  have a : AnalyticAt ℝ g 0 :=
    analyticAt_const.sub ((analyticAt_const.add analyticAt_id).pow 2)
  rcases lt_or_gt_of_ne h with u|u
  · have k : 0 < g 0 := by simpa [g] using sub_pos.mpr u
    have b := (a.log k).mul (analyticAt_const (v := (1/2:ℝ)))
    apply (b.rexp.pow n).congr
    filter_upwards [a.continuousAt.eventually (lt_mem_nhds k)] with t ht
    change Real.exp (Real.log (g t) * (1/2)) ^ n = Real.sqrt (g t) ^ n
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht]
  have k : g 0 < 0 := by simpa [g] using sub_neg.mpr u
  apply (analyticAt_const (v := (0:ℝ))).congr
  filter_upwards [a.continuousAt.eventually (gt_mem_nhds k)] with t ht
  exact (outside p (sub_nonpos.mp (le_of_lt ht))).symm

/-- A single finite list contains every translate that can contribute
within distance one of x. -/
theorem window (R x : ℝ) :
    ∃ S : Finset ℤ, ∀ t : ℝ, |t| ≤ 1 → ∀ j : ℤ, (x+j+t)^2 ≤ R^2 → j ∈ S := by
  let b := |R|+|x|+1
  refine ⟨Finset.Icc (-⌈b⌉) ⌈b⌉,?_⟩
  intro t h j u
  have v : |x+j+t| ≤ |R| := by
    nlinarith [sq_abs (x+j+t),sq_abs R,abs_nonneg R]
  have a : |(j:ℝ)| ≤ b := by
    unfold b
    rw [abs_le] at v h ⊢
    constructor <;> linarith [le_abs_self x,neg_le_abs x]
  rw [Finset.mem_Icc,← abs_le]
  exact_mod_cast a.trans (Int.le_ceil b)

theorem local_sum (p : 0 < n) (R x : ℝ) :
    ∃ S : Finset ℤ, (∀ j : ℤ, (x+j)^2 = R^2 → j ∈ S) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), fold n R (x+t) = ∑ j ∈ S, cap n R (x+j+t) := by
  obtain ⟨S,h⟩ := window R x
  refine ⟨S,fun j e => h 0 (by norm_num) j (by simpa using e.le),?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one] with t ht
  unfold fold
  simp_rw [add_right_comm x t]
  apply tsum_eq_sum
  intro j k
  exact outside p (not_le.mp (mt (h t (abs_le.mpr ht) j) k)).le

#print axioms regular
#print axioms local_sum

def hit (x y : ℝ) : ℝ := if ∃ j : ℤ, x+j = y then 1 else 0

theorem bounds (x y : ℝ) : 0 ≤ hit x y ∧ hit x y ≤ 1 := by
  unfold hit; split <;> simp

theorem endpoint (S : Finset ℤ) (x y z : ℝ)
    (all : ∀ j : ℤ, x+j = y → j ∈ S) :
    (∑ j ∈ S, if x+j=y then z else 0) = hit x y * z := by
  unfold hit
  split
  · rename_i has
    obtain ⟨k,e⟩ := has
    rw [Finset.sum_eq_single_of_mem k (all k e),ite_eq_left e,one_mul]
    intro j _ u
    exact ite_eq_right fun t => u (Int.cast_injective (add_left_cancel (t.trans e.symm)))
  rename_i no
  rw [zero_mul]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun t => no ⟨j,t⟩)

def remainder (n : ℕ) (R x t : ℝ) :=
  if x^2=R^2 then 0 else cap n R (x+t)

/-- At any point, at most one copy of each endpoint contributes.
Every other summand is real analytic in a neighbourhood. -/
theorem expansion (p : 0 < n) (a : 0 < R) (x : ℝ) :
    ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      fold n R (x+t) = A t + hit x R * cap n R (R+t) + hit x (-R) * cap n R (-R+t) := by
  obtain ⟨S,c,s⟩ := local_sum p R x
  refine ⟨∑ j ∈ S, remainder n R (x+j),Finset.analyticAt_sum S ?_,?_⟩
  · intro j _
    by_cases y : (x+j)^2 = R^2
    · have k : remainder n R (x+j) = fun _ => 0 := by ext; simp [remainder,y]
      rw [k]; exact analyticAt_const
    have k : remainder n R (x+j) = fun t => cap n R (x+j+t) := by ext; simp [remainder,y]
    rw [k]
    exact regular p y
  filter_upwards [s] with t ht
  rw [ht,Finset.sum_apply,← endpoint S x R _ (fun j k => c j (by rw [k])),
    ← endpoint S x (-R) _ (fun j k => c j (by rw [k,neg_sq])),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : x+j=R
  · simp [remainder,e,show R ≠ -R by linarith]
  by_cases z : x+j = -R
  · simp [remainder,z,show -R ≠ R by linarith]
  have w : (x+j)^2 ≠ R^2 := fun t => (sq_eq_sq_iff_eq_or_eq_neg.mp t).elim e z
  simp [remainder,w,e,z]

#print axioms expansion

/-- Analytic continuation from the left would require a section
strictly larger than the left-end section available on the right.
Squaring first treats integer and half-integer exponents together. -/
theorem obstruction (p : 0 < n) (a : 0 < R) {A : ℝ → ℝ}
    (reg : AnalyticAt ℝ A 0) {b : ℝ} (c : |b| ≤ 1)
    (eq : ∀ᶠ t in 𝓝 (0:ℝ), A t = cap n R (R+t) + b*cap n R (-R+t)) : False := by
  have left : ∀ᶠ t in 𝓝[<] (0:ℝ), A t ^ 2 = (R^2 - (R+t)^2)^n := by
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (lt_mem_nhds (neg_lt_zero.mpr a) : Ioi (-R) ∈ 𝓝 (0:ℝ)) |>.filter_mono
        nhdsWithin_le_nhds] with t e u v
    change t < 0 at u
    change -R < t at v
    rw [e,outside p (show R^2 ≤ (-R+t)^2 by nlinarith),mul_zero,add_zero]
    exact inside (by nlinarith)
  have ar : AnalyticAt ℝ (fun t : ℝ => (R^2 - (R+t)^2)^n) 0 :=
    (analyticAt_const.sub ((analyticAt_const.add analyticAt_id).pow 2)).pow n
  have across : ∀ᶠ t in 𝓝 (0:ℝ), A t ^ 2 = (R^2 - (R+t)^2)^n :=
    ((reg.pow 2).frequently_eq_iff_eventually_eq ar).mp
      (left.frequently.filter_mono (nhdsLT_le_nhdsNE _))
  have use : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < R := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds a).filter_mono nhdsWithin_le_nhds]
      with t h u
    exact ⟨h,u⟩
  obtain ⟨t,⟨e,y⟩,l,u⟩ := (((eq.and across).filter_mono nhdsWithin_le_nhds).and use).exists
  have q : 0 < R^2 - (-R+t)^2 := by nlinarith
  have w : R^2 - (-R+t)^2 < |R^2 - (R+t)^2| :=
    lt_of_lt_of_le (by nlinarith : R^2 - (-R+t)^2 < -(R^2 - (R+t)^2)) (neg_le_abs _)
  have h := pow_lt_pow_left₀ w q.le p.ne'
  rw [← abs_pow,← y,abs_of_nonneg (sq_nonneg _),e,
    outside p (show R^2 ≤ (R+t)^2 by nlinarith),zero_add,mul_pow,inside (sub_nonneg.mp q.le)] at h
  have k : b^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) c 2
  exact h.not_ge (mul_le_of_le_one_left (by positivity) k)

/-- The periodized section of any positive-radius ball in dimension
at least two has no period strictly between zero and one. -/
theorem no_period (p : 0 < n) (a : 0 < R) {s : ℝ} (l : 0 < s) (u : s < 1)
    (period : ∀ x, fold n R (x+s) = fold n R x) : False := by
  obtain ⟨A,ha,ea⟩ := expansion p a R
  obtain ⟨B,hb,eb⟩ := expansion p a (R+s)
  have b : |hit R (-R) - hit (R+s) (-R)| ≤ 1 := by
    obtain ⟨j,k⟩ := bounds R (-R)
    obtain ⟨v,w⟩ := bounds (R+s) (-R)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h : hit R R = 1 := by unfold hit; exact ite_eq_left ⟨0,by simp⟩
  have z : hit (R+s) R = 0 := by
    unfold hit
    apply ite_eq_right
    rintro ⟨j,e⟩
    have k : j < 0 := by exact_mod_cast (by linarith : (j:ℝ)<0)
    have i : -1 < j := by exact_mod_cast (by linarith : (-1:ℝ)<j)
    omega
  apply obstruction p a (hb.sub ha) b
  filter_upwards [ea,eb] with t e f
  rw [add_right_comm R s t,period,e,h,z] at f
  change B t - A t = _
  linarith

#print axioms no_period

end Lattice.CapFold
