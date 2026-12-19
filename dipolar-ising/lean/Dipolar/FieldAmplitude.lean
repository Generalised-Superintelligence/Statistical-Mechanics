module

public import Dipolar.FieldTests
public import Dipolar.NodeChart

/-!
# The diagonal Dirichlet kernel

We need cancellation in the direction of the longer frequency only
when the other frequency is in the first band. An exact telescoping
sum works for either sign of each Fourier angle.
-/

@[expose] public section
noncomputable section
open Real Finset Set Dipolar.Torus Dipolar.EvenSignal Dipolar.Diagonal
open Dipolar.TriangleSymbol Dipolar.NodeComparison
open Dipolar.SecondPolynomial (X)

namespace Dipolar.FieldAmplitude

def scaled (h : ℕ) (x : ℝ) := (mid h)^2*X x
def ratio (h : ℕ) (k : Space) := ‖amplitude step h k‖^2 / (mid h)^2

structure Window (h : ℕ) (x y d : ℝ) : Prop where
  lower : 0 ≤ d
  upper : d ≤ 1
  limit : scaled h y ≤ 5 → d*(4 + scaled h x + scaled h y) ≤ 23

variable {h : ℕ} {x y a b : ℝ} {k : Space}

theorem positive (h : ℕ) (x : ℝ) : 0 ≤ scaled h x :=
  mul_nonneg (sq_nonneg _) (SecondPolynomial.range _).1

theorem small (w : 10 ≤ h) (i : x ∈ Icc 0 (third h)) (j : y ∈ Icc 0 (first h)) :
    scaled h x ≤ 45 ∧ scaled h y ≤ 5 := by
  have e : (mid h)^2 ≤ (NodeLocation.length h:ℝ) := by
    unfold mid NodeLocation.length
    push_cast
    gcongr
    norm_num
  obtain ⟨u,v⟩ := NodeChart.bounds w i j
  exact ⟨(mul_le_mul_of_nonneg_right e (SecondPolynomial.range _).1).trans u.le,
    (mul_le_mul_of_nonneg_right e (SecondPolynomial.range _).1).trans v.le⟩

theorem telescope (h : ℕ) (k : Space) :
    (wave (1,1) k - 1) * amplitude step h k = wave (step h) k - 1 := by
  induction h with
  | zero => simp [amplitude,show step 0 = 0 by rfl,wave_zero]
  | succ n ih =>
    have e : step (n+1) = (1,1) + step n := by ext <;> simp [step,add_comm]
    unfold amplitude at *
    rw [sum_range_succ,mul_add,ih,e,wave_add]
    ring

theorem off_axis (h : ℕ) (a : Angles x y k) :
    X (x+y) * ‖amplitude step h k‖^2 ≤ 2 := by
  have t : Complex.normSq (wave (1,1) k) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Neighbours.norm_one,Complex.ofReal_one]
  have e := congrArg Complex.normSq (telescope h k)
  have p := (norm_sub_le (wave (step h) k) 1).trans
    (add_le_add (Lattice.Gram.bounded _ _) (by simp : ‖(1:ℂ)‖ ≤ 1))
  have b : Complex.normSq (wave (step h) k - 1) ≤ 4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [p,norm_nonneg (wave (step h) k - 1)]
  rw [Complex.normSq_mul,Complex.normSq_sub,t,Complex.normSq_one,map_one,mul_one] at e
  have u : (wave (1,1) k).re = cos (x+y) := by
    simpa only [mode,Int.cast_one,one_mul] using a 1 1
  rw [u] at e
  rw [Complex.sq_norm,X]
  linarith only [e,b]

theorem triangle (x y : ℝ) : X x ≤ 2*X (x+y) + 2*X y := by
  have e := cos_add_cos (x+y) y
  rw [show (x+y-y)/2 = x/2 by ring] at e
  have f := cos_sq (x/2)
  rw [show 2*(x/2)=x by ring] at f
  have a := cos_sq ((x+y+y)/2)
  unfold X
  linarith only [sq_nonneg (cos ((x+y+y)/2)-cos (x/2)),e,f,a,
    cos_le_one (2*((x+y+y)/2))]

theorem window (h : ℕ) (u : X a = X x) (v : X b = X y)
    (o : X (a+b) * ‖amplitude step h k‖^2 ≤ 2) : Window h x y (ratio h k) := by
  have p := FieldTests.positive h
  have q : 0 ≤ ratio h k := by unfold ratio;positivity
  have e : ratio h k ≤ 1 := by
    rw [ratio,div_le_iff₀ (by positivity : 0 < mid h ^ 2),one_mul]
    apply pow_le_pow_left₀ (norm_nonneg _) ((Diagonal.length h k).trans _)
    unfold mid
    linarith
  refine ⟨q,e,fun i => ?_⟩
  have r : ratio h k * (mid h)^2 = ‖amplitude step h k‖^2 :=
    div_mul_cancel₀ _ (by positivity)
  have t := triangle a b
  rw [u,v] at t
  rw [← r] at o
  have l := mul_le_mul_of_nonneg_left t (mul_nonneg q (sq_nonneg (mid h)))
  have j := mul_le_mul_of_nonneg_left i q
  unfold scaled at *
  linarith only [l,j,o,e]

end Dipolar.FieldAmplitude
