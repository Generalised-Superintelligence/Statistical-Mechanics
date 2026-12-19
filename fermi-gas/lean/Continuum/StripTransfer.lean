module

public import Mathlib.Analysis.Complex.Hadamard

/-!
# A local three-lines estimate for exponentially growing data
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open Complex (I)
open Complex.HadamardThreeLines
namespace Continuum.StripTransfer

/-- The sign of the height chooses the upper or lower half of the strip. -/
def pt (x h : ℝ) (z : ℂ) := (x : ℂ) + h * I * z

theorem real (x h : ℝ) (z : ℂ) : (pt x h z).re = x - h * z.im := by
  simp [pt, Complex.mul_re,sub_eq_add_neg]

theorem imaginary (x h : ℝ) (z : ℂ) : (pt x h z).im = h * z.re := by
  simp [pt, Complex.mul_im]

theorem slab (x h : ℝ) {z : ℂ} (k : z ∈ verticalClosedStrip 0 1) :
    |(pt x h z).im| ≤ |h| := by
  change z.re ∈ Icc (0:ℝ) 1 at k
  rw [imaginary,abs_mul,abs_of_nonneg k.1]
  exact mul_le_of_le_one_right (abs_nonneg _) k.2

def peak (f : ℂ → ℂ) (x h : ℝ) (z : ℂ) := Complex.exp (z^2) * f (pt x h z)

def loss (m h : ℝ) := 1+(m*|h|)^2

theorem edge {f : ℂ → ℂ} {x h m a : ℝ} {z : ℂ} (u : 0 ≤ m)
    (k : z ∈ verticalClosedStrip 0 1)
    (e : ‖f (pt x h z)‖ ≤ Real.exp (a + m * |(pt x h z).re|)) :
    ‖peak f x h z‖ ≤ Real.exp (a + m * |x| + loss m h) := by
  change z.re ∈ Icc (0:ℝ) 1 at k
  rw [peak,norm_mul,Complex.norm_exp]
  refine le_trans (mul_le_mul_of_nonneg_left e (Real.exp_nonneg _)) ?_
  rw [← Real.exp_add,Real.exp_le_exp,real,pow_two,Complex.mul_re]
  have r := abs_sub (x) (h*z.im)
  rw [abs_mul] at r
  unfold loss
  have l := mul_le_mul_of_nonneg_left r u
  have v : z.re*z.re ≤ 1 := (mul_le_of_le_one_right k.1 k.2).trans k.2
  nlinarith only [l,v,sq_nonneg (m*|h|-|z.im|/2),sq_abs z.im,sq_nonneg z.im]

theorem regular {f : ℂ → ℂ} {x h : ℝ}
    (d : ∀ z : ℂ, |z.im| ≤ |h| → DifferentiableAt ℂ f z) :
    DiffContOnCl ℂ (peak f x h) (verticalStrip 0 1) := by
  apply DifferentiableOn.diffContOnCl
  rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo zero_ne_one]
  intro z k
  have p : DifferentiableAt ℂ (pt x h) z := by unfold pt; fun_prop
  exact ((show DifferentiableAt ℂ (fun u : ℂ => Complex.exp (u^2)) z by fun_prop).mul
    ((d _ (slab x h k)).comp z p)).differentiableWithinAt

/-- The constant is independent of the centre. The exponential growth exponent
interpolates along with the error. -/
theorem transfer {f : ℂ → ℂ} {h m q a b θ : ℝ} (p : 0 ≤ m) (r : 0 ≤ q)
    (d : ∀ z : ℂ, |z.im| ≤ |h| → DifferentiableAt ℂ f z)
    (u : ∀ z : ℂ, z.im = 0 → ‖f z‖ ≤ Real.exp (a+m*|z.re|))
    (v : ∀ z : ℂ, |z.im| ≤ |h| → ‖f z‖ ≤ Real.exp (b+q*|z.re|))
    (t : θ ∈ Icc (0:ℝ) 1) (x : ℝ) :
    ‖f ((x : ℂ) + (h*θ : ℝ) * I)‖ ≤
      Real.exp ((a + m*|x| + loss m h)*(1-θ) + (b + q*|x| + loss q h)*θ) := by
  have bound (z : ℂ) (k : z ∈ verticalClosedStrip 0 1) :
      ‖peak f x h z‖ ≤ Real.exp (b+q*|x|+loss q h) :=
    edge r k (v _ (slab x h k))
  have hz : (θ:ℂ) ∈ verticalClosedStrip 0 1 := t
  have bdd : BddAbove ((norm ∘ peak f x h) '' verticalClosedStrip 0 1) := by
    refine ⟨Real.exp (b+q*|x|+loss q h),?_⟩
    rintro _ ⟨z,k,rfl⟩
    exact bound z k
  have left (z : ℂ) (e : z.re = 0) :
      ‖peak f x h z‖ ≤ Real.exp (a+m*|x|+loss m h) := by
    have k : z ∈ verticalClosedStrip 0 1 :=
      show z.re ∈ Icc (0:ℝ) 1 from e.symm ▸ left_mem_Icc.mpr zero_le_one
    exact edge p k (u _ (by rw [imaginary,e,mul_zero]))
  have right (z : ℂ) (e : z.re = 1) :
      ‖peak f x h z‖ ≤ Real.exp (b+q*|x|+loss q h) :=
    bound z (show z.re ∈ Icc (0:ℝ) 1 from e.symm ▸ right_mem_Icc.mpr zero_le_one)
  have w := norm_le_interp_of_mem_verticalClosedStrip₀₁' (peak f x h) hz (regular d)
    bdd left right
  rw [Complex.ofReal_re,← Real.exp_mul,← Real.exp_mul,← Real.exp_add,
    peak,norm_mul,Complex.norm_exp,← Complex.ofReal_pow,Complex.ofReal_re] at w
  have e : pt x h (θ:ℂ) = (x:ℂ)+(h*θ : ℝ)*I := by
    unfold pt
    rw [Complex.ofReal_mul]
    ring
  rw [e] at w
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sq_nonneg θ))) w

/-- Place the outer edge close to the target line to keep the interpolated
growth smaller than the decay of the test. -/
theorem height {y m q b : ℝ} (p : 0 < y) (s : y < Real.pi)
    (u : 0 ≤ m) (v : 0 ≤ q) (k : q < b) :
    ∃ w θ : ℝ, 0 < w ∧ w < Real.pi ∧ 0 < θ ∧ θ < 1 ∧
      w*θ = y ∧ m*(1-θ) + q*θ < b := by
  obtain ⟨θ,h,t⟩ := exists_between (max_lt ((div_lt_iff₀ Real.pi_pos).mpr (by simpa using s))
    (sub_lt_self (1:ℝ) (div_pos (sub_pos.mpr k) (show 0 < m+1 by linarith))))
  have l := lt_of_le_of_lt (le_max_left ..) h
  have a := lt_of_le_of_lt (le_max_right ..) h
  have e : 0 < θ := (div_pos p Real.pi_pos).trans l
  have g : (1-θ)*(m+1) < b-q := (lt_div_iff₀ (by linarith : 0<m+1)).mp (by linarith)
  refine ⟨y/θ,θ,div_pos p e,(div_lt_iff₀ e).mpr ?_,e,t,div_mul_cancel₀ _ e.ne',?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ Real.pi_pos).mp l
  · nlinarith [mul_le_of_le_one_right v t.le]

def cost (a b m q w θ : ℝ) :=
  (a+loss m w)*(1-θ) + (b+loss q w)*θ

theorem interpolate {f : ℂ → ℂ} {w y m q a b θ h k r β : ℝ} (p : 0 ≤ m) (v : 0 ≤ q)
    (u : |h| = |w|) (e : h * θ = y) (t : θ ∈ Icc (0:ℝ) 1)
    (j : m*(1-θ) + q*θ ≤ β)
    (d : ∀ z : ℂ, |z.im| ≤ |w| → DifferentiableAt ℂ f z)
    (real : ∀ z : ℂ, z.im = 0 → ‖f z‖ ≤ Real.exp (a-k*r+m*|z.re|))
    (strip : ∀ z : ℂ, |z.im| ≤ |w| → ‖f z‖ ≤ Real.exp (b+q*|z.re|)) (x : ℝ) :
    ‖f ((x:ℂ)+(y:ℂ)*I)‖ ≤
      Real.exp (cost a b m q w θ - k*(1-θ)*r + β*|x|) := by
  have l := transfer (h := h) p v (by rwa [u]) real (by rwa [u]) t x
  rw [e] at l
  refine l.trans (Real.exp_le_exp.mpr ?_)
  unfold cost loss
  rw [u]
  nlinarith only [mul_le_mul_of_nonneg_right j (abs_nonneg x)]

end Continuum.StripTransfer
