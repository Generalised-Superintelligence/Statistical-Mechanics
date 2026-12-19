module

public import Continuum.LogResolvent

/-!
# A logarithmic allowance in the endpoint estimates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
namespace Continuum.LogAllowance

def scale (r : ℝ) := 1+Real.log (2+r)

def normalized (g : ℝ → ℂ) (r t : ℝ) := g t / (scale r:ℂ)

variable {μ : Measure ℝ} {g : ℝ → ℂ} {q M z t h : ℝ}
variable {r : ℝ}

theorem one (u : 1 ≤ r) : 1 ≤ scale r :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith))

theorem mild (u : 1 ≤ r) {p : ℝ} (k : 0 < p) :
    scale r ≤ (3 + p⁻¹) * r^p := by
  have v := zero_lt_one.trans_le u
  have h := Real.log_le_log (by linarith : 0 < 2+r) (by linarith : 2+r ≤ 3*r)
  rw [Real.log_mul (by norm_num) v.ne'] at h
  have j := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos v p)
  rw [Real.log_rpow v] at j
  have l : Real.log r ≤ p⁻¹*r^p := (le_inv_mul_iff₀ k).mpr (by linarith)
  have y := Real.one_le_rpow u k.le
  unfold scale
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem tail (u : 1 ≤ r) (c : 0 ≤ M) (e : Tails μ g q (M*Real.log (2+r))) :
    Tails μ (normalized g r) q M := by
  have j := zero_lt_one.trans_le (one u)
  have b (S : Set ℝ) (v : ℝ) (w : 0 ≤ v)
      (a : (∫ t in S, ‖g t‖ ∂μ) ≤ M*Real.log (2+r)*v^(1-q)) :
      (∫ t in S, ‖normalized g r t‖ ∂μ) ≤ M*v^(1-q) := by
    simp only [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg j.le,integral_div]
    rw [div_le_iff₀ j]
    refine a.trans ?_
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity : 0 ≤ M*v^(1-q))
  exact ⟨e.supported,e.measurable.div_const _,e.integrable.div_const _,
    fun v l => b _ v l.1.le (e.left _ l),fun v l => b _ v l.1.le (e.right _ l)⟩

theorem exact_scale (u : 1 ≤ r) (μ : Measure ℝ) (g : ℝ → ℂ) (f : ℝ → ℝ) :
    ‖coefficient μ (normalized g r) f‖ = ‖coefficient μ g f‖ / scale r := by
  simp only [coefficient,normalized,← mul_div_assoc,integral_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (one u))]

theorem undo {p K : ℝ} {f : ℝ → ℝ} (u : 1 ≤ r) (j : 0 < p) (h : 0 ≤ K)
    (e : ‖coefficient μ (normalized g r) f‖ ≤ K*r^(-p)) :
    ‖coefficient μ g f‖ ≤ K*(3+(p/2)⁻¹)*r^(-(p/2)) := by
  have a := zero_lt_one.trans_le u
  rw [exact_scale u,div_le_iff₀ (zero_lt_one.trans_le (one u))] at e
  refine e.trans ((mul_le_mul_of_nonneg_left (mild u (half_pos j)) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm,← Real.rpow_add a,show -p+p/2=-(p/2) by ring]

theorem restore {f : ℝ → ℝ} (u : 1 ≤ r)
    (i : Integrable (fun t => Complex.ofReal (deriv f t) * normalized g r t) μ) :
    Integrable (fun t => Complex.ofReal (deriv f t) * g t) μ := by
  have j : (scale r:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le (one u)).ne'
  simpa only [normalized,mul_assoc,div_mul_cancel₀ _ j] using i.mul_const (scale r:ℂ)

def estimate (μ : Measure ℝ) (g : ℝ → ℂ) (f : ℝ → ℝ → ℝ) (k m A r : ℝ) : Prop :=
  ∀ z : ℝ, -1 < z → ‖coefficient μ g (f z)‖ ≤ A*r^(-k)*price z^m

theorem shrink {f : ℝ → ℝ → ℝ} {k m A : ℝ} (u : 1 ≤ r)
    (d : estimate μ g f k m A r) : estimate μ (normalized g r) f k m A r := by
  intro z a
  rw [exact_scale u]
  exact (div_le_self (norm_nonneg _) (one u)).trans (d _ a)

theorem combine {k m A : ℝ} (u : 0 < k) (v : 0 ≤ m) (a : 0 ≤ A) (l : 0 ≤ M)
    (t : 1 ≤ r) (s : Tails μ g q (M*Real.log (2+r)))
    (e : estimate μ g test k m A r ∨ estimate μ g ell k m A r) :
    estimate μ (normalized g r) test (k/2) (m+3) (M+A*(2^m+1)) r := by
  let B := M + A*(2^m+1)
  have j : 0 ≤ B := by unfold B; positivity
  have w := tail t l s
  have i : estimate μ (normalized g r) test (k/2) (m+3) B r := by
    rcases e with x|x
    · intro z g'
      have o := LogResolvent.unit g'
      have y := zero_lt_one.trans_le o
      have z' := zero_lt_one.trans_le t
      have l' : A ≤ B := by
        unfold B
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) m]
      refine (shrink t x _ g').trans ?_
      exact mul_le_mul (mul_le_mul l'
        (Real.rpow_le_rpow_of_exponent_le t (by linarith)) (by positivity) j)
        (Real.rpow_le_rpow_of_exponent_le o (by linarith)) (by positivity) (by positivity)
    exact fun _ g' => LogResolvent.transfer w g' t u v a l (shrink t x)
  exact i

/-- The two versions used for lattice cuts. The constant in the shift
bound may grow as log(2+r), for either choice of test family. -/
theorem reduction {α : ℝ} (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ (k m A M : ℝ), 0 < k → 0 ≤ m → 0 ≤ A → 0 ≤ M →
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ} {r : ℝ}, 1 ≤ r →
        Tails μ g q (M*Real.log (2+r)) →
        (estimate μ g test k m A r ∨ estimate μ g ell k m A r) →
        Integrable (fun t => Complex.ofReal (deriv (Renyi.entropy α) t) * g t) μ ∧
        ‖coefficient μ g (Renyi.entropy α)‖ ≤ K*r^(-η) := by
  obtain ⟨q,b,d⟩ := RealResolvent.reduction p
  refine ⟨q,b,?_⟩
  intro k m A M u v a l
  let B := M + A*(2^m+1)
  have j : 0 ≤ B := by unfold B; positivity
  obtain ⟨η,K,c,h,f⟩ := d (k/2) (m+3) B M (half_pos u) (by linarith) j
  refine ⟨η/2,K*(3+(η/2)⁻¹),half_pos c,by positivity,?_⟩
  intro μ _ g r t s e
  have w := tail t l s
  have i := combine u v a l t s e
  obtain ⟨w',j'⟩ := f (zero_lt_one.trans_le t) w i
  exact ⟨restore t w',undo t c h j'⟩

end Continuum.LogAllowance
