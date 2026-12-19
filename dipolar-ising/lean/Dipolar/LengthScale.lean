module

public import Dipolar.HarmonicBounds
public import Dipolar.CubeBounds
public import Dipolar.SquareIrrational
public import Dipolar.FoldedRotation

/-!
# The continuous reference length and its lattice correction
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
namespace Dipolar.LengthScale

def a : ℝ := √3 / π
def center (w : ℕ) : ℝ := a*w
def scale (w : ℕ) : ℝ := (center w)^3 / 2
def step (w n : ℕ) := line w - 4*tail n

theorem slope : 1/2 < a ∧ a < 1 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have p := Real.sqrt_nonneg 3
  unfold a
  rw [lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor <;> nlinarith [pi_lt_d6,pi_gt_d6]

theorem pos : 0 < a := by linarith [slope]

theorem irrational : Irrational a := SquareIrrational.slope

theorem grows : Tendsto center atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop pos

theorem factor {w : ℕ} (h : 0 < w) : 0 < scale w := by
  have := pos
  unfold scale center
  positivity

theorem normalization (w : ℕ) : scale w = a^3 / 2 * w^3 := by
  unfold scale center
  ring

open Dipolar.HarmonicBounds (err mass corrections density)
open Dipolar.HarmonicLine (K)

private lemma geometric {w : ℕ} (hw : 0 < w) :
    (w:ℝ)^5 * (1/400:ℝ)^(w-1) ≤ 1 := by
  induction w,hw using Nat.le_induction with
  | base => norm_num
  | succ w h ih =>
    rw [show w+1-1 = (w-1)+1 by omega,pow_succ (1/400:ℝ) (w-1)]
    push_cast
    have e : 1 ≤ (w:ℝ) := by exact_mod_cast h
    calc
      _ ≤ (2*(w:ℝ))^5 * ((1/400:ℝ)^(w-1) * (1/400)) := by gcongr; linarith
      _ = (32/400) * ((w:ℝ)^5 * (1/400:ℝ)^(w-1)) := by ring
      _ ≤ 1 := by linarith

private lemma remainder {w : ℕ} (hw : 0 < w) :
    0 ≤ K w - π^2/(3*w^2) ∧ K w - π^2/(3*w^2) ≤ 1/(30*w^5) := by
  refine ⟨(corrections hw).1,(corrections hw).2.trans ?_⟩
  unfold err
  refine (mul_le_mul_of_nonneg_left density.2.le (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [geometric hw]

theorem line_bound {w : ℕ} (hw : 0 < w) :
    |line w - 2/(center w)^2| ≤ 1/(w:ℝ)^5 := by
  have e : 4 * (π^2/(3*w^2) - 2*(π^2/(3*(↑(2*w:ℕ):ℝ)^2))) = 2/(center w)^2 := by
    unfold center a
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    push_cast
    field_simp
    ring
  have u : 1 / (30*(↑(2*w:ℕ):ℝ)^5) ≤ 1 / (30*(w:ℝ)^5) := by
    gcongr; omega
  have d : 1/(30*(w:ℝ)^5) = (1/30) * (1/(w:ℝ)^5) := by ring
  have b := remainder hw
  have c := remainder (show 0 < 2*w by omega)
  rw [HarmonicLine.line hw,← e,abs_le]
  constructor <;> linarith only [u,d,b,c]

theorem line_error {w : ℕ} (hw : 0 < w) :
    |scale w * line w - center w| ≤ 1 / center w := by
  have hp := pos
  have hc : 0 < center w := by unfold center; positivity
  have h : center w ≤ (w:ℝ) := mul_le_of_le_one_left (by positivity) slope.2.le
  have he : scale w * (2/(center w)^2) = center w := by
    unfold scale
    field_simp
  have eq : scale w * line w - center w = scale w * (line w - 2/(center w)^2) := by
    rw [mul_sub,he]
  rw [eq,abs_mul,abs_of_pos (factor hw)]
  apply (mul_le_mul_of_nonneg_left (line_bound hw) (factor hw).le).trans
  unfold scale
  field_simp
  have e : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  calc
    _ ≤ (w:ℝ)^4 := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (w:ℝ)^4),
      (by positivity : 0 ≤ (w:ℝ)^4)]

end Dipolar.LengthScale
