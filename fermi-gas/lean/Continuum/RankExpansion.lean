module

public import Continuum.LocalShift

/-!
# A rank-one expansion controls the spectral shift without singular-value inequalities
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
namespace Continuum.RankExpansion

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι : Type*} {w : ι → ℝ} {x y : ι → H}

/-- The phase of a complex coefficient can be absorbed in the first vector. -/
structure Resolves (D : H →L[ℂ] H) (w : ι → ℝ) (x y : ι → H) : Prop where
  pos : ∀ i, 0 ≤ w i
  left : ∀ i, ‖x i‖ ≤ 1
  right : ∀ i, ‖y i‖ ≤ 1
  finite : Summable w
  expansion : HasSum (fun i => (w i:ℂ) • rankOne ℂ (x i) (y i)) D

def half (r : ℝ) (x : H) := (↑(Real.sqrt r/2):ℂ) • x
def plus (w : ι → ℝ) (x y : ι → H) (i : ι) := half (w i) (x i + y i)
def minus (w : ι → ℝ) (x y : ι → H) (i : ι) := half (w i) (x i - y i)

omit [CompleteSpace H] in
theorem estimate {r : ℝ} (p : 0 ≤ r) {z : H} (a : ‖z‖ ≤ 2) : ‖half r z‖^2 ≤ r := by
  rw [half,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow,div_pow,
    Real.sq_sqrt p]
  have l := pow_le_pow_left₀ (norm_nonneg z) a 2
  nlinarith only [mul_le_mul_of_nonneg_left l p]

omit [CompleteSpace H] in
theorem identity {r : ℝ} (p : 0 ≤ r) (a b z : H) :
    ‖⟪half r (a+b),z⟫_ℂ‖^2 - ‖⟪half r (a-b),z⟫_ℂ‖^2 =
      (⟪z,((r:ℂ) • rankOne ℂ a b) z⟫_ℂ).re := by
  have k (u : H) : ‖⟪half r u,z⟫_ℂ‖^2 = r/4 * ‖⟪u,z⟫_ℂ‖^2 := by
    rw [half,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),mul_pow,div_pow,Real.sq_sqrt p]
    norm_num
  rw [k,k,inner_add_left,inner_sub_left,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),
    smul_apply,rankOne_apply,inner_smul_right,inner_smul_right,← inner_conj_symm z a]
  change r/4 * (_ + 2*(⟪b,z⟫_ℂ * conj ⟪a,z⟫_ℂ).re + _) -
      r/4 * (_ - 2*(⟪b,z⟫_ℂ * conj ⟪a,z⟫_ℂ).re + _) = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

variable (d : Resolves (A-B) w x y)
include d

omit [CompleteSpace H] in
theorem weights (i : ι) : mass (plus w x y) i ≤ w i ∧ mass (minus w x y) i ≤ w i := by
  have h : ‖x i‖ + ‖y i‖ ≤ 2 := by linarith only [d.left i,d.right i]
  exact ⟨estimate (d.pos i) ((norm_add_le ..).trans h),estimate (d.pos i) ((norm_sub_le ..).trans h)⟩

theorem form (z : H) :
    quad A z - quad B z =
      quad (GramSeries.op (plus w x y)) z - quad (GramSeries.op (minus w x y)) z := by
  have u : Summable (mass (plus w x y)) :=
    d.finite.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => (weights d i).1)
  have v : Summable (mass (minus w x y)) :=
    d.finite.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => (weights d i).2)
  have l := (((d.expansion.mapL (ContinuousLinearMap.apply ℂ H z)).mapL
    (innerSL ℂ z)).mapL Complex.reCLM)
  simp only [apply_apply,innerSL_apply_apply,sub_apply,inner_sub_right,Complex.reCLM_apply,
    Complex.sub_re] at l
  exact l.unique (((GramSeries.form u z).sub (GramSeries.form v z)).congr_fun
    (fun i => (identity (d.pos i) (x i) (y i) z).symm))

theorem shift (s : Spectrum A) (t : Spectrum B) {J : Set ℝ} {r q : ℝ}
    (hJ : volume J ≠ ⊤) (z : volume.real J ≤ r) (h : 0 < r) (a : 0 < q) (b : q ≤ 1)
    (p : Summable fun i => w i ^ q) :
    (∫ y in J, |count s.level y - count t.level y|) ≤ r^(1-q) * (2 * ∑' i, w i^q) := by
  have u : Summable (mass (plus w x y)) :=
    d.finite.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => (weights d i).1)
  have v : Summable (mass (minus w x y)) :=
    d.finite.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => (weights d i).2)
  have l (i : ι) := Real.rpow_le_rpow (by unfold mass; positivity) (weights d i).1 a.le
  have j (i : ι) := Real.rpow_le_rpow (by unfold mass; positivity) (weights d i).2 a.le
  have m := p.of_nonneg_of_le (fun _ => Real.rpow_nonneg (sq_nonneg _) _) l
  have n := p.of_nonneg_of_le (fun _ => Real.rpow_nonneg (sq_nonneg _) _) j
  refine (LocalShift.bound s t u v (fun k => ?_) (fun k => ?_) hJ z h a b m n).trans ?_
  · rw [form d]
    exact sub_le_self _ (GramSeries.positive v k)
  · linarith only [form d k,GramSeries.positive u k]
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (m.tsum_le_tsum l p) (n.tsum_le_tsum j p))
    (by positivity)

end Continuum.RankExpansion
