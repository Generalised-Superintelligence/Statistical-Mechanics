module

public import Thermal.Phase

/-!
# A Gibbs law gives a finite-volume pressure inequality

Use the true conditional Boltzmann weights at the base interaction P.
Compare to the free block at Q directly. The boundary error therefore
involves only P, even when Q is far from P. The observable on the
right ensemble can be evaluated in the original infinite-volume law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open Thermal.Cuts Thermal.Specification Thermal.Pure Thermal.Mixing
namespace Thermal.BlockSupport

variable {I : Type} (P Q : Pair I) (A : Finset I)

/-- Score from unordered internal bonds, without the inverse temperature. -/
def inside (x : Config I) : ℝ := -(∑ i ∈ A, ∑ j ∈ A, bond P x i j) / 2

def leak : ℝ := ∑ i ∈ A, ((∑' j, |P.K i j|) - ∑ j ∈ A, |P.K i j|)

theorem continuous_inside : Continuous (inside P A) := by
  unfold inside bond
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_sign i)).mul (continuous_sign j)).neg.div_const _

theorem row_error (i : I) (x : Config I) :
    |row P i x - ∑ j ∈ A, bond P x i j| ≤ (∑' j, |P.K i j|) - ∑ j ∈ A, |P.K i j| := by
  rw [row, ← (summable_bond P x i).sum_add_tsum_compl (s := A),
    ← (P.finite i).sum_add_tsum_compl (s := A),add_sub_cancel_left,add_sub_cancel_left,
    ← Real.norm_eq_abs]
  simpa only [Function.comp_def,bond_norm] using! norm_tsum_le_tsum_norm (((summable_bond P x i).subtype _).norm :
    Summable (fun j : ↥((↑A : Set I)ᶜ) => ‖bond P x i j.val‖))

theorem inside_error (x : Config I) : |-energy P A x - inside P A x| ≤ leak P A := by
  have e : -energy P A x - inside P A x =
      -(∑ i ∈ A, (row P i x - ∑ j ∈ A, bond P x i j)) := by
    rw [energy,inside,sum_sub_distrib]
    ring
  rw [e,abs_neg]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => row_error P A i x)

variable [DecidableEq I]

def freeScore (y : Config A) := inside P A (patch A (fun _ => false) y)

theorem inside_patch (x : Config I) (y : Config A) :
    inside P A (patch A x y) = freeScore P A y := by
  unfold inside freeScore
  unfold inside
  congr 2
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp [bond,sign,patch,hi,hj]

def pinnedScore (x : Config I) (y : Config A) := -energy P A (patch A x y)

theorem weights (β : ℝ) (x : Config I) (y : Config A) :
    prob P β A x y = Gibbs.weight β (pinnedScore P A x) y := by
  simp only [prob,mass,pinnedScore,Gibbs.weight,Gibbs.Z,mul_neg,neg_mul]

def gain (x : Config I) := inside Q A x - inside P A x

theorem conditional_support {β : ℝ} (temp : 0 < β) (x : Config I) :
    Gibbs.free β (freeScore P A) + resample P β A (gain P Q A) x ≤
      Gibbs.free β (freeScore Q A) + 2 * leak P A := by
  let h := pinnedScore P A x
  let p := freeScore P A
  let q := freeScore Q A
  have closeness (y) : |h y - p y| ≤ leak P A := by
    simpa only [inside_patch] using! inside_error P A (patch A x y)
  have free := abs_le.mp (Grid.free_lipschitz h p temp closeness)
  have avg := abs_le.mp (Gibbs.bounded β h closeness)
  have supp := Gibbs.support β h q temp
  have eq : resample P β A (gain P Q A) x = Gibbs.avg β h (fun y => q y - p y) := by
    simp only [resample,gain,weights,inside_patch,Gibbs.avg,h,q,p]
  rw [eq,Gibbs.sub]
  rw [Gibbs.sub] at avg supp
  change Gibbs.free β p + _ ≤ Gibbs.free β q + _
  linarith only [free.1,avg.2,supp]

variable [Countable I]

theorem block_support {β : ℝ} (temp : 0 < β) {μ : Law I} (gibbs : IsGibbs P β μ) :
    Gibbs.free β (freeScore P A) + (∫ x, gain P Q A x ∂(μ : Measure (Config I))) ≤
      Gibbs.free β (freeScore Q A) + 2 * leak P A := by
  have cont : Continuous (gain P Q A) := (continuous_inside Q A).sub (continuous_inside P A)
  rw [gibbs A _ cont,add_comm,← le_sub_iff_add_le]
  refine (integral_mono
    ((continuous_resample P β A cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const _) (fun x => le_sub_iff_add_le.mpr
      ((add_comm _ _).le.trans (conditional_support P Q A temp x)))).trans ?_
  rw [integral_const,probReal_univ,one_smul]

/-- A local expression for the gain, including half of every crossing bond. -/
def rowGain (i : I) (x : Config I) := (row P i x - row Q i x) / 2

omit [DecidableEq I] [Countable I] in
theorem half_leak (x : Config I) :
    |(∑ i ∈ A, row P i x) / 2 + inside P A x| ≤ leak P A / 2 := by
  rw [inside,← add_div,← sub_eq_add_neg,← sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => row_error P A i x)) (by norm_num)

omit [DecidableEq I] [Countable I] in
theorem row_gain_bound (x : Config I) :
    (∑ i ∈ A, rowGain P Q i x) ≤ gain P Q A x + (leak P A + leak Q A) / 2 := by
  have u := (abs_le.mp (half_leak P A x)).2
  have v := (abs_le.mp (half_leak Q A x)).1
  unfold rowGain gain
  rw [← sum_div,sum_sub_distrib]
  linarith only [u,v]

/-- Any sitewise lower estimate for the expected gain gives a pressure
inequality. The error uses no geometric regularity of the finite set. -/
theorem row_support {β : ℝ} (temp : 0 < β) {μ : Law I} (gibbs : IsGibbs P β μ)
    (b : I → ℝ) (lower : ∀ i, b i ≤ ∫ x, rowGain P Q i x ∂(μ : Measure (Config I))) :
    Gibbs.free β (freeScore P A) + ∑ i ∈ A, b i ≤
      Gibbs.free β (freeScore Q A) + (5 * leak P A + leak Q A) / 2 := by
  let m := (μ : Measure (Config I))
  have int (i : I) : Integrable (rowGain P Q i) m :=
    (((continuous_row P i).sub (continuous_row Q i)).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have gint : Integrable (gain P Q A) m :=
    ((continuous_inside Q A).sub (continuous_inside P A)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c := (leak P A + leak Q A) / 2
  have h : (∑ i ∈ A, b i) ≤ (∫ x, gain P Q A x ∂m) + c := by
    refine (sum_le_sum fun i _ => lower i).trans ?_
    rw [← integral_finsetSum A (fun i _ => int i)]
    have h' := integral_mono (integrable_finsetSum A fun i _ => int i)
      (gint.add (integrable_const c)) (row_gain_bound P Q A)
    simpa only [Pi.add_apply,integral_add gint (integrable_const c),integral_const,
      probReal_univ,one_smul] using! h'
  unfold c m at h
  linarith only [h,block_support P Q A temp gibbs]

end Thermal.BlockSupport
