module

public import Dipolar.Corners

/-!
# The price of leaving a line inactive

A width of zero denotes the constant line. A site with opposite spins
on both sides belongs to a run of length one, hence cannot realize any
gain over the alternating line.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.Stationary Dipolar.AxialSum Dipolar.PlaneEnergy Dipolar.LinePhase
open Dipolar.LineRigidity Dipolar.Corners
namespace Dipolar.LineGain

def value (J : ℝ) (k : ℕ) := 2 * widthEnergy (Moments.D true) J k
def choice (J : ℝ) (h : ℕ) := (h = 0 ∧ Moments.threshold ≤ J) ∨ band true J h
def gain (J : ℝ) (h : ℕ) := first J - value J h
def margin (J B : ℝ) (h : ℕ) := 25/512 - gain J h - |B| / 2

variable {J B : ℝ} {h : ℕ}

theorem exists_choice (J : ℝ) : ∃ h, choice J h := by
  rcases lt_or_ge J Moments.threshold with lo|hi
  · obtain ⟨k,hk⟩ := select (alt := true) (Or.inr lo)
    exact ⟨k,Or.inr hk⟩
  · exact ⟨0,Or.inl ⟨rfl,hi⟩⟩

theorem origin (J : ℝ) : value J 0 = 0 := by simp [value,widthEnergy]
theorem unit (J : ℝ) : value J 1 = first J := by simp [value,widthEnergy,first]

theorem width_minimum (w : choice J h) (k : ℕ) : value J h ≤ value J k ∧
    (value J k = value J h ↔ (h = 0 ∧ k = 0) ∨
      (0 < h ∧ 0 < k ∧ tie true J h k)) := by
  rcases w with ⟨rfl,high⟩|b
  · rw [origin]
    by_cases z : k = 0
    · simp [z,origin]
    have hk : 0 < k := Nat.pos_of_ne_zero z
    have pos : 0 < value J k := mul_pos (by norm_num)
      (div_pos (sub_pos.mpr ((width_lt k).trans_le high)) (by positivity))
    simp [pos.le,pos.ne',z]
  · have hp := b.1
    by_cases z : k = 0
    · have neg : value J h < 0 := mul_neg_of_pos_of_neg (by norm_num)
        (width_beats_constant _ _ b.1 ((grows true) (Nat.lt_succ_self h)) b.2.2)
      simp [z,origin,neg.le,neg.ne',hp.ne']
    have pk := Nat.pos_of_ne_zero z
    have r := compare b pk
    refine ⟨mul_le_mul_of_nonneg_left r.1 (by norm_num),?_⟩
    simp only [value,hp.ne',false_and,false_or,hp,pk,true_and,
      mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)]
    exact eq_comm.trans r.2

theorem gain_nn (w : choice J h) : 0 ≤ gain J h := by
  rw [gain,← unit J]
  exact sub_nonneg.mpr (width_minimum w 1).1

theorem gain_bound (low : J ≤ Moments.threshold) (h : ℕ) :
    gain J h ≤ 2 * (Moments.threshold - Moments.D true 1) := by
  by_cases z : h = 0
  · rw [gain,z,origin,first]
    linarith only [low]
  have p : (1:ℝ) ≤ h := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr z)
  have r : J - Moments.threshold ≤ widthEnergy (Moments.D true) J h := by
    rw [widthEnergy,le_div_iff₀ (by linarith : (0:ℝ) < h)]
    linarith only [width_lt h,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr p)]
  unfold gain first value
  linarith only [r]

theorem margin_pos (low : J ≤ Moments.threshold) (field : |B| ≤ 101/11520) (h : ℕ) :
    0 < margin J B h := by
  unfold margin
  linarith only [field,gain_bound low h,StaggerBound.excess]

def length (v : Bool) (x : Config) := SiteEnergy.atOrigin (shift (along v 1)) bit x
def localValue (J : ℝ) (v : Bool) (x : Config) := value J (length v x)

theorem meas_length (v : Bool) : Measurable (length v) :=
  (WallAverage.measurable_siteLength (shift (along v 1)).measurableEmbedding
    (LineOptimum.wall_meas _ bit_meas)).comp (shift (along v 1)).symm.measurable

theorem integrable (μ : Measure Config) [IsProbabilityMeasure μ] (J : ℝ) (v : Bool) :
    Integrable (localValue J v) μ :=
  (SiteEnergy.integrable true J (meas_length v)).const_mul _

theorem inactive (v : Bool) {x : Config} (a : x 0 ≠ x (along v 1))
    (b : x 0 ≠ x (-(along v 1))) : length v x = 1 := by
  let T := shift (along v 1)
  have r : T.symm x ∈ WallShift.returnPiece T (SpinEnergy.wall T bit) 0 := by
    refine ⟨?_,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · change bit (T.symm x) ≠ bit (T (T.symm x))
      rw [T.apply_symm_apply]
      change x (0 - along v 1) ≠ x 0
      rw [zero_sub]; exact b.symm
    · rw [iterate_one,T.apply_symm_apply]
      change x 0 ≠ x (0 + along v 1)
      rwa [zero_add]
  exact WallAverage.siteLength_on_runSites T.injective (n := 0)
    (mem_iUnion.mpr ⟨⟨0,by decide⟩,T.symm x,r,rfl⟩)

theorem local_bound (w : choice J h) (x : Config) :
    first J + value J h ≤ localValue J false x + localValue J true x + gain J h * around x := by
  have a : value J h ≤ localValue J false x := (width_minimum w _).1
  have b : value J h ≤ localValue J true x := (width_minimum w _).1
  have z := mul_nonneg (gain_nn w) (around_nn x)
  by_cases u : x 0 = x east ∨ x 0 = x (-east)
  · by_cases v : x 0 = x north ∨ x 0 = x (-north)
    · have r := le_mul_of_one_le_right (gain_nn w) (overlap u v)
      unfold gain at *
      linarith only [a,b,r]
    · push Not at v
      have e : localValue J true x = first J := by
        rw [localValue,inactive true v.1 v.2,unit]
      linarith only [a,z,e]
  · push Not at u
    have e : localValue J false x = first J := by
      rw [localValue,inactive false u.1 u.2,unit]
    linarith only [b,z,e]

end Dipolar.LineGain
