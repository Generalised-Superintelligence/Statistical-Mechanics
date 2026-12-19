module

public import Dipolar.PhysicalLine

/-!
# Minimizers of the physical stationary line problem

Energy is measured relative to the constant line. There are three
possible losses: a change of run length, a nonoptimal width, or a
component with no walls when the optimal relative energy is negative.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.WidthKernel Dipolar.WallAverage
open Dipolar.Periodization Dipolar.KernelBounds Dipolar.Moments Dipolar.LineRigidity
open Dipolar.LineSeries Dipolar.PhysicalLine
namespace Dipolar.LineOptimum

variable {Ω : Type*} [MeasurableSpace Ω] (alt : Bool) (J : ℝ)
    (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (μ : Measure Ω)

/-- At separation n+1 the exchange term occurs only for n=0. -/
def interaction (alt : Bool) (J : ℝ) (n : ℕ) :=
  kernel alt (n+1) - if n = 0 then J else 0

def energy := ∑' n : ℕ, interaction alt J n * correlation T s μ (n+1)

def covered := ⋃ j : ℕ, ((⇑T.symm)^[j]) ⁻¹' wall T s

def optimalRuns (m : ℝ) : Prop :=
  ∀ᵐ x ∂μ.restrict (wall T s), widthEnergy (D alt) J (returnTime T (wall T s) x) = m

def excess (m : ℝ) (n : ℕ) := J - D alt n - m * n

theorem interaction_sum : Summable (interaction alt J) :=
  (kernel_sum alt).sub (summable_of_ne_finset_zero (s := {0}) fun n hn =>
    ite_eq_right (by simpa using hn))

variable [IsProbabilityMeasure μ]

theorem energy_sum : Summable (fun n : ℕ => interaction alt J n * correlation T s μ (n+1)) := by
  apply ((interaction_sum alt J).norm.mul_right 2).of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (correlation_bound T s μ _) (norm_nonneg _)

variable {T s μ}

theorem wall_meas (T : Ω ≃ᵐ Ω) (ms : Measurable s) : MeasurableSet (wall T s) :=
  (measurableSet_eq_fun ms (ms.comp T.measurable)).compl

omit [IsProbabilityMeasure μ] in
theorem bond_one (T : Ω ≃ᵐ Ω) (ms : Measurable s) :
    correlation T s μ 1 = -2 * μ.real (wall T s) := by
  have e : centered T s 1 = (wall T s).indicator (fun _ => (-2:ℝ)) := by
    funext y
    by_cases h : s y ≠ s (T y)
    · rw [indicator_of_mem (show y ∈ wall T s from h)]
      simp only [centered,iterate_one,spin]
      split <;> split <;> simp_all <;> norm_num
    · rw [indicator_of_notMem (show y ∉ wall T s from h)]
      simp only [centered,iterate_one,spin,not_ne_iff.mp h]
      by_cases g : s (T y) = true <;> norm_num [g]
  rw [correlation,e,integral_indicator_const _ (wall_meas _ ms),smul_eq_mul,mul_comm]

theorem energy_eq (T : Ω ≃ᵐ Ω) (ms : Measurable s) :
    energy alt J T s μ = pairEnergy alt T s μ + 2*J * μ.real (wall T s) := by
  have sp : Summable (fun n : ℕ => kernel alt (n+1) * correlation T s μ (n+1)) := by
    apply ((kernel_sum alt).norm.mul_right 2).of_norm_bounded
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (correlation_bound T s μ _) (norm_nonneg _)
  unfold energy pairEnergy
  rw [(energy_sum alt J T s μ).tsum_eq_zero_add,sp.tsum_eq_zero_add]
  simp only [interaction,ite_true,Nat.succ_ne_zero,ite_false,sub_zero,Nat.zero_add,bond_one T ms]
  ring

theorem excess_nonneg {m : ℝ} (minimizes : ∀ k : ℕ, 0 < k → m ≤ widthEnergy (D alt) J k)
    {k : ℕ} (p : 0 < k) : 0 ≤ excess alt J m k ∧
      (excess alt J m k = 0 ↔ widthEnergy (D alt) J k = m) := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast p
  unfold excess widthEnergy
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ pk).mp (minimizes k p)),
    sub_eq_zero.trans (div_eq_iff pk.ne').symm⟩

theorem optimum (pres : MeasurePreserving T μ μ) (ms : Measurable s)
    {m : ℝ} (nonpos : m ≤ 0) (minimizes : ∀ k : ℕ, 0 < k → m ≤ widthEnergy (D alt) J k) :
    2*m ≤ energy alt J T s μ ∧
      (energy alt J T s μ = 2*m ↔ Rigid T s μ ∧ optimalRuns alt J T s μ m ∧
        (m = 0 ∨ μ.real (covered T s) = 1)) := by
  let W := wall T s
  let ν := μ.restrict W
  let h := returnTime T W
  let exc := fun y => excess alt J m (h y)
  let ref := -2 * ∫ y, D alt (h y) ∂ν
  have hw := wall_meas T ms
  have mh : Measurable h := measurable_returnTime T.measurable hw
  obtain ⟨ih,kacEq⟩ := kac pres hw
  have ih' : Integrable (fun y => (h y:ℝ)) ν := ih
  have id : Integrable (fun y => D alt (h y)) ν := D_integrable alt mh ih'
  have ie : Integrable exc ν := ((integrable_const J).sub id).sub (ih.const_mul m)
  have hx := (returnTime_pos_ae pres hw).mono fun _ hp => excess_nonneg alt J minimizes hp
  have nn : 0 ≤ᵐ[ν] exc := hx.mono fun _ hyp => hyp.1
  have e0 : 0 ≤ ∫ y, exc y ∂ν := integral_nonneg_of_ae nn
  have ef : (∫ y, exc y ∂ν) = 0 ↔ optimalRuns alt J T s μ m := by
    rw [integral_eq_zero_iff_of_nonneg_ae nn ie]
    exact ⟨fun g => (hx.and g).mono fun _ h' => h'.1.2.mp h'.2,
      fun g => (hx.and g).mono fun _ h' => h'.1.2.mpr h'.2⟩
  have loss : 0 ≤ -m * (1 - μ.real (covered T s)) :=
    mul_nonneg (neg_nonneg.mpr nonpos) (sub_nonneg.mpr measureReal_le_one)
  have ez : (-m * (1 - μ.real (covered T s)) = 0) ↔
      m = 0 ∨ μ.real (covered T s) = 1 := by rw [mul_eq_zero,neg_eq_zero,sub_eq_zero,eq_comm (a := 1)]
  have compare : ref ≤ pairEnergy alt T s μ ∧ (ref = pairEnergy alt T s μ ↔ Rigid T s μ) :=
    sharp alt pres ms
  have decomp : energy alt J T s μ - 2*m =
      (pairEnergy alt T s μ - ref) + 2 * (∫ y, exc y ∂ν) + 2 * (-m * (1 - μ.real (covered T s))) := by
    rw [energy_eq alt J T ms]
    unfold exc excess ref
    have hj : Integrable (fun y => J - D alt (h y)) ν := (integrable_const J).sub id
    rw [integral_sub hj (ih'.const_mul m),
      integral_sub (integrable_const _) id,integral_const_mul,integral_const,
      smul_eq_mul]
    have vol : ν.real univ = μ.real (wall T s) := by simp [ν,W,measureReal_def]
    have kac' : (∫ y, (h y:ℝ) ∂ν) = μ.real (covered T s) := kacEq
    rw [vol,kac']
    ring
  rw [← compare.2,← ef,← ez]
  constructor
  · linarith only [decomp,compare.1,e0,loss]
  · constructor
    · intro eq
      refine ⟨?_,?_,?_⟩ <;> linarith only [decomp,compare.1,e0,loss,eq]
    · rintro ⟨x,y,z⟩
      linarith only [decomp,x,y,z]

end Dipolar.LineOptimum
