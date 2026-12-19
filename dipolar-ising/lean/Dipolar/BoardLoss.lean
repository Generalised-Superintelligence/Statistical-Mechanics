module

public import Dipolar.RunContinuation
public import Dipolar.StrongField

/-!
# A continuous witness at finite checkerboard widths

The two switch indicators include the wall density. The local price
also controls the possibility of seeing a semi-infinite run. We retain
the plaquette cost separately so that every zero array has a transverse
alternating direction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.AxialSum Dipolar.LineGain
open Dipolar.CheckerBound Dipolar.CheckerGeometry
open Dipolar.PlaneKernel (Site)
open Dipolar.PlaneEnergy (energy first)
open Dipolar.LinePhase (band)
open Dipolar.StrongField (allowance)
open Dipolar.Corners (around penalty)

namespace Dipolar.BoardLoss

def changes (H : ℕ) (v : Bool) :=
  let T := shift (along v 1)
  WallSwitch.event T (SpinEnergy.wall T bit) H

def fine (H : ℕ) (v : Bool) := (changes H v).indicator (fun _ => SwitchKernel.charge true H)

def cost (J : ℝ) (h : ℕ) (x : Config) :=
  fine (h+1) false x + fine (h+1) true x + price J h x + allowance J 0 h * penalty x

variable {J : ℝ} {h : ℕ} {x : Config} {v : Bool}

theorem clopen (H : ℕ) (v : Bool) : IsClopen (changes H v) :=
  RunTopology.event (Corners.continuous_shift _) (RunTopology.walls v) H

@[fun_prop] theorem cont_fine (H : ℕ) (v : Bool) : Continuous (fine H v) :=
  (clopen H v).continuous_indicator continuous_const

@[fun_prop] theorem cont (J : ℝ) (h : ℕ) : Continuous (cost J h) := by
  unfold cost; fun_prop

theorem fine_nn (H : ℕ) (v : Bool) (x : Config) : 0 ≤ fine H v x :=
  Set.indicator_nonneg (fun _ _ => (SwitchKernel.positive true H).le) _

theorem fine_zero {H : ℕ} (q : fine H v x = 0) : x ∉ changes H v := by
  intro z
  rw [fine,Set.indicator_of_mem z] at q
  exact (SwitchKernel.positive true H).ne' q

theorem positive (w : band true J h) : 0 < allowance J 0 h := by
  have l := w.2.2.trans (LinePhase.below_width true w.1).le
  exact lt_trans (by norm_num) (StrongField.uniform (l.trans (LinePhase.width_lt h).le)
    (by norm_num : |(0:ℝ)| ≤ 3/5) h)

theorem nonnegative (w : band true J h) (x : Config) : 0 ≤ cost J h x :=
  add_nonneg (add_nonneg (add_nonneg (fine_nn _ _ _) (fine_nn _ _ _)) (price_nonneg (Or.inr w) _))
    (mul_nonneg (positive w).le (by unfold penalty; positivity))

theorem zero (w : band true J h) (z : cost J h x = 0) :
    (∀ v, x ∉ changes (h+1) v) ∧ price J h x = 0 ∧ Corners.total x = 0 := by
  have a := add_nonneg (fine_nn (h+1) false x) (fine_nn (h+1) true x)
  have b := price_nonneg (Or.inr w) x
  have c : 0 ≤ penalty x := by unfold penalty; positivity
  obtain ⟨d,f⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg a b)
    (mul_nonneg (positive w).le c)).mp z
  obtain ⟨e,m⟩ := (add_eq_zero_iff_of_nonneg a b).mp d
  obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg (fine_nn _ _ _) (fine_nn _ _ _)).mp e
  refine ⟨fun v => ?_,m,?_⟩
  · cases v
    · exact fine_zero l
    · exact fine_zero r
  · have g := (mul_eq_zero.mp f).resolve_left (positive w).ne'
    simpa [penalty] using g

theorem fine_mean {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ)
    (J : ℝ) (H : ℕ) (v : Bool) : (∫ x, fine H v x ∂μ) ≤ defect μ J v := by
  rw [fine,integral_indicator_const _ (clopen H v).isClosed.measurableSet,smul_eq_mul,mul_comm]
  exact SwitchKernel.line true J (inv (along v 1)) bit_meas H

theorem estimate {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ)
    (J : ℝ) (h : ℕ) :
    (∫ x, cost J h x ∂μ) ≤ energy μ J 0 - reference J h := by
  unfold cost
  rw [Corners.add,Corners.add,Corners.add,integral_const_mul,Corners.mean inv] <;> try fun_prop
  linarith only [StrongField.coercive inv J 0 h,fine_mean inv J (h+1) false,
    fine_mean inv J (h+1) true]

def Valid (J : ℝ) (h : ℕ) (x : Config) := ∀ i, cost J h (shift i x) = 0

theorem move (r : Valid J h x) (i : Site) : Valid J h (shift i x) := by
  intro j
  rw [shift_add]
  exact r _

theorem balance (w : band true J h) (r : Valid J h x) :
    flat x ∧ localValue J false x + localValue J true x = first J + value J h := by
  have d : flat x := fun i => (zero w (r i)).2.2
  have p := (zero w (r 0)).2.1
  rw [shift_zero,price] at p
  have g := mul_nonneg (gain_nn (Or.inr w)) (Corners.around_nn x)
  refine ⟨d,le_antisymm (by linarith only [p,g]) ?_⟩
  have f (v : Bool) : value J h ≤ localValue J v x := (width_minimum (Or.inr w) _).1
  rcases CheckerGeometry.split d with a|a
  · have l : localValue J true x = first J := (CheckerLaw.complementary a J).2
    linarith only [l,f false]
  · have l : localValue J false x = first J := (CheckerLaw.complementary a J).2
    linarith only [l,f true]

theorem bound (w : band true J h) (r : Valid J h x) (v : Bool) :
    0 < length v x ∧ length v x ≤ h+1 := by
  obtain ⟨d,e⟩ := balance w r
  have m (b : Bool) (a : localValue J b x = value J h) :
      0 < length b x ∧ length b x ≤ h+1 := by
    have u := (width_minimum (Or.inr w) (length b x)).2.mp a
    rcases u with ⟨z,_⟩|⟨_,p,t⟩
    · exact (w.1.ne' z).elim
    · exact ⟨p,by unfold LinePhase.tie at t; omega⟩
  have u (b : Bool) (f : profile b x) : length (!b) x = 1 := cross_length f
  rcases CheckerGeometry.split d with a|a
  · have l : localValue J true x = first J := (CheckerLaw.complementary a J).2
    cases v
    · exact m false (by linarith only [l,e])
    · rw [show length true x = 1 from u false a]
      omega
  · have l : localValue J false x = first J := (CheckerLaw.complementary a J).2
    cases v
    · rw [show length false x = 1 from u true a]
      omega
    · exact m true (by linarith only [l,e])

theorem tests (w : band true J h) (v : Bool) :
    RunContinuation.Tests (shift (along v 1)) bit (Valid J h) (h+1) := by
  refine ⟨fun _ r => move r _,?_,fun _ r => bound w r v,?_⟩
  · intro y r
    rw [← shift_neg]
    exact move r _
  · intro y r
    have g := (zero w (r 0)).1 v
    rw [shift_zero] at g
    exact g

theorem rigid (w : band true J h) (r : Valid J h x) : CheckerLaw.optimal J h x := by
  obtain ⟨d,e⟩ := balance w r
  exact (CheckerLaw.local_iff (Or.inr w)).mpr ⟨d,Or.inr (RunContinuation.both (tests w false) r),
    Or.inr (RunContinuation.both (tests w true) r),e⟩

end Dipolar.BoardLoss
