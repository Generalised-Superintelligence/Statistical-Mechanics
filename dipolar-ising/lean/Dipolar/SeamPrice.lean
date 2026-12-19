module

public import Dipolar.DiagonalPrice

/-!
# Test measures from wide alternating checkerboards

For a checkerboard of width at least n, the first n eastward steps
encounter at most one wall. A positive exchange slope requires a wall
and excludes either orientation of a width-one stripe in the square.
This gives the reverse of the linear part of the diagonal bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Dipolar.Stationary Dipolar.BlockTest Dipolar.SpectralLaw
open Dipolar.PatternTable Dipolar.DiagonalPrice Dipolar.DiagonalTest
open Dipolar.Corners (east north)
open Dipolar.Moments (threshold)
open Dipolar.PlaneKernel (Site)
open Dipolar.PlaneEnergy (energy)
open Dipolar.EdgeInterpolation (base)
open Dipolar.Accumulation (neutral)
open Dipolar.AxialSum (along)
open Dipolar.SpinEnergy (wall)

namespace Dipolar.SeamPrice

abbrev step (i : ℕ) := along false i
def charge (n : ℕ) (x : Config) :=
  ∑ i ∈ Finset.range n, Accumulation.slope (shift (step i) x)

variable {n i j h : ℕ} {x : Config} {p : 0 < h} {y : Board.Phase h} {μ : Measure Config}
  [IsProbabilityMeasure μ]

theorem positive (a : 0 < Accumulation.slope x) : x ∈ wall (shift east) bit := by
  change x 0 ≠ x (0+east)
  rw [zero_add]
  intro e
  unfold Accumulation.slope spin at a
  rw [e] at a
  split_ifs at a <;> norm_num at a

theorem prohibits (a : 0 < Accumulation.slope (shift (step i) x)) (b : i < n) :
    x ∈ misses n := by
  intro z t
  by_contra k
  push Not at k
  have e (v : Site) (u : v ∈ box 1) : spin v (shift (step i) x) = spin v (shift (step i) z) := by
    rw [spin,spin,shift_apply,shift_apply,k]
    simp only [box,SpectralLaw.interval,Finset.mem_product,Finset.mem_Icc,step,along,Bool.false_eq_true,ite_false,
      Prod.fst_add,Prod.snd_add] at u ⊢
    omega
  have d : Accumulation.slope (shift (step i) x) = Accumulation.slope (shift (step i) z) := by
    rw [Accumulation.slope,Accumulation.slope,e 0 (by decide),e east (by decide),e north (by decide)]
  rw [d,neutral (PatternTable.closed _ _ _ t _)] at a
  exact a.false

theorem divisible (w : x ∈ LineLaw.orbit (shift east) bit p y)
    (a : 0 < Accumulation.slope (shift (step i) x)) : h ∣ i+(y.1.val+1) := by
  apply (Orbit.phase_wall (LineLaw.orbit_phase w) i).mp
  rw [iterate]
  exact (show (i • east) = step i from (AxialSum.along_nat false i).symm).symm ▸ positive a

theorem unique (w : x ∈ LineLaw.orbit (shift east) bit p y) (u : n ≤ h) (l : i < n)
    (r : j < n) (a : 0 < Accumulation.slope (shift (step i) x))
    (b : 0 < Accumulation.slope (shift (step j) x)) : i = j := by
  have ai := divisible w a
  have aj := divisible w b
  rcases lt_trichotomy i j with d|d|d
  · have z := Nat.le_of_dvd (show 0 < j+(y.1.val+1)-(i+(y.1.val+1)) by omega) (Nat.dvd_sub aj ai)
    omega
  · exact d
  · have z := Nat.le_of_dvd (show 0 < i+(y.1.val+1)-(j+(y.1.val+1)) by omega) (Nat.dvd_sub ai aj)
    omega

theorem individual (w : x ∈ LineLaw.orbit (shift east) bit p y) (u : n ≤ h) :
    charge n x ≤ (misses n).indicator (fun _ => (1:ℝ)) x := by
  by_cases v : ∃ i < n, 0 < Accumulation.slope (shift (step i) x)
  · obtain ⟨i,d,a⟩ := v
    rw [Set.indicator_of_mem (prohibits a d),charge]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr d)]
    refine (add_le_of_nonpos_left (Finset.sum_nonpos ?_)).trans ?_
    · intro j q
      obtain ⟨e,g⟩ := Finset.mem_erase.mp q
      exact le_of_not_gt fun b => e (unique w u (Finset.mem_range.mp g) d b a)
    · unfold Accumulation.slope spin
      split_ifs <;> norm_num
  · push Not at v
    exact (Finset.sum_nonpos fun i q => v i (Finset.mem_range.mp q)).trans
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem mean (inv : Invariant μ) (n : ℕ) : (∫ x, charge n x ∂μ) = n * rate μ := by
  have v (i : ℕ) : (∫ x, Accumulation.slope (shift (step i) x) ∂μ) = rate μ :=
    ((inv _).integral_comp' Accumulation.slope).trans (slope_mean μ)
  unfold charge
  rw [integral_finsetSum _ (fun _ _ => Corners.integrable (by fun_prop))]
  simp only [v,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem covers (p : 0 < h) (u : n ≤ h) :
    n * rate (CheckerMinimum.orbitLaw p false 1) ≤
      (CheckerMinimum.orbitLaw p false 1).real (misses n) := by
  let μ := CheckerMinimum.orbitLaw p false 1
  let _ : IsProbabilityMeasure μ := CheckerMinimum.probability p false 1
  have a : ∀ᵐ x ∂μ, charge n x ≤ (misses n).indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [CheckerMinimum.support p false 1] with x b
    obtain ⟨y,rfl⟩ := b
    exact individual (Board.orbit p false y) u
  have e : MeasurableSet (misses n) := (BlockTest.closed _ _).measurableSet
  have v := integral_mono_ae (Corners.integrable (f:=charge n) (by unfold charge; fun_prop))
    ((integrable_const 1).indicator e) a
  rw [mean (CheckerMinimum.stationary p false 1),integral_indicator_const _ e,smul_eq_mul,mul_one] at v
  exact v

theorem competitor {L : ℝ} (a : GroundStates.c n ≤ L) (l : L < threshold) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧
      energy μ L 0 < base ∧ n * rate μ ≤ μ.real (misses n) := by
  obtain ⟨h,w⟩ := LinePhase.select (J:=L) (alt:=true) (Or.inr l)
  have g : n ≤ h := GroundStates.staircase.2.1.le_iff_le.mp (a.trans w.2.2)
  obtain ⟨ν,b,i,r⟩ := Accumulation.beats l
  have q : LineGain.choice L h := Or.inr w
  have k := (StrongField.sharp q (lt_trans (by norm_num)
    (StrongField.uniform l.le (by norm_num : |(0:ℝ)| ≤ 3/5) h))).2.2.2 ν b i
  refine ⟨_,CheckerMinimum.probability w.1 false 1,CheckerMinimum.stationary w.1 false 1,
    ?_,covers w.1 g⟩
  rw [CheckerMinimum.tied w.1 q w.1 (Or.inl rfl)]
  exact k.1.trans_lt r

theorem strict (p : 0 < n) {J c : ℝ} (a : threshold ≤ J)
    (b : 2 * (J-threshold) / n < c) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧
      energy μ J 0 - base < c * μ.real (misses n) := by
  have e : (0:ℝ) < n := by exact_mod_cast p
  have z := (div_lt_iff₀ e).mp b
  have d : 0 < c := lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr a)) e.le) b
  let L := max (GroundStates.c n) (J-c*n/2)
  have g : L < threshold := max_lt
    ((LinePhase.below_width true p).trans (LinePhase.width_lt n)) (by linarith only [z])
  obtain ⟨μ,r,i,h,f⟩ := competitor (le_max_left _ _) g
  refine ⟨μ,r,i,?_⟩
  have w := ((GroundStates.rows threshold).2.2.2.2 μ r i).1
  rw [CriticalField.stripe_inf (ZeroField.selected (le_refl threshold)
    (FirstBand.lower_band FirstBand.above.le)),FirstBand.one,change μ threshold L] at w
  have u : 0 < rate μ := pos_of_mul_pos_right (by linarith only [w,h] :
    0 < 2*(threshold-L)*rate μ) (by linarith only [g])
  have m : J-c*n/2 ≤ L := le_max_right _ _
  have y : 2*(J-L) ≤ c*n := by linarith only [m]
  rw [change μ J L]
  linarith only [h,mul_le_mul_of_nonneg_right y u.le,mul_le_mul_of_nonneg_left f d.le]

end Dipolar.SeamPrice
