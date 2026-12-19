module

public import Dipolar.Peierls
public import Dipolar.DensityConverse

/-!
# The unique obstruction to a linear defect bound

A good plaquette of a width-one stripe has zero sum of the two
outgoing nearest-neighbor products. A positive defect bound would
therefore preserve the minimum on a left neighborhood of the
accumulation exchange. Every such neighborhood contains a checkerboard
with strictly lower energy. This proves necessity without computing
the asymptotic density of reversals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.Stationary Dipolar.PatternTable Dipolar.SpectralLaw
open Dipolar.OpenHamiltonian Dipolar.StripeGeometry Dipolar.AxialSum
open Dipolar.BlockTest Dipolar.PeriodizeChange
open Dipolar.PlaneEnergy (energy bulk)
open Dipolar.Corners (east north)
open Dipolar.Moments (threshold)
open Dipolar.EdgeInterpolation (base)

namespace Dipolar.Accumulation

def slope (x : Config) := -(spin 0 x * spin east x + spin 0 x * spin north x) / 2

variable {x : Config} {J c : ℝ} {μ : Measure Config} [IsProbabilityMeasure μ]

theorem neutral (g : listed threshold x) : slope x = 0 := by
  rw [GroundStates.accumulation] at g
  obtain ⟨p,v,y,rfl⟩ := g
  have u := patterned p v y
  have a : spin (along v 1) (StripeGeometry.sample p v y) =
      -spin 0 (StripeGeometry.sample p v y) := by
    simpa only [zero_add,Nat.cast_one] using anti p v y 0
  have b : spin (along (!v) 1) (StripeGeometry.sample p v y) =
      spin 0 (StripeGeometry.sample p v y) := by
    rw [AdjacentPeriod.read u,AdjacentPeriod.read u 0]
    cases v <;> rfl
  change slope (StripeGeometry.sample p v y) = _
  cases v
  · change spin east _ = _ at a
    change spin north _ = _ at b
    rw [slope,a,b]
    ring
  · change spin north _ = _ at a
    change spin east _ = _ at b
    rw [slope,a,b]
    ring

theorem local_bound (x : Config) : slope x ≤
    (bad (listed threshold) (box 1)).indicator (fun _ => (1:ℝ)) x := by
  by_cases a : x ∈ bad (listed threshold) (box 1)
  · rw [Set.indicator_of_mem a]
    unfold slope spin
    split_ifs <;> norm_num
  rw [Set.indicator_of_notMem a]
  unfold bad at a
  simp only [Set.mem_ofPred_eq] at a
  push Not at a
  obtain ⟨y,k,t⟩ := a
  have s (i : PlaneKernel.Site) (b : i ∈ box 1) : spin i x = spin i y := by rw [spin,spin,t i b]
  have e : slope x = slope y := by rw [slope,slope,s 0 (by decide),s east (by decide),s north (by decide)]
  exact (e.trans (neutral k)).le

theorem slope_mean (μ : Measure Config) [IsProbabilityMeasure μ] :
    -(pair μ east + pair μ north) / 2 ≤ μ.real (bad (listed threshold) (box 1)) := by
  have e := (closed (listed threshold) (box 1)).measurableSet
  have t := integral_mono (Corners.integrable (μ:=μ) (f:=slope) (by unfold slope; fun_prop))
    ((integrable_const 1).indicator e) local_bound
  unfold slope at t
  rw [integral_indicator_const _ e,smul_eq_mul,mul_one,integral_div,integral_neg,
    integral_add (pair_int _ _) (pair_int _ _)] at t
  exact t

theorem beats (l : J < threshold) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧ energy μ J 0 < base := by
  obtain ⟨h,w⟩ := LinePhase.select (J:=J) (alt:=true) (Or.inr l)
  have q : LineGain.choice J h := Or.inr w
  obtain ⟨μ,pr,i,m⟩ := CheckerMinimum.attained q 0
  refine ⟨μ,pr,i,?_⟩
  have a := LineGain.width_minimum q 0
  have n : LineGain.value J h < LineGain.value J 0 := by
    refine lt_of_le_of_ne a.1 ?_
    intro e
    rcases a.2.mp e.symm with b|b
    · exact w.1.ne' b.1
    · exact (lt_irrefl _) b.2.1
  rw [LineGain.origin] at n
  rw [m,← Plateau.matching]
  unfold CheckerBound.reference LineGain.gain bulk PlaneEnergy.first
  simp only [PlaneEnergy.neel,SpectralGap.sign_zero,SpectralGap.sign_one,
    LineGain.origin]
  linarith only [n]

theorem failure (g : listed threshold x) (h : 0 < c) :
    ¬ DensityConverse.Test threshold c (listed threshold) 1 x := by
  intro t
  have a := (GroundStates.rows threshold).2.2.2.1 x g (fun _ => 0)
  have m := ZeroField.selected (le_refl threshold) (FirstBand.lower_band FirstBand.above.le)
  have v : Tendsto (fun n => density n x threshold 0) atTop (𝓝 base) := by
    simpa only [shift_zero,CriticalField.stripe_inf m,FirstBand.one] using a
  obtain ⟨μ,p,i,u⟩ := beats (J:=threshold-c/2) (by linarith only [h])
  have r := (mul_le_mul_of_nonneg_left (slope_mean μ) h.le).trans
    (DensityConverse.converse h t v i)
  unfold energy bulk at u r
  unfold east north at r
  linarith only [r,u]

theorem no_bound (g : listed threshold x) (h : 0 < c) {S : Finset PlaneKernel.Site}
    (s : box 1 ⊆ S) :
    ∃ F : Finset PlaneKernel.Site, ∃ y, FiniteChange.Agrees F x y ∧
      FiniteChange.difference threshold F x y < c * ((sites (listed threshold) S y).ncard:ℝ) := by
  by_contra i
  push Not at i
  apply failure g h
  intro F y p
  have z : ClosedUnderShifts (listed threshold) := PatternTable.closed _ _
  have a := PeriodizeChange.finite z g p S
  have v : sites (listed threshold) (box 1) y ⊆ sites (listed threshold) S y := by
    intro j f q k
    obtain ⟨b,e,r⟩ := f q k
    exact ⟨b,s e,r⟩
  exact ⟨a.subset v,(mul_le_mul_of_nonneg_left
    (by exact_mod_cast Set.ncard_le_ncard v a) h.le).trans (i F y p)⟩

theorem exact_criterion (J : ℝ) : PeriodizeChange.Peierls J (listed J) ↔ J ≠ threshold := by
  refine ⟨?_,Peierls.all⟩
  rintro p rfl
  obtain ⟨x,g⟩ := (GroundStates.rows threshold).2.2.1
  obtain ⟨c,h,m⟩ := p (box 1)
  exact failure g h (m x g)

end Dipolar.Accumulation
