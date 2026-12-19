module

public import Dipolar.ThermalSymmetry

/-!
# A pressure corner at every fixed dipolar width crossing

At exponent three, both rows of the stripe table have a positive
temperature transition near every fixed zero-temperature tie. The
same exchange works for every translate and both orientations.
All constants may depend on the width. No regularity in temperature
is asserted by the construction.
-/

@[expose] public section
noncomputable section
open Filter Dipolar.PlaneKernel Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.CellHamiltonian Dipolar.ThermalInput
open Dipolar.StripStep Dipolar.TunedStrip
open Thermal Thermal.Specification Thermal.Pure Thermal.SquareSignal
open Thermal.StripeSignal Thermal.Crossing
open scoped Classical

namespace Dipolar.SpinCorner

variable {h : ℕ} {t : Bool} {β J e : ℝ} (c : Choice h t)

theorem estimates {A : OrbitPair} (c : A.Setup) : ∀ᶠ β in atTop, ∀ b : 0 < β, CellTest.Estimates (tables c b.le) := by
  filter_upwards [SpinRates.rates c,SpinRates.rare c,SpinRates.room c,SpinRates.bare c]
    with β r s k u
  intro b
  exact ⟨r b.le,mul_nonneg b.le (positive c).le,cheap c b.le,s,k,scale c b.le,u b,
    ThermalSymmetry.neutral c b,LabelPressure.periodic c b,LabelPressure.same c b⟩

def pinned (h : ℕ) (t : Bool) (β J e : ℝ) :=
  ∀ q, Patterns.both h t q →
    ∃ μ : Law Plane, IsGibbs (dipolar J) β μ ∧ ∀ i, errorAt q i μ ≤ e

def jump (β J : ℝ) :=
  derivWithin (Periodic.pressure 3 β) (Set.Ioi J) J -
    derivWithin (Periodic.pressure 3 β) (Set.Iio J) J

theorem states (b : 0 < β) (u : CellTest.Estimates (tables c b.le)) :
    ∃ J, |J - exchange t h| ≤ 8*SpinRates.error c β/(β*separation h) ∧
      pinned h t β J (SpinRates.error c β) := by
  have s := CellTest.tests u
  obtain ⟨z,w,r⟩ := construct u.rates (CellTest.base _) s
  refine ⟨shift β (exchange t h) h w,?_,?_⟩
  · have y := mul_pos b (separation_bounds c.pos).1
    rw [shift,add_sub_cancel_left,abs_div,abs_of_pos y]
    exact div_le_div_of_nonneg_right r.small y.le
  · intro x a
    let q : Labels h t := ⟨GibbsEnergy.config x,(patterns c.pos t x).mpr a⟩
    have f := BinaryEnergy.physical_flips c b w q
    have d : SpinTable.state q.val = x := SpinTable.pack x
    rw [d] at f
    exact TunedGibbs.gibbs u.rates s r (q := q) (P := dipolar _) (β := β)
      (ref := x) (FullCells.finite f)

theorem distinct (q x : State) (v : q ≠ x) {μ ν : Law Plane}
    (a : ∀ i, errorAt q i μ ≤ e) (b : ∀ i, errorAt x i ν ≤ e) (l : 2*e < 1) :
    μ ≠ ν := by
  rintro rfl
  obtain ⟨i,g⟩ := Function.ne_iff.mp v
  linarith only [error_complement g μ,a i,b i,l]

theorem corner (p : 0 < h) (b : 0 < β) (v : pinned h t β J e) (d : 16*e < separation h) :
    β*(separation h-16*e) ≤ jump β J ∧ ¬ DifferentiableAt ℝ (Periodic.pressure 3 β) J := by
  obtain ⟨μ,a,j⟩ := v _ (Or.inl (Patterns.reference ..))
  obtain ⟨ν,y,k⟩ := v _ (Or.inr (Patterns.reference ..))
  have u : β*(separation h-16*e) ≤ jump β J := by
    rw [show 16*e = 8*(e+e) by ring]
    exact stripe_jump p t (s := 3) (by norm_num) b a y j k
  refine ⟨u,fun g => ?_⟩
  rw [jump,g.derivWithin (uniqueDiffWithinAt_Ioi J),
    g.derivWithin (uniqueDiffWithinAt_Iio J),sub_self] at u
  exact (mul_pos b (sub_pos.mpr d)).not_ge u

theorem laws (s : pinned h t β J e) (l : 2*e < 1) :
    ∃ f : {q // Patterns.both h t q} → Law Plane, Function.Injective f ∧
      ∀ q, IsGibbs (dipolar J) β (f q) ∧ ∀ i, errorAt q.val i (f q) ≤ e := by
  choose f u using fun q : {q // Patterns.both h t q} => s q.val q.2
  exact ⟨f,fun q x v => by
    by_contra d
    exact distinct _ _ (mt Subtype.ext d) (u q).2 (u x).2 l v,u⟩

/-- Every fixed ordinary and staggered crossing, with an explicit error scale. -/
theorem crossings (p : 0 < h) (t : Bool) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ β : ℝ in atTop, ∃ J : ℝ,
      |J - exchange t h| ≤ 8*Real.exp (-(β*a))/(β*separation h) ∧
      (∃ f : {q // Patterns.both h t q} → Law Plane, Function.Injective f ∧
        ∀ q, IsGibbs (dipolar J) β (f q) ∧ ∀ i, errorAt q.val i (f q) ≤ Real.exp (-(β*a))) ∧
      β*(separation h-16*Real.exp (-(β*a))) ≤ jump β J ∧
      ¬ DifferentiableAt ℝ (Periodic.pressure 3 β) J := by
  obtain ⟨d⟩ := exists_choice p t
  refine ⟨price d/2,half_pos (positive d),?_⟩
  filter_upwards [estimates d,SpinRates.exponential d,SpinRates.small d,eventually_gt_atTop (0:ℝ)]
    with β v e r b
  change 16 * SpinRates.error d β < separation h at r
  obtain ⟨J,j,s⟩ := states d b (v b)
  obtain ⟨l,w⟩ := corner p b s r
  obtain ⟨f,i,u⟩ := laws s (by linarith only [r,(separation_bounds p).2])
  refine ⟨J,j.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (by norm_num)) (mul_pos b (separation_bounds p).1).le),
    ⟨f,i,fun q => ⟨(u q).1,fun k => ((u q).2 k).trans e⟩⟩,?_,w⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left e (by norm_num)) _) b.le).trans l

end Dipolar.SpinCorner
