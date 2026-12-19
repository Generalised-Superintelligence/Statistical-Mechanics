module

public import Dipolar.ExpandingSquares
public import Dipolar.SpinCorner
public import Thermal.Curve

/-!
# Pure stripe phases for the inverse cube

The spin estimates apply to all finite tests at the limiting
exchange. At each fixed tie, all the states use the same spatial
bound. The jump separates the two widths and the pointwise error
separates different patterns within a width.
-/

@[expose] public section
noncomputable section
open Filter Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.ThermalInput Dipolar.TunedStrip Dipolar.SpinCorner
open Thermal Thermal.Specification Thermal.Pure Thermal.SquareSignal
open Thermal.StripeSignal Thermal.Crossing Thermal.KernelMixing
open scoped Classical
namespace Dipolar.PureCrossing

variable {h : ℕ} {t : Bool} {β J e l : ℝ} {c : Choice h t} {z : ℕ → ℝ} {w : ℝ}

def family (h : ℕ) (t : Bool) (β J e : ℝ) :=
  ∃ W : Kernel Plane, ∃ f : {q // Patterns.both h t q} → Law Plane, Function.Injective f ∧
    ∀ q, Phase.Ordered (dipolar J) β q.val e (Related q.val) (f q) ∧ Controlled W (f q)

theorem enlarge (u : family h t β J e) (a : e ≤ l) : family h t β J l := by
  obtain ⟨W,f,i,m⟩ := u
  refine ⟨W,f,i,fun q => ⟨?_,(m q).2⟩⟩
  have x := (m q).1
  exact ⟨x.pure,fun k => (x.pin k).trans a,x.correlations,x.symmetry⟩

theorem ordered (v : 0 < β) (b : CellTest.Estimates (tables c v.le))
    (r : Roots (CellTest.data (tables c v.le)) z w) :
    family h t β (shift β (exchange t h) h w) (SpinRates.error c β) := by
  have u (q : {x // Patterns.both h t x}) : ∃ μ : Law Plane,
      Phase.Ordered (dipolar (shift β (exchange t h) h w)) β q.val (SpinRates.error c β)
        (Related q.val) μ ∧ Controlled (SpinDecay.kernel b) μ := by
    let y : Labels h t := ⟨GibbsEnergy.config q.val,(patterns c.pos t q.val).mpr q.property⟩
    have a := ExpandingSquares.ordered (v := v) b r y
    rw [show SpinTable.state y.val = q.val from SpinTable.pack _] at a
    exact a
  choose f a using u
  have s : 8*SpinRates.error c β ≤ 1 := b.rates.small
  refine ⟨_,f,fun q x m => ?_,a⟩
  by_contra d
  exact Phase.distinct (a q).1 (a x).1 (by linarith only [s]) (mt Subtype.ext d) m

theorem reference (s : family h t β J e) : pinned h t β J e := by
  obtain ⟨W,f,_,u⟩ := s
  intro q v
  exact ⟨_,(u ⟨q,v⟩).1.pure.1,(u ⟨q,v⟩).1.pin⟩

theorem transition (p : 0 < h) (v : 0 < β) (d : 16*e < separation h)
    (s : family h t β J e) : Transition (s := 3) (by norm_num) β J h t e e := by
  obtain ⟨m,n⟩ := corner p v (reference s) d
  obtain ⟨W,f,i,u⟩ := s
  let a : {q // Patterns.both h t q} := ⟨_,Or.inl (Patterns.reference ..)⟩
  let b : {q // Patterns.both h t q} := ⟨_,Or.inr (Patterns.reference ..)⟩
  exact ⟨⟨f a,f b,(u a).1,(u b).1,fun z => stripe_ne p t (congrArg Subtype.val (i z))⟩,
    by rw [show 8*(e+e) = 16*e by ring]; exact m,n⟩

theorem unique (p : 0 < h) (v : 0 < β) (d : 16*e < separation h)
    (s : family h t β J e) {K : ℝ} (s' : family h t β K e) : J = K :=
  Curve.unique (s := 3) (by norm_num) v p (by linarith only [d] : 8*(e+e) < separation h)
    (transition p v d s) (transition p v d s')

/-- Existence, summable correlations, symmetry, a pressure corner, and uniqueness
among exchanges carrying the two families at the stated accuracy. -/
theorem crossings (p : 0 < h) (t : Bool) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ β : ℝ in atTop, ∃ J : ℝ,
      |J - exchange t h| ≤ 8*Real.exp (-(β*a))/(β*separation h) ∧
      family h t β J (Real.exp (-(β*a))) ∧
      0 < β*(separation h-16*Real.exp (-(β*a))) ∧
      β*(separation h-16*Real.exp (-(β*a))) ≤ jump β J ∧
      ¬ DifferentiableAt ℝ (Periodic.pressure 3 β) J ∧
      ∀ K, family h t β K (Real.exp (-(β*a))) → K = J := by
  obtain ⟨c⟩ := exists_choice p t
  let a := price c/2
  have u : 0 < a := half_pos (positive c)
  have l : Tendsto (fun β => 16*Real.exp (-(β*a))) atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (StripCooling.linear u))).const_mul (16:ℝ)
  refine ⟨a,u,?_⟩
  filter_upwards [SpinCorner.estimates c,SpinRates.exponential c,eventually_gt_atTop (0:ℝ),
    l.eventually (gt_mem_nhds (separation_bounds p).1)] with β b e v d
  have g := b v
  obtain ⟨z,w,r⟩ := construct g.rates (CellTest.base _) (CellTest.tests g)
  have s := enlarge (ordered v g r) e
  have k := corner p v (reference s) d
  refine ⟨_,?_,s,mul_pos v (sub_pos.mpr d),k.1,k.2,fun _ q => unique p v d q s⟩
  have y := mul_pos v (separation_bounds p).1
  rw [shift,add_sub_cancel_left,abs_div,abs_of_pos y]
  exact div_le_div_of_nonneg_right (r.small.trans
    (mul_le_mul_of_nonneg_left e (by norm_num))) y.le

end Dipolar.PureCrossing
