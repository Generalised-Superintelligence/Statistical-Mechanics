module

public import Dipolar.LabelMotion

/-!
# Choice of lengths for each fixed crossing

Choose a neutral period, a small detection window, a defect cost,
a tail cutoff and finally a larger cell window, in that order.
The two windows are kept distinct in the inequalities.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.PatternTable Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.SpinWindow Dipolar.LocalizedEnergy Dipolar.WindowCost
open Dipolar.DefectChannels (clean)
open scoped Classical

namespace Dipolar.SpinCutoff

abbrev Model (h : ℕ) (t : Bool) := listed (exchange t h)

theorem width {h : ℕ} (p : 0 < Thermal.Crossing.separation h) : 0 < h := by
  by_contra! u
  rw [Nat.eq_zero_of_le_zero u] at p
  norm_num [Thermal.Crossing.separation] at p

abbrev stripePair (h : ℕ) (t : Bool) : OrbitPair where
  R := Exponent.cube
  J := exchange t h
  b := Thermal.StripeSignal.value h t
  gap := Thermal.Crossing.separation h
  family := Model h t
  kind := kind
  rep v := rep (width v) t

abbrev Choice (h : ℕ) (t : Bool) := (stripePair h t).Setup

variable {h : ℕ} {t : Bool}

theorem Choice.pos (c : Choice h t) : 0 < h := width c.data.sep

theorem closed (h : ℕ) (t : Bool) : OrbitMixtures.Closed (Model h t) := PatternTable.closed _ _

private theorem translation (q : Labels h t) (i : Site) :
    kind (⟨_,SpinCutoff.closed h t _ q.2 i⟩ : Labels h t) = kind q := by
  unfold kind
  apply decide_eq_decide.mpr
  change Thermal.Patterns.orbit _ _ (SpinTable.state (shift i q.val)) ↔ _
  rw [LabelSlope.moved]
  refine ⟨fun a => ?_,fun a => Thermal.Patterns.translates a _⟩
  have e (q : Thermal.SquareSignal.State) (j : Thermal.SquareSignal.Plane) :
      Thermal.Patterns.move (Thermal.Patterns.move q j) (-j) = q := by
    ext; simp [Thermal.Patterns.move]
  simpa only [e] using Thermal.Patterns.translates a (-GibbsEnergy.point.symm i)

theorem regular (p : 0 < h) (t : Bool) : (stripePair h t).Regular where
  sep := (Thermal.Crossing.separation_bounds p).1
  finite := (GroundStates.rows _).1
  closed := closed h t
  symmetric := LabelMotion.symmetric p t
  right := LabelSlope.right p t
  generates := LabelMotion.from_rep p
  same := translation
  repeats _ v := by obtain ⟨_,_,e⟩ := v; exact NeutralStencil.repeats e
  anti _ v := by obtain ⟨_,_,e⟩ := v; exact NeutralStencil.anti e
  signal q _ r := LabelSlope.formula p q r

theorem exists_choice (p : 0 < h) (t : Bool) : Nonempty (Choice h t) := by
  apply OrbitPair.setup (regular p t)
  obtain ⟨k,u⟩ := SpinWindow.eventually (GroundStates.rows _).1 (closed h t)
  obtain ⟨κ,b,g⟩ := Peierls.all (side p t).1 (square k)
  exact ⟨k,u k le_rfl,κ,b,fun x v D z m => (g x v D z m).2⟩

variable {A : OrbitPair} (c : A.Setup)

abbrev cells := model c.large

theorem stencil_large : stencil c.n ⊆ square c.d := c.stencil_in.trans (increase c.le)

theorem neutral (x : Config) (v : A.family x) : clean (SpectralLaw.box c.n) (c.n+1) x :=
  OrbitPair.neutral c x v

theorem clean_at {x : Config} {i : Site} (v : i ∉ PeriodizeChange.sites A.family (square c.k) x) :
    PeriodMark.read c.n x i = 0 := by
  obtain ⟨q,z⟩ := (reads_iff c.data.closed c.small).mpr v
  refine (PeriodMark.local_read (y := q.val) (j := i) ?_).trans
    (PeriodMark.absent (neutral c q.val q.2 i))
  exact fun a u => congrFun z ⟨a,c.stencil_in u⟩

theorem pure_energy (x : Config) (v : A.family x) :
    A.R.bulk (pair (law c.n x)) A.J = OrbitPair.origin c := OrbitPair.tied c ⟨x,v⟩

theorem tilt (q : A.Label) (J : ℝ) :
    CoreFunctional.value A.R c.n c.B q.val J =
      OrbitPair.origin c - (J-A.J) * (A.b + A.gap * CellShift.flag (A.kind q)) := by
  have r := c.period q.val q.2
  rw [CoreFunctional.reference A.R r (neutral c _ q.2),← c.data.signal q r,
    ← pure_energy c _ q.2]
  unfold Exponent.bulk LabelSlope.slope
  ring

end Dipolar.SpinCutoff
