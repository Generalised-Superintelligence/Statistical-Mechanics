module

public import Dipolar.FieldCharge

/-!
# A refined insertion bound on the tuned strip
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.CellLabels Dipolar.OuterTile Dipolar.CellScore Dipolar.CellTest
open Dipolar.StripStep Dipolar.TunedStrip Dipolar.ShapeRecord
open Thermal Thermal.FillingCode Thermal.SecantRoot Thermal.FirstLevel
open scoped Classical
open Dipolar.CellInsertion
open Dipolar.FieldCharge
namespace Dipolar.CellGain

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable [Fintype A] {E : Input M W Ω} {z : ℕ → ℝ} {w α x y δ : ℝ} {m : ℕ}
variable {q : Λ} {D : Finset Site}

def distance (E : Input M W Ω) (m : ℕ) (δ : ℝ) :=
  slack m δ (mass (E.v+E.r)) (E.G * (8*δ))

structure Limits (E : Input M W Ω) (m : ℕ) (α x w δ : ℝ) : Prop where
  light : 0 ≤ α
  fixed : ratio (rate A) α < 1
  large : ratio (rate A) (E.τ/2) < 1
  positive : 0 ≤ δ
  room : (2+3*mass (E.v+E.r))*δ ≤ 1
  movement : |w| ≤ 8*δ
  coarse : offset E m ≤ 1
  fine : FrequencyGain.total m (rate A) α E.τ (x+1) ≤ δ

omit [Fintype A] in
theorem shift (E : Input M W Ω) (g : Cargo M q D)
    (k : |w| ≤ 8*δ) (f : CellScore.Field W) :
    |score (E.P w) q g.x (box g) f - score (E.P 0) q g.x (box g) f| ≤
      E.G * (8*δ) * HullBounds.size (CellGas.model (E.P w) q D (D.card+1)) g := by
  have i := CellShift.difference E.linear q g.x (box g) f w 0
  rw [sub_zero] at i
  rw [mul_comm]
  have v := zero_le_one.trans E.linear.nn
  exact i.trans (mul_le_mul (Nat.cast_le.mpr (card_le_card
    ((CellGas.model (E.P w) q D (D.card+1)).inside g)))
    (mul_le_mul_of_nonneg_left k v) (mul_nonneg v (abs_nonneg _)) (Nat.cast_nonneg _))

variable (b : Estimates E) (r : Roots (data E) z w) (d : Limits E m α x w δ)
  (j : FieldCharge.bound E q x)
include b r d j

theorem price {U : Finset Site} {src : Cargo M q D → ℝ}
    (a : StaticField.valid E.m E.v E.r (CellGas.model (E.P w) q D (D.card+1))
      (CellGas.mark (E.P w)) U src) (g : Cargo M q D) (p : box g ⊆ U)
    (s : ShapeTail.short record index m g) :
    let G := CellGas.model (E.P w) q D (D.card+1)
    G.cost g + src g + (2+mass (E.v+E.r))*η (data E)*HullBounds.size G g ≤ x+1 := by
  let G := CellGas.model (E.P w) q D (D.card+1)
  have h := CellGas.system q D (D.card+1) (E.fields w)
  obtain ⟨f,z,v⟩ := a
  have y := j D g f (StaticField.shrink h.main (MarkInteraction.shorter h) z p)
  obtain ⟨_,e⟩ := E.binary
  have l := ShapeRecord.layout (q := q) (Q := D) (n := D.card+1) e (CellGas.cost (E.P w))
    (CellGas.link (E.P w)) (CellGas.symmetric (E.P w)) (CellGas.diagonal (E.P w))
  have t : HullBounds.size G g ≤ 64^m :=
    (fence l g).trans (pow_le_pow_right₀ (by norm_num) s)
  have i : 0 ≤ (2+mass (E.v+E.r))*η (data E) + E.G*(8*η (data E)) := by
    have u := b.rates.nn
    have t := zero_le_one.trans E.linear.nn
    have v := BoundaryBudget.positive (BoundaryBudget.together h.main (MarkInteraction.shorter h))
    positivity
  dsimp only
  rw [v _ p,CellGas.shell]
  have a := d.coarse
  unfold offset slack ActivityWindow.width at a
  linarith only [a,(abs_le.mp (shift E g r.small f)).2,y,
    mul_le_mul_of_nonneg_left t i,b.rates.nn]

theorem estimate {S : Finset (Cargo M q D)}
    (a : ∀ g ∈ S, g.S.card ≤ m) (p : ∀ g : Cargo M q D,
      g.S.card ≤ m → g ∉ S → CellGas.cost (E.P 0) g ≤ y) :
    let v := distance E m δ
    let R := CountedLevels.activity S (CellGas.cost (E.P 0))
    exp (-v) * R ≤ FinalPressure.free (data E) w q D 0 ∧
    FinalPressure.free (data E) w q D 0 ≤
      exp v * R + D.card * error m (rate A) α E.τ y v := by
  let G := CellGas.model (E.P w) q D (D.card+1)
  have h := CellGas.system q D (D.card+1) (E.fields w)
  have u : ShapePrice.Suppressed G (CellGas.mark (E.P w)) E.m E.v E.r record index E.τ :=
    fun y => suppression b r q D D.card y
  obtain ⟨_,f⟩ := E.binary
  have l := ShapeRecord.layout (q := q) (Q := D) (n := D.card+1) f (CellGas.cost (E.P w))
    (CellGas.link (E.P w)) (CellGas.symmetric (E.P w)) (CellGas.diagonal (E.P w))
  have k := MarkInteraction.dilute h b.rates.nn b.room (ShapePrice.frequency l b.small u)
  have o := StaticField.absent h.main (MarkInteraction.shorter h) E.m G (CellGas.mark (E.P w)) D
  have n := FrequencyGain.improve k l b.tau d.large d.light d.fixed
    (fun v => u v) (fun v g h s => price b r d j v g h s) d.positive d.room d.fine
  have v := zero_le_one.trans E.linear.nn
  have c : 0 ≤ E.G * (8*δ) := mul_nonneg v (mul_nonneg (by norm_num) d.positive)
  have i (g : Cargo M q D) : ShapeTail.short record index m g ↔ g.S.card ≤ m := by
    rw [← ShapeRecord.length]
    exact Nat.succ_le_iff.symm
  dsimp only
  rw [finite b r]
  apply CountedLevels.estimate n l o c (fun g => shift E g d.movement 0) b.tau d.large
    (fun _ e => u (k.restrict o e)) d.light d.fixed
  exact ⟨fun g b => ⟨g.domain,(i g).mpr (a g b)⟩,fun g _ f j => p g ((i g).mp f) j⟩

end Dipolar.CellGain
