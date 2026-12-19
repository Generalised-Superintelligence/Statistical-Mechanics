module

public import Dipolar.CellTest
public import Thermal.FirstLevel

/-!
# First-activity bounds on the limiting strip

In a domain D we use the cutoff |D| + 1. It accommodates every
possible hull. Suppression is available on this very strip, so
an estimate on the tail of the sequence of tuned roots is unnecessary.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.CellLabels Dipolar.OuterTile Dipolar.CellScore Dipolar.CellTest
open Dipolar.StripStep Dipolar.TunedStrip Dipolar.ShapeRecord
open Thermal Thermal.FillingCode Thermal.SecantRoot Thermal.FirstLevel
open scoped Classical
namespace Dipolar.CellInsertion

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable [Fintype A] {E : Input M W Ω} {z : ℕ → ℝ} {w α x y : ℝ} {m : ℕ}

abbrev Cargo (M : CellLabels.System A Λ) (q : Λ) (D : Finset Site) :=
  Tile M q D (D.card+1)

def offset (E : Input M W Ω) (m : ℕ) :=
  slack m (η (data E)) (mass (E.v+E.r)) (E.G * (8*η (data E)))

def expense (E : Input M W Ω) (m : ℕ) (α y : ℝ) :=
  error m (ShapeRecord.rate A) α E.τ y (offset E m)

variable (b : Estimates E) (r : Roots (data E) z w)
include b r

theorem suppression (q : Λ) (D : Finset Site) (n : ℕ) :
    ShapePrice.Suppressed (CellGas.model (E.P w) q D (n+1)) (CellGas.mark (E.P w))
      E.m E.v E.r record index E.τ := by
  obtain ⟨a,f,h⟩ := r.balance n
  have t := (TunedStrip.inside b.rates r n).2
  have j := BareCharge.charge E.linear h (TunedStrip.bound b.rates r n) t (b.bare q D (n+1))
  have d : 0 ≤ E.G := zero_le_one.trans E.linear.nn
  have k : E.G*radius n*((n+1:ℕ):ℝ) ≤ E.G := by
    rw [mul_assoc,radius,div_mul_cancel₀ _ (by positivity),mul_one]
  let v := E.fields w
  intro U src y
  exact EraseContour.suppression (CellGas.system q D (n+1) v) f
    (CellShift.near E.linear E.d E.m E.v E.r t)
    (CellPeel.surgery E.d v (mul_nonneg d (SecantRoot.positive n).le) k j) b.rates.cost d y

theorem finite (q : Λ) (D : Finset Site) :
    FinalPressure.free (data E) w q D 0 =
      log (HullGas.Z (CellGas.model (E.P w) q D (D.card+1)) D 0) := by
  have f := E.fields w
  have v := CellGas.system q D (D.card+1) f
  have o := StaticField.zero v.main (MarkInteraction.shorter v) E.m D
  rw [← CellTest.stable E w (r.small.trans b.rates.small) q D 0 o (D.card+1) (Nat.le_succ _)]
  have k := CellPartition.exact (E.P w) E.d (Subset.refl D) (f := 0)
    (fun _ _ => rfl) q (D.card+1)
  rw [show StaticField.score _ (CellGas.mark (E.P w)) 0 = (0 : Cargo M q D → ℝ) by
    ext; simp [StaticField.score]] at k
  exact k

theorem estimate (q : Λ) (D : Finset Site) (t₀ : 0 ≤ α) (e₀ : ratio (rate A) α < 1)
    (e : ratio (rate A) (E.τ/2) < 1) {S : Finset (Cargo M q D)}
    (a : ∀ g ∈ S, g.S.card ≤ m ∧ CellGas.cost (E.P 0) g = x)
    (p : ∀ g : Cargo M q D, g.S.card ≤ m → g ∉ S → CellGas.cost (E.P 0) g ≤ y) :
    S.card * exp (x-offset E m) ≤ FinalPressure.free (data E) w q D 0 ∧
    FinalPressure.free (data E) w q D 0 ≤
      S.card * exp (x+offset E m) + D.card * expense E m α y := by
  let G := CellGas.model (E.P w) q D (D.card+1)
  have h := CellGas.system q D (D.card+1) (E.fields w)
  have u : ShapePrice.Suppressed G (CellGas.mark (E.P w)) E.m E.v E.r record index E.τ :=
    fun y => suppression b r q D D.card y
  obtain ⟨_,j⟩ := E.binary
  have l := ShapeRecord.layout (q := q) (Q := D) (n := D.card+1) j (CellGas.cost (E.P w)) (CellGas.link (E.P w))
    (CellGas.symmetric (E.P w)) (CellGas.diagonal (E.P w))
  have k := MarkInteraction.dilute h b.rates.nn b.room (ShapePrice.frequency l b.small u)
  have o := StaticField.absent h.main (MarkInteraction.shorter h) E.m G (CellGas.mark (E.P w)) D
  have v := zero_le_one.trans E.linear.nn
  have s : 0 ≤ E.G * (8*η (data E)) := mul_nonneg v (mul_nonneg (by norm_num) b.rates.nn)
  have y₁ (g : Cargo M q D) :
      |G.cost g - CellGas.cost (E.P 0) g| ≤ E.G * (8*η (data E)) * HullBounds.size G g := by
    have i := CellShift.difference E.linear q g.x (box g) 0 w 0
    rw [sub_zero] at i
    rw [mul_comm]
    exact i.trans (mul_le_mul (Nat.cast_le.mpr (card_le_card (G.inside g)))
      (mul_le_mul_of_nonneg_left r.small v) (mul_nonneg v (abs_nonneg _))
      (Nat.cast_nonneg _))
  have y₂ (g : Cargo M q D) : ShapeTail.short record index m g ↔ g.S.card ≤ m := by
    rw [← ShapeRecord.length]
    exact Nat.succ_le_iff.symm
  rw [finite b r]
  apply FirstLevel.estimate k l o s y₁ b.tau e (fun _ i => u (k.restrict o i)) t₀ e₀
  exact ⟨fun g b => ⟨g.domain,(y₂ g).mpr (a g b).1,(a g b).2⟩,
    fun g _ f j => p g ((y₂ g).mp f) j⟩

end Dipolar.CellInsertion
