module

public import Dipolar.CellVariation

/-!
# An occupation error uniform in the finite domain
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow
open Dipolar.ThermalDisplacement
open Dipolar.BoundaryBudget (mass)
open Thermal Thermal.HullGas Thermal.HullBounds Thermal.FillingCode
open scoped Classical
open Dipolar.CellTest Dipolar.ShapeRecord Dipolar.CellGain
open Dipolar.CellVariation (gas)
open Thermal.WeightedLevels
namespace Dipolar.CellComparison

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable [Fintype A] {E : Input M W Ω} {z : ℕ → ℝ} {w α x X y δ R : ℝ} {m : ℕ}
variable {q : Λ} {D : Finset Site}

theorem accuracy (b : Estimates E) (r : TunedStrip.Roots (data E) z w)
    (d : Limits E m α x w δ) (j : FieldCharge.bound E q x)
    (s : distance E m δ ≤ 1) (e : distance E m δ * exp X ≤ R) (t : exp y ≤ R)
    (u : exp (-(m*(E.τ/2))) * budget (rate A) (E.τ/2) ≤ R)
    {S : Finset (Cargo M q D)} (a : ∀ g ∈ S, g.S.card ≤ m)
    (p : ∀ g : Cargo M q D, g ∉ S → CellGas.cost (E.P 0) g ≤ y)
    (f : ∀ g : Cargo M q D, CellGas.cost (E.P 0) g ≤ X) :
    let G := CellGas.model (E.P w) q D (D.card+1)
    ∃ valid, Dilute G valid δ (mass (E.v+E.r)) ∧ valid D 0 ∧
      ∑ g, |chance G D 0 g - atom S (CellGas.cost (E.P 0)) g| * size G g ≤
        D.card * (loss m (rate A) α * R) := by
  let G := CellGas.model (E.P w) q D (D.card+1)
  have h := CellGas.system q D (D.card+1) (E.fields w)
  have i : ShapePrice.Suppressed G (CellGas.mark (E.P w)) E.m E.v E.r record index E.τ :=
    fun z => suppression b r q D D.card z
  obtain ⟨_,k⟩ := E.binary
  have l := ShapeRecord.layout (q := q) (Q := D) (n := D.card+1) k (CellGas.cost (E.P w))
    (CellGas.link (E.P w)) (CellGas.symmetric (E.P w)) (CellGas.diagonal (E.P w))
  have v := MarkInteraction.dilute h b.rates.nn b.room (ShapePrice.frequency l b.small i)
  have o := StaticField.absent h.main (MarkInteraction.shorter h) E.m G (CellGas.mark (E.P w)) D
  have n := FrequencyGain.improve v l b.tau d.large d.light d.fixed
    (fun y => i y) (fun y g h s => CellGain.price b r d j y g h s) d.positive d.room d.fine
  have c : 0 ≤ E.G * (8*δ) :=
    mul_nonneg (zero_le_one.trans E.linear.nn) (mul_nonneg (by norm_num) d.positive)
  have u₀ (g : Cargo M q D) : ShapeTail.short record index m g ↔ g.S.card ≤ m := by
    rw [← ShapeRecord.length]
    exact Nat.succ_le_iff.symm
  have w₀ : CountedLevels.ListAt G D record index m (CellGas.cost (E.P 0)) S y :=
    ⟨fun g b => ⟨g.domain,(u₀ g).mpr (a g b)⟩, fun g _ _ v => p g v⟩
  have r₀ : ActivityWindow.width m δ (mass (E.v+E.r)) (E.G*(8*δ)) ≤ distance E m δ :=
    le_add_of_nonneg_left (mul_nonneg (by norm_num) d.positive)
  refine ⟨_,n,o,weighted l b.tau d.large d.light d.fixed (i o) w₀ ?_ ((exp_pos _).le.trans t) u⟩
  exact isolated n l o c (fun g => CellGain.shift E g d.movement 0) f w₀ (r₀.trans s)
    ((mul_le_mul_of_nonneg_right r₀ (exp_pos _).le).trans e) t

end Dipolar.CellComparison
