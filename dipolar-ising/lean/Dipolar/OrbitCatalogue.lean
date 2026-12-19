module

public import Dipolar.PeriodAgreement
public import Dipolar.OrbitEnergy

/-!
# Joint expansion from the physical changes of the two backgrounds
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open Dipolar.CargoRealization Dipolar.LevelMultiplicity Dipolar.OrbitUniqueness
open Dipolar.CargoRadius (radius)
open Dipolar.TiledSquare (tile)
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open scoped Classical
namespace Dipolar.OrbitCatalogue

variable {O : OrbitPair} {q r : O.Label} {c : O.Setup} {a b A B Y E d : ℝ}
  {m n : ℕ} {J : ℝ → ℝ} {f : O.Label → Laws} {S : Finset ℝ}

def contrast (q r : O.Label) (m n : ℕ) (E : ℝ) := density q m E - density r n E
def summed (S : Finset ℝ) (D : ℝ → ℝ) (β : ℝ) := ∑ E ∈ S, D E * mode E β
def covers (q r : O.Label) (B : ℝ) (S : Finset ℝ) :=
  ∀ E, E ∈ S ↔ E ≤ B ∧ (occurs q E ∨ occurs r E)

theorem catalogue (p : Nonempty O.Setup) (l : CostFloor q A) (h : CostFloor r A)
    (x : 0 < A) (v : A ≤ B) (u : B < 2*A) :
    ∃ S : Finset ℝ, covers q r B S := by
  obtain ⟨c,Y,b,t⟩ := CompactSpectrum.choose p x v u
  refine ⟨CompactSpectrum.spectrum q (radius c Y) c.n B ∪
    CompactSpectrum.spectrum r (radius c Y) c.n B,fun E => ?_⟩
  rw [mem_union,CompactSpectrum.catalogue t l b.le,CompactSpectrum.catalogue t h b.le]
  exact and_or_left.symm

theorem sums (t : Tight c A Y) (l : CostFloor q A)
    (p : tile m q.val = q.val) (b : B ≤ Y)
    (v : ∀ E ∈ S, E ≤ B) (g : ∀ E ≤ B, occurs q E → E ∈ S) (β : ℝ) :
    PatternTally.series q (radius c Y) c.n B β = summed S (density q m) β := by
  rw [LevelMultiplicity.sum t l b v g,summed]
  exact sum_congr rfl fun E i => by
    rw [PeriodAgreement.independent t l ((v E i).trans b) (c.period _ q.property) p]

theorem both (t : Tight c A Y) (l : CostFloor q A) (h : CostFloor r A)
    (p : tile m q.val = q.val) (w : tile n r.val = r.val) (b : B ≤ Y)
    (s : covers q r B S) :
    PatternTally.series q (radius c Y) c.n B - PatternTally.series r (radius c Y) c.n B =
      summed S (contrast q r m n) := by
  have e : ∀ E ∈ S, E ≤ B := fun E i => ((s E).mp i).1
  funext β
  rw [Pi.sub_apply,sums t l p b e (fun E i j => (s E).mpr ⟨i,Or.inl j⟩),
    sums t h w b e (fun E i j => (s E).mpr ⟨i,Or.inr j⟩)]
  simp only [summed,contrast,sub_mul,sum_sub_distrib]

/-- Below twice the minimum, the value and first derivative are obtained
from the same finite sum over actual flip sets. Each reference may use
any of its periods. The cutoff may itself be an energy. -/
theorem expansion (k : TwoOrbits.Curve O a b J f) (p : Nonempty O.Setup)
    (i : O.kind q = false) (j : O.kind r = true)
    (l : CostFloor q A) (h : CostFloor r A)
    (s₀ : tile m q.val = q.val) (s₁ : tile n r.val = r.val)
    (x : 0 < A) (v : A ≤ B) (u : B < 2*A) (s : covers q r B S) :
    Close (wave B (z O J)) (wave B (summed S (contrast q r m n))) ∧
    Close (wave B (deriv (z O J))) (wave B (deriv (summed S (contrast q r m n)))) := by
  obtain ⟨c,Y,d,t⟩ := CompactSpectrum.choose p x v u
  obtain ⟨Z₀,g₀,_,r₀⟩ := CompactSpectrum.gap t l d
  obtain ⟨Z₁,g₁,_,r₁⟩ := CompactSpectrum.gap t h d
  have a₀ := PatternCounts.data t l d.le (Z := min Z₀ Z₁)
    (fun D y z e o => (min_le_left ..).trans (r₀ D y z e o))
  have a₁ := PatternCounts.data t h d.le (Z := min Z₀ Z₁)
    (fun D y z e o => (min_le_right ..).trans (r₁ D y z e o))
  have y := both t l h s₀ s₁ d.le s
  rw [← y]
  have z' := tuned k c
  have g : ∀ᶠ β in atTop, DifferentiableAt ℝ (z O J) β :=
    (eventually_gt_atTop b).mono (fun _ e => (OrbitExpansion.derivative k e).differentiableAt)
  obtain ⟨_,θ,o,e,w,m⟩ := t
  have z₀ := d.trans m
  exact ⟨ExpClose.normalize
    (EnergyList.displacement z' i j a₀ a₁ v (lt_min g₀ g₁) w o e
      (by linarith only [z₀,mul_nonneg o x.le])),
    TangentTransfer.derivative z' i j a₀ a₁ x v (lt_min g₀ g₁) w o e z₀ g
      (Eventually.of_forall (PatternTally.smooth _ _ _ _))
      (Eventually.of_forall (PatternTally.smooth _ _ _ _))⟩

end Dipolar.OrbitCatalogue
