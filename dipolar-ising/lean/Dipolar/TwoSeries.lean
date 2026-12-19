module

public import Dipolar.DensityRecovery

/-!
# Low-temperature expansion and latent heat from finite spin changes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open Dipolar.CargoRealization Dipolar.LevelMultiplicity Dipolar.OrbitUniqueness
open Dipolar.CargoRadius (radius)
open Dipolar.TiledSquare (tile)
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open scoped Classical
open Dipolar.OrbitCatalogue Dipolar.OrbitEnergy
namespace Dipolar.TwoSeries

variable {O : OrbitPair} {q r : O.Label} {c : O.Setup} {a b A B Y E d : ℝ}
  {m n : ℕ} {J : ℝ → ℝ} {f : O.Label → Laws} {S : Finset ℝ}

def weighted (D : ℝ → ℝ) (E : ℝ) := -E * D E

theorem derivative (S : Finset ℝ) (D : ℝ → ℝ) :
    deriv (summed S D) = summed S (weighted D) := by
  funext β
  exact (HasDerivAt.fun_sum (u := S) (A := fun E => FirstContrast.term E (D E))
    (A' := fun E => FirstContrast.term E (-E*D E) β)
    (fun E _ => FirstContrast.derivative E (D E) β)).deriv

/-- The sum is indexed by the distinct energies of all nonempty finite
spin changes, with no contour data or multiplicity list supplied as input.
Both estimates hold on the same curve. -/
theorem expansion (k : TwoOrbits.Curve O a b J f) (v : O.Regular) (p : O.Peierls)
    (i : O.kind q = false) (j : O.kind r = true)
    (l : CostFloor q A) (h : CostFloor r A)
    (s : tile m q.val = q.val) (t : tile n r.val = r.val)
    (x : 0 < A) (z₀ : A ≤ B) (z₁ : B < 2*A) :
    ∃ S : Finset ℝ, covers q r B S ∧
      (∀ E ∈ S, (witnesses q m E).Finite ∧ (witnesses r n E).Finite) ∧
      Close (wave B (z O J)) (wave B (summed S (contrast q r m n))) ∧
      Close (wave B (deriv (z O J))) (wave B (summed S (weighted (contrast q r m n)))) := by
  have u := OrbitPair.setup v p
  obtain ⟨S,y⟩ := catalogue u l h x z₀ z₁
  obtain ⟨c,Y,b,r₀⟩ := CompactSpectrum.choose u x z₀ z₁
  obtain ⟨e,g⟩ := OrbitCatalogue.expansion k u i j l h s t x z₀ z₁ y
  rw [derivative] at g
  refine ⟨S,y,fun E w => ?_,e,g⟩
  have a := (((y E).mp w).1).trans b.le
  exact ⟨LevelMultiplicity.finite r₀ l a m, LevelMultiplicity.finite r₀ h a n⟩

/-- The transition exists, and at the first unequal level the two
coexisting phases have an exponentially small nonzero energy gap.
The derivative jump on heating is bounded below by its magnitude. -/
theorem corollary (v : O.Regular) (p : O.Peierls)
    (i : O.kind q = false) (j : O.kind r = true)
    (l : CostFloor q A) (h : CostFloor r A)
    (s : tile m q.val = q.val) (t : tile n r.val = r.val)
    (x : 0 < A) (u : B < 2*A)
    (prior : ∀ E < B, contrast q r m n E = 0) (e : contrast q r m n B ≠ 0) :
    ∃ a b J f, TwoOrbits.Curve O a b J f ∧ ∀ c : O.Setup,
      FirstContrast.Law c J f B (contrast q r m n B) ∧
      ∀ β > b, heat c J f β = -β⁻¹ * deriv J β⁻¹ * OrbitReadings.difference c f β ∧
      0 < OrbitReadings.difference c f β ∧
      |heat c J f β| ≤ PowerJump.jump O.R.s (J β⁻¹) β := by
  obtain ⟨a,b,J,f,k⟩ := TwoOrbits.theorem_one v p
  exact ⟨a,b,J,f,k,fun c => ⟨FirstContrast.leading k c i j l h s t x u prior e,
    fun _ b => (OrbitEnergy.identity k c b).2⟩⟩

end Dipolar.TwoSeries
