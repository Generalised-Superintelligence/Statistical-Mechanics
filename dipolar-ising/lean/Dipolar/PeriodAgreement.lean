module

public import Dipolar.LevelMultiplicity

/-!
# Independence of the period cell in a finite-change density
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinWindow
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.CellLabels Dipolar.ThermalInput
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open Dipolar.BoundaryBudget (mass)
open Thermal Dipolar.SpinCutoff
open scoped Classical
open Dipolar.CargoRealization
open Dipolar.CargoRadius (radius)
open Dipolar.FinitePattern
open Dipolar.BlockDefect (pad ext_pad)
open Dipolar.TiledSquare (wrap tile)
open Dipolar.CompactSpectrum (patterns mem_patterns cost Gap)
open Dipolar.TiledSquare (area area_pos)
open Dipolar.LevelMultiplicity
open Dipolar.PatternTally (costAt)
namespace Dipolar.PeriodAgreement

variable {O : OrbitPair} {c : O.Setup} {q : O.Label} {D Q : Finset Site}
  {A Y θ : ℝ} {x : Config}
variable {B β Z : ℝ} {a : Site} {F : Finset Site} {m n : ℕ}

theorem common (v : Site → ℝ) (s : ∀ i, v (wrap m i) = v i) (t : ∀ i, v (wrap n i) = v i) :
    PeriodicTally.average m v = PeriodicTally.average n v := by
  have h (j : Site) :
      ∑ i ∈ SpectralLaw.box m, v (j+i) = ∑ i ∈ SpectralLaw.box m, v i := by
    simpa only [s] using TiledSquare.reindex m j v
  have k (i : Site) :
      ∑ j ∈ SpectralLaw.box n, v (j+i) = ∑ j ∈ SpectralLaw.box n, v j := by
    simpa only [t,add_comm i] using TiledSquare.reindex n i v
  have l := sum_comm (s := SpectralLaw.box n) (t := SpectralLaw.box m) (f := fun j i => v (j+i))
  simp only [h,k,sum_const,nsmul_eq_mul] at l
  rw [PeriodicTally.average,PeriodicTally.average,div_eq_div_iff (area_pos m).ne' (area_pos n).ne']
  exact (mul_comm ..).trans (l.trans (mul_comm ..))

def countAt (q : O.Label) (m : ℕ) (E : ℝ) (a : Site) :=
  ∑ F ∈ patterns m, if cost q a F = E then (1:ℝ) else 0

theorem periodic {E : ℝ} (p : tile n q.val = q.val) (m : ℕ) (i : Site) :
    countAt q m E (wrap n i) = countAt q m E i := by
  have h : cost q (wrap n i) = cost q i := funext (FinitePattern.periodic O.R O.J p i)
  rw [countAt,countAt,h]

theorem formula {E : ℝ} (r : Tight c A Y) (u : CostFloor q A) (e : E ≤ Y) (n : ℕ) :
    density q n E = PeriodicTally.average n (countAt q (radius c Y) E) := by
  let L := SpectralLaw.box n ×ˢ patterns (radius c Y)
  have k := LevelMultiplicity.finite r u e n
  have h : k.toFinset = L.filter (fun p => costAt q p = E) := by
    ext p
    rw [Set.Finite.mem_toFinset,mem_filter,show L = SpectralLaw.box n ×ˢ patterns (radius c Y) from rfl,mem_product,mem_patterns]
    exact ⟨fun ⟨h,l,t⟩ => ⟨⟨h,CompactSpectrum.bounded r u l (a := p.1) (t.le.trans e),l⟩,t⟩,
      fun ⟨⟨h,_,l⟩,t⟩ => ⟨h,l,t⟩⟩
  rw [LevelMultiplicity.density,Set.ncard_eq_toFinset_card _ k,h,PeriodicTally.average,
    ← mul_one (((L.filter (fun p => costAt q p = E)).card):ℝ),← nsmul_eq_mul,
    ← sum_const,sum_filter,show L = SpectralLaw.box n ×ˢ patterns (radius c Y) from rfl,
    sum_product]
  rfl

theorem independent {E : ℝ} (r : Tight c A Y) (u : CostFloor q A) (e : E ≤ Y)
    (p : tile m q.val = q.val) (v : tile n q.val = q.val) : density q m E = density q n E := by
  rw [formula r u e m,formula r u e n]
  exact common _ (periodic p _) (periodic v _)

end Dipolar.PeriodAgreement
