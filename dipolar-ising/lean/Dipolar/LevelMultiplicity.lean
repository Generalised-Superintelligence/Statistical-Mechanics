module

public import Dipolar.PatternCounts

/-!
# Counting all finite changes of a given energy in one period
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
open Dipolar.PatternTally
open Dipolar.BlockCount (rim fits)
namespace Dipolar.LevelMultiplicity

variable {O : OrbitPair} {c : O.Setup} {q : O.Label} {D Q : Finset Site}
  {A Y θ : ℝ} {x : Config}
variable {B β Z : ℝ} {a : Site} {F : Finset Site} {m n : ℕ}

/-- Energies of nonempty changes, without restrictions on their location,
diameter or number of changed spins. -/
def occurs (q : O.Label) (E : ℝ) :=
  ∃ D x, Agrees D q.val x ∧ x ≠ q.val ∧ O.R.difference O.J D q.val x = E

def witnesses (q : O.Label) (n : ℕ) (E : ℝ) : Set Pattern :=
  {p | p.1 ∈ SpectralLaw.box n ∧ normalized p.2 ∧ costAt q p = E}

def density (q : O.Label) (n : ℕ) (E : ℝ) := (witnesses q n E).ncard / area n

def mode (E β : ℝ) := exp (-(β*E))

variable {E : ℝ} {s : Finset ℝ}

theorem finite (r : Tight c A Y) (u : CostFloor q A) (e : E ≤ Y) (n : ℕ) :
    (witnesses q n E).Finite := by
  apply (finite_toSet (entries q (radius c Y) Y (SpectralLaw.box n))).subset
  rintro p ⟨h,l,k⟩
  exact PatternTally.mem.mpr ⟨h,CompactSpectrum.bounded r u l (a := p.1) (k.le.trans e),l,
    k.le.trans e⟩

theorem zero (q : O.Label) (n : ℕ) (h : ¬occurs q E) : density q n E = 0 := by
  have w : witnesses q n E = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    rintro p ⟨_,l,k⟩
    exact h ⟨_,_,exterior q.val p.1 p.2,FinitePattern.live l _ _,k⟩)
  simp [density,w]

theorem nonzero (r : Tight c A Y) (u : CostFloor q A) (p : tile n q.val = q.val) (e : E ≤ Y) :
    0 < density q n E ↔ occurs q E := by
  refine ⟨fun x => Classical.byContradiction fun h => x.ne' (zero q n h),?_⟩
  rintro ⟨D,x,k,h,t⟩
  obtain ⟨i,F,l,y⟩ := represent k h
  have s : costAt q (wrap n i,F) = E :=
    (FinitePattern.periodic O.R O.J p i F).trans ((balance O.R O.J k y).symm.trans t)
  have j : (witnesses q n E).Nonempty := ⟨(wrap n i,F),TiledSquare.mem n i,l,s⟩
  rw [density]
  exact div_pos (Nat.cast_pos.mpr ((Set.ncard_pos (finite r u e n)).mpr j)) (area_pos n)

theorem fibre (r : Tight c A Y) (u : CostFloor q A) (e : E ≤ B) (b : B ≤ Y) (n : ℕ) :
    (entries q (radius c Y) B (SpectralLaw.box n)).filter (fun p => costAt q p = E) =
      (finite r u (e.trans b) n).toFinset := by
  ext p
  rw [mem_filter,PatternTally.mem,Set.Finite.mem_toFinset]
  exact ⟨fun ⟨⟨h,_,l,_⟩,k⟩ => ⟨h,l,k⟩,fun ⟨h,l,k⟩ =>
    ⟨⟨h,CompactSpectrum.bounded r u l (a := p.1) (k.le.trans (e.trans b)),l,k.le.trans e⟩,k⟩⟩

theorem sum (r : Tight c A Y) (u : CostFloor q A) (b : B ≤ Y)
    (h : ∀ E ∈ s, E ≤ B) (l : ∀ E ≤ B, occurs q E → E ∈ s) (n : ℕ) (β : ℝ) :
    series q (radius c Y) n B β = ∑ E ∈ s, density q n E * mode E β := by
  let L := entries q (radius c Y) B (SpectralLaw.box n)
  have t (i : Pattern) (v : i ∈ L) : costAt q i ∈ s := by
    obtain ⟨_,_,a,j⟩ := PatternTally.mem.mp v
    exact l _ j ⟨_,_,exterior q.val i.1 i.2,FinitePattern.live a _ _,rfl⟩
  change (∑ p ∈ L, mode (costAt q p) β) / area n = _
  rw [← sum_fiberwise_of_maps_to' t (fun E => mode E β),sum_div]
  refine sum_congr rfl fun E i => ?_
  rw [show L = entries q (radius c Y) B (SpectralLaw.box n) from rfl,
    fibre r u (h E i) b,sum_const,nsmul_eq_mul,density,
    Set.ncard_eq_toFinset_card _ (finite r u ((h E i).trans b) n),div_mul_eq_mul_div]

end Dipolar.LevelMultiplicity
