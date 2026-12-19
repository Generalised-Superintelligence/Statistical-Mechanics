module

public import Dipolar.PatternTally

/-!
# Matching finite changes and decorated contours up to a boundary strip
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
namespace Dipolar.PatternCounts

variable {O : OrbitPair} {c : O.Setup} {q : O.Label} {D Q : Finset Site}
  {A Y θ : ℝ} {x : Config}
variable {B β Z : ℝ} {a : Site} {F : Finset Site} {m n : ℕ}

def listed (c : O.Setup) (q : O.Label) (B : ℝ) (D : Finset Site) :=
  univ.filter (fun g : Cargo (cells c) q D => energy c g ≤ B)

def tally (c : O.Setup) (q : O.Label) (B β : ℝ) (D : Finset Site) :=
  ∑ g ∈ listed c q B D, exp (-(β*energy c g))

theorem identifies {p : Pattern} {g : Cargo (cells c) q D} (e : view g.x = flipAt q p) :
    energy c g = costAt q p := balance _ _ (ground g) e

theorem upper (r : Tight c A Y) (u : CostFloor q A) (b : B ≤ Y)
    (D : Finset Site) (β : ℝ) :
    tally c q B β D ≤ ∑ i ∈ D, localSum q (radius c Y) B β i := by
  rw [← local_eq]
  refine PeriodicTally.transfer (listed c q B D) _
    (fun g => exp (-(β*energy c g))) (PatternTally.term q β)
    (fun g p => view g.x = flipAt q p) ?_ ?_ ?_ (fun _ _ => (exp_pos _).le)
  · intro g h
    have e := (mem_filter.mp h).2
    obtain ⟨a,F,n,k⟩ := represent (ground g) (CargoRealization.nonempty g)
    have v : cost q a F ≤ B := (balance O.R O.J (ground g) k).ge.trans e
    have p : a ∈ box g := Classical.byContradiction fun t =>
      FinitePattern.first n q.val a ((congrFun k.symm a).trans (ground g a t))
    exact ⟨(a,F),PatternTally.mem.mpr ⟨g.domain p,
      CompactSpectrum.bounded r u n (v.trans b),n,v⟩,k⟩
  · intro g _ p _ i
    rw [identifies (p := p) i]
    rfl
  exact fun g _ h _ _ _ v w => CargoRealization.inj g h (v.trans w.symm)

theorem lower (r : Tight c A Y) (u : CostFloor q A) (b : B ≤ Y)
    (D : Finset Site) (β : ℝ) :
    ∑ i ∈ D \ rim D (c.d+radius c Y), localSum q (radius c Y) B β i ≤
      tally c q B β D := by
  rw [← local_eq]
  refine PeriodicTally.transfer _ (listed c q B D) (PatternTally.term q β)
    (fun g => exp (-(β*energy c g))) (fun p g => view g.x = flipAt q p)
    ?_ ?_ ?_ (fun _ _ => (exp_pos _).le)
  · intro p h
    obtain ⟨e,f,n,k⟩ := PatternTally.mem.mp h
    obtain ⟨l,s⟩ := mem_sdiff.mp e
    obtain ⟨g,i⟩ := CompactSpectrum.exists_tile r u n f (a := p.1) (k.trans b)
      (BlockCount.fits l s)
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,(identifies (p := p) i).le.trans k⟩,i⟩
  · intro p _ g _ i
    rw [identifies (p := p) i]
    rfl
  intro i h j k g _ s t
  have e := FinitePattern.injective (PatternTally.mem.mp h).2.2.1
    (PatternTally.mem.mp k).2.2.1 (x := q.val) (a := i.1) (b := j.1) (s.symm.trans t)
  exact Prod.ext e.1 e.2

theorem data (r : Tight c A Y) (u : CostFloor q A) (b : B ≤ Y) (z : Gap q B Z) :
    EnergyList.Data c q A Z (series q (radius c Y) c.n B) := by
  let m := radius c Y
  let C : ℝ := (patterns m).card
  let d := c.d+m
  have n : 0 ≤ C := Nat.cast_nonneg _
  refine ⟨CargoRealization.floor u c,growth u _ _ _,m,
    PeriodicTally.factor c.n*C+BlockCount.cost d*C,fun D =>
      ⟨listed c q B D,?_,?_,?_⟩⟩
  · exact fun g h => CargoRadius.size g (((mem_filter.mp h).2).trans b)
  · intro g h
    exact z _ _ (ground g) (CargoRealization.nonempty g)
      (lt_of_not_ge (fun t => h (mem_filter.mpr ⟨mem_univ _,t⟩)))
  intro β k
  let v := localSum q m B β
  have l : ∀ a, 0 ≤ v a ∧ v a ≤ C := PatternTally.bounded u r.1.le k
  have j := PeriodicTally.bound n l (PatternTally.periodic (c.period _ q.property) m B β) D
  have p : (rim D d).card*C ≤ (BlockCount.cost d:ℝ)*perimeter D*C :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast BlockCount.price D d) n
  have i := (PeriodicTally.restrict v D (rim D d) n l).trans
    (add_le_add (lower r u b D β) p)
  have t := upper r u b D β
  change |tally c q B β D - _| ≤ _
  rw [average, abs_le]
  have w : 0 ≤ (BlockCount.cost d:ℝ)*C*perimeter D := by positivity
  constructor <;> linarith only [i,t,(abs_le.mp j).1,(abs_le.mp j).2,w]

end Dipolar.PatternCounts
