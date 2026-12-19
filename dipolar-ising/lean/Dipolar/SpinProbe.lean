module

public import Dipolar.CellMixing
public import Dipolar.CellExpectation
public import Dipolar.SpinMotion

/-!
# Local spin tests as functions of a set of tiles

Take the union of the disagreements with the reference. This
defines a spin even for overlapping tiles. On every admissible
assembly the result agrees with the physical spin, and inserting a
tile cannot affect any spin outside its own body.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsEnergy
open Dipolar.SpinWindow Dipolar.SpinTable Dipolar.OuterTile
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.HullGas
open scoped Classical
namespace Dipolar.SpinProbe

variable {n k : ℕ} {B : Config → Prop} {r : reads B n}
variable {q : {x // B x}} {Q D : Finset Site} {W : Type} [Zero W]
variable {P : CellScore.Weights (model r) W} {S : Finset Plane} {f : Test Plane}

abbrev Object (r : reads B n) (q : {x // B x}) (Q : Finset Site) (k : ℕ) :=
  Tile (model r) q Q k

def union (L : Finset (Object r q Q k)) (i : Plane) :=
  if ∃ g ∈ L, point i ∈ box g ∧ state (view g.x) i ≠ state q.val i then
    !(state q.val i) else state q.val i

def probe (r : reads B n) (q : {x // B x}) (Q : Finset Site) (k : ℕ) (f : Test Plane)
    (L : Finset (Object r q Q k)) := f (union L)

theorem unchanged {g : Object r q Q k} (L : Finset (Object r q Q k)) {i : Plane}
    (a : point i ∉ box g) : union (insert g L) i = union L i := by
  simp [union,a]

theorem exact_spin (L : Finset (Object r q Q k)) (u : TileMap.fits L D) :
    union L = CellTable.state (code r) L := by
  funext i
  let x := state (view (TileMap.join L)) i
  have eq (g) (h : g ∈ L) (b : point i ∈ box g) : x = state (view g.x) i := by
    have a : TileMap.join L (point i) = g.x (point i) := GridAssembly.agree u.2 h b
    simp only [x,state,view,a]
  have iff : (∃ g ∈ L, point i ∈ box g ∧ state (view g.x) i ≠ state q.val i) ↔
      x ≠ state q.val i := by
    constructor
    · rintro ⟨g,h,b,c⟩
      rwa [eq g h b]
    intro z
    by_cases t : ∃ g ∈ L, point i ∈ box g
    · obtain ⟨g,h,b⟩ := t
      exact ⟨g,h,b,by rwa [← eq g h b]⟩
    push Not at t
    have e : TileMap.join L (point i) = lift n q.val (point i) := GridAssembly.empty t
    exact (z (by simp only [x,state,view,e,atZero,lift,zero_add])).elim
  change union L i = x
  simp only [union,iff]
  cases x <;> cases state q.val i <;> decide

theorem bounded (f : Test Plane) (L : Finset (Object r q Q k)) :
    |probe r q Q k f L| ≤ ‖f‖ := by
  simpa only [probe,Real.norm_eq_abs] using f.norm_coe_le_norm (union L)

theorem localize (a : Mixing.LocalOn S f) (P : CellScore.Weights (model r) W) :
    Reveal.Reads (CellGas.model P q Q k) D (sites S) (probe r q Q k f) := by
  intro g _ d L
  exact a _ _ fun i u => unchanged L (fun v =>
    disjoint_left.mp d v (mem_map_of_mem _ u))

theorem oscillation (a : Mixing.LocalOn S f) (P : CellScore.Weights (model r) W) :
    SpatialDeletion.Osc (CellGas.model P q Q k) (probe r q Q k f)
      (SpatialCharge.localCost (sites S) (2*‖f‖)) := by
  intro g L
  let G := CellGas.model P q Q k
  have y (i) : 0 ≤ SpatialCharge.localCost (sites S) (2*‖f‖) i := by
    unfold SpatialCharge.localCost
    split <;> positivity
  by_cases e : Disjoint (G.body g) (sites S)
  · rw [localize (D := G.body g) a P g (Subset.refl _) e L,sub_self,abs_zero]
    exact sum_nonneg fun i _ => y i
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp e
  refine (abs_sub ..).trans ((add_le_add (bounded ..) (bounded ..)).trans ?_)
  rw [← two_mul]
  have t := single_le_sum (f := SpatialCharge.localCost (sites S) (2*‖f‖))
    (fun j _ => y j) (G.inside g v)
  simpa only [SpatialCharge.localCost,w,↓reduceIte] using t

def law (P : CellScore.Weights (model r) W) (q : {x // B x}) (k : ℕ) (D : Finset Site) :=
  TableLaw.law (SpinMotion.table P k q D) (CellTable.live (code r) P k q D 0)

theorem mean (a : D ⊆ Q) (P : CellScore.Weights (model r) W) (q : {x // B x})
    (k : ℕ) (f : Test Plane) :
    means (law P q k D) f = HullGas.expect (CellGas.model P q Q k) D 0 (probe r q Q k f) := by
  have v := CellTable.live (code r) P k q D 0
  rw [means,law,TableLaw.mean (SpinMotion.table P k q D) v (fun x => f x)]
  simp only [TableLaw.prob,SpinMotion.table,Cavity.recover v,div_mul_eq_mul_div,← sum_div]
  rw [CellExpectation.transport (code r) P a,CellExpectation.norm (code r) P a,
    HullGas.expect,sum_div]
  refine sum_congr rfl fun L b => ?_
  have t := (CellGas.legal P L).mp ((HullGas.mem _).mp b)
  rw [probe,exact_spin L t,HullGas.prob,div_mul_eq_mul_div]

theorem covariance (a : D ⊆ Q) (P : CellScore.Weights (model r) W) (q : {x // B x})
    (k : ℕ) (f g : Test Plane) :
    Mixing.cov (law P q k D) f g = Reveal.cov (CellGas.model P q Q k) D 0
      (probe r q Q k f) (probe r q Q k g) := by
  rw [Mixing.cov,mean a,mean a,mean a]
  rfl

end Dipolar.SpinProbe
