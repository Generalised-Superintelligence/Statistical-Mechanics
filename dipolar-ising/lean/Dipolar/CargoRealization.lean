module

public import Dipolar.CargoBound

/-!
# A change below the two-object threshold has exactly one outer contour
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
namespace Dipolar.CargoRealization

variable {O : OrbitPair} {c : O.Setup} {q : O.Label} {D Q : Finset Site}
  {A Y θ : ℝ} {x : Config}

def Tight (c : O.Setup) (A Y : ℝ) :=
  0 < A ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ mass (slow c + fast c) ≤ θ*c.κ ∧ Y < 2*((1-θ)*A)

def CostFloor (q : O.Label) (A : ℝ) :=
  ∀ D x, Agrees D q.val x → x ≠ q.val → A ≤ O.R.difference O.J D q.val x

theorem ground (g : Cargo (cells c) q D) : Agrees (box g) q.val (view g.x) := by
  apply SpinTable.exterior (r := c.large)
  rw [recover g.valid.1]
  exact g.valid.2.1

theorem nonempty (g : Cargo (cells c) q D) : view g.x ≠ q.val := by
  intro k
  have v := recover g.valid.1
  rw [k] at v
  obtain ⟨i,s⟩ := live g
  have b := (GridParts.component.mp (shell g)).2.2.1 s
  exact (mark g i).mp b ⟨q,congrFun v.symm i⟩

theorem inj (g j : Cargo (cells c) q D) (p : view g.x = view j.x) : g = j := by
  apply OuterTile.identify
  exact (recover g.valid.1).symm.trans ((congrArg (lift c.d) p).trans (recover j.valid.1))

theorem floor (a : CostFloor q A) (c : O.Setup) : FieldCharge.floor c q A :=
  fun _ g => a _ _ (ground g) (nonempty g)

theorem single {L : Finset (Cargo (cells c) q D)}
    (v : TileMap.fits L Q) (e : TileMap.join L = lift c.d x)
    (u : CellLabels.base (cells c) (lift c.d x) q Q)
    (r : Tight c A Y) (a : CostFloor q A) (i : O.R.difference O.J Q q.val x ≤ Y) :
    L.card ≤ 1 := by
  obtain ⟨p,θ,n,l,h,d⟩ := r
  have j := FieldCharge.protect zero_lt_one (floor a c) h n l
  have t := CargoBound.total j v
  rw [e] at t
  change CellScore.score (CellHamiltonian.weights c 1 0) q (lift c.d x) Q 0 ≤
    L.card * (-(1*((1-θ)*A))) at t
  rw [BinaryEnergy.at_tie c zero_lt_one _ _ _ u] at t
  by_contra! k
  have w : (2:ℝ) ≤ L.card := by exact_mod_cast (show 2 ≤ L.card by omega)
  linarith only [d,t,i,mul_le_mul_of_nonneg_right w (mul_nonneg (sub_nonneg.mpr l) p.le)]

theorem realize (r : Tight c A Y) (a : CostFloor q A)
    (l : FullCells.closed Q) (v : Q ⊆ D) (u : CellLabels.base (cells c) (lift c.d x) q Q)
    (i : O.R.difference O.J Q q.val x ≤ Y) (b : x ≠ q.val) :
    ∃ g : Cargo (cells c) q D, view g.x = x := by
  have t := FullCells.all l (legal_lift c.large x) u
  obtain ⟨L,e,f⟩ := TileMap.onto v (TileComparison.bigger t (Nat.succ_le_succ (card_le_card v)))
  have m := single e f u r a i
  have z (j : Site) (d : x j ≠ q.val j) : ∃ g ∈ L, j ∈ box g := by
    by_contra! h
    have k : TileMap.join L j = (cells c).pure q j := GridAssembly.empty h
    rw [f] at k
    exact d (by simpa only [SpinWindow.model,lift,zero_add] using congrFun k ⟨0,center _⟩)
  obtain ⟨w,s⟩ := Function.ne_iff.mp b
  obtain ⟨g,p,_⟩ := z w s
  refine ⟨g,funext fun j => ?_⟩
  by_cases d : j ∈ box g
  · have k : TileMap.join L j = g.x j := GridAssembly.agree e.2 p d
    rw [f] at k
    exact (congrArg atZero k.symm).trans (congrFun (read_lift c.d x) j)
  refine (ground g j d).trans (not_ne_iff.mp fun y => ?_).symm
  obtain ⟨h,t,b⟩ := z j y
  exact d ((Finset.card_le_one.mp m h t g p) ▸ b)

end Dipolar.CargoRealization
