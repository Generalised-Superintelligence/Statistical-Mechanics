module

public import Dipolar.CargoRealization

/-!
# Diameter and support size of a bounded-energy contour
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
namespace Dipolar.CargoRadius

variable {O : OrbitPair} {c : O.Setup} {q : O.Label} {D Q : Finset Site}
  {A Y θ : ℝ} {x : Config}

variable {i j : Site} {S : Finset Site} {m : ℕ}

theorem project (f : Site → ℤ) (h : ∀ x y, GridPotential.close x y → f y - f x ≤ 1)
    (s : GridPath.path S i j) : f j - f i ≤ S.card := by
  have v : Ico (f i) (f j) ⊆ S.image f := by
    intro t u
    obtain ⟨a,b⟩ := mem_Ico.mp u
    obtain ⟨x,y,c,_,p,q,d,_⟩ := s.cross (Q := fun z => f z ≤ t) a (not_le.mpr b)
    have e := h x y d
    exact mem_image.mpr ⟨x,c,by omega⟩
  have r := (card_le_card v).trans card_image_le
  rw [Int.card_Ico] at r
  omega

theorem diameter (v : GridPath.connected S) (w : S.card ≤ m)
    (a : i ∈ GridOutside.fill S) (b : j ∈ GridOutside.fill S) :
    j-i ∈ square m := by
  obtain ⟨a₀,a₁⟩ := mem_product.mp (mem_filter.mp a).1
  obtain ⟨b₀,b₁⟩ := mem_product.mp (mem_filter.mp b).1
  obtain ⟨x,r,e⟩ := mem_image.mp a₀
  obtain ⟨y,s,f⟩ := mem_image.mp a₁
  obtain ⟨z,t,g⟩ := mem_image.mp b₀
  obtain ⟨u,l,k⟩ := mem_image.mp b₁
  have p (x y : Site) (h : GridPotential.close x y) : y.1 - x.1 ≤ 1 :=
    ((GridPotential.coord _ _).mp h).1.2
  have m₀ (x y : Site) (h : GridPotential.close x y) : y.2 - x.2 ≤ 1 :=
    ((GridPotential.coord _ _).mp h).2.2
  have p₀ := project Prod.fst p (v x r z t)
  have p₁ := project Prod.fst p (v z t x r)
  have q₀ := project Prod.snd m₀ (v y s u l)
  have q₁ := project Prod.snd m₀ (v u l y s)
  rw [SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
  omega

def radius (c : O.Setup) (Y : ℝ) := ⌈Y / c.κ⌉₊ * (square c.d).card

theorem size (g : Cargo (cells c) q D) (v : energy c g ≤ Y) : g.S.card ≤ radius c Y := by
  let y := view g.x
  have e : lift c.d y = g.x := recover g.valid.1
  have p : CellLabels.base (cells c) (lift c.d y) q (box g) := by
    rw [e]
    exact g.valid.2.1
  have t : CellLabels.support (cells c) (lift c.d y) (bad g) := by rw [e]; exact mark g
  have h := c.defect q.val q.property (box g) y (ground g)
  rw [← WindowCost.exact_core c.data.closed c.large p c.le,Set.ncard_coe_finset] at h
  have j : (WindowCost.core O.family c.k y (box g)).card ≤ ⌈Y / c.κ⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact le_trans ((le_div_iff₀' c.cost).mpr (h.trans v)) (Nat.le_ceil _)
  exact (card_le_card (GridParts.component.mp (shell g)).2.2.1).trans
    ((WindowCost.size c.data.closed c.small c.large p t c.le).trans
      (Nat.mul_le_mul_right _ j))

theorem localized (g : Cargo (cells c) q D) (v : energy c g ≤ Y)
    (a : view g.x i ≠ q.val i) (b : view g.x j ≠ q.val j) :
    j-i ∈ square (radius c Y) :=
  diameter (joins g) (size g v)
    (Classical.byContradiction (fun h => a (ground g i h)))
    (Classical.byContradiction (fun h => b (ground g j h)))

end Dipolar.CargoRadius
