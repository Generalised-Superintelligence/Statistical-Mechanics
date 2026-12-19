module

public import Lattice.FlowSpatial

/-!
# A separating sign on lattice sites
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder MatrixOrder Classical lp InnerProductSpace ComplexConjugate
open Continuum.LogResolvent (ell)
open Continuum.CutTrace (Represents)
open Continuum.PencilBound (Effect)
open Continuum.LogPotential (potential)
open Continuum.SquareFTC (unit)
open Lattice.Symbol
open Lattice.SiteMask (mask Space mask_apply norm_mask_le mask_compl)
open Lattice.WarmCut
open Lattice.SitePower (FiniteSpace lift lower)
open Continuum.PhaseSwitch (Marker)
open Continuum.PhaseDefect (comm)
open Continuum.RankBound (Cost)
open Lattice.FlowSpatial (cut)
namespace Lattice.FlowMarker

variable {G : Type*} {X Y S : Finset G}

def sign (S : Finset G) : Operator G := mask (S : Set G)-mask (S : Set G)ᶜ

theorem self (S : Finset G) : adjoint (sign S) = sign S := by
  rw [sign,map_sub,mask_adjoint,mask_adjoint]

theorem apply_sign (S : Finset G) (v : Space G) (i : G) :
    sign S v i = if i ∈ S then v i else -v i := by
  by_cases h : i ∈ S <;> simp [sign,mask_apply,h]

theorem twice (S : Finset G) (v : Space G) : sign S (sign S v) = v := by
  ext i
  by_cases h : i ∈ S <;> simp [apply_sign,h]

theorem commute (S X : Finset G) (v : Space G) :
    sign S (cut X v) = cut X (sign S v) := by
  ext i
  by_cases h : i ∈ S <;> by_cases j : i ∈ X <;> simp [apply_sign,cut,h,j]

theorem plus (h : X ⊆ S) (v : Space G) : sign S (cut X v) = cut X v := by
  ext i
  by_cases hi : i ∈ X
  · simp [apply_sign,h hi]
  · simp [apply_sign,cut,hi]

theorem minus (h : Disjoint Y S) (v : Space G) : sign S (cut Y v) = -cut Y v := by
  ext i
  by_cases hi : i ∈ Y
  · simp [apply_sign,Finset.disjoint_left.mp h hi]
  · simp [apply_sign,cut,hi]

theorem separates (h : X ⊆ S) (g : Disjoint Y S) (Z : Finset G) :
    Marker (sign S) (cut X) (cut Y) (cut Z) := by
  refine ⟨?_,plus h,minus g,fun v => (commute S X v).symm.trans (plus h v),
    fun v => (commute S Y v).symm.trans (minus g v),commute _ _⟩
  rw [Continuum.Mixer.UnitaryMap,self]
  exact ⟨twice S,twice S⟩

theorem union [DecidableEq G] (h : Disjoint X Y) : cut (X ∪ Y) = cut X+cut Y := by
  ext v i
  by_cases hx : i ∈ X
  · simp [cut,hx,Finset.disjoint_left.mp h hx]
  · simp [cut,hx]

theorem norm_add (h : Disjoint X Y) : ‖cut X+cut Y‖ ≤ 1 := by
  rw [← union h]
  exact norm_mask_le _

theorem sign_difference (S : Finset G) (P : Operator G) :
    comm (sign S) P = (2:ℂ) • comm (cut S) P := by
  rw [Continuum.PhaseDefect.comm,Continuum.PhaseDefect.comm,sign,cut,mask_compl]
  have a : (1 : Operator G) ∘L P = P := rfl
  have b : P ∘L (1 : Operator G) = P := rfl
  simp only [sub_comp,comp_sub,a,b,two_smul]
  abel

#print axioms separates

end Lattice.FlowMarker
