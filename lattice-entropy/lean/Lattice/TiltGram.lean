module

public import Lattice.TiltResolve
public import Lattice.FlowMixed
public import Lattice.TiltCorners
public import Lattice.LayerFactor

/-!
# The Gram vectors and the weighted spatial correlation
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator cutPoint cutPoint_inner cutPoint_norm mask_rank_sum mask_adjoint)
open Lattice.SiteMask (Space mask mask_apply)
open Lattice.FlowSpatial (cut)
open Lattice.FlowHessian (frame current dressed)
open Lattice.LatticeFourier (Torus op toTorus)
open Continuum.CompressionPair (push pull)
open Lattice.TiltFrame (Data shift root image)
open Continuum.PencilBound (Effect)
open Continuum.ResolventPath (res)
open Continuum.RealResolvent (price)
open Continuum.WavePrice (logWeight)
open Continuum.SquareFTC (unit)
open NormedSpace (exp)
namespace Lattice.TiltGram

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

omit [Fintype d] in
theorem half (ha : Occupation a) : Occupation (fun t => Real.sqrt (a t)) :=
  ⟨ha.meas.sqrt,fun t => ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (ha.bounds t).2⟩⟩

def map (ha : Occupation a) : Torus d →L[ℂ] Space (Grid d) :=
  adjoint (LatticeFourier.multiplier (half ha) ∘L
    (toTorus d).toContinuousLinearEquiv.toContinuousLinearMap)

theorem column (ha : Occupation a) (i : Grid d) :
    adjoint (map ha) (cutPoint i) = Gram.vector ha i := by
  rw [map,adjoint_adjoint]
  change LatticeFourier.multiplier (half ha) (toTorus d (LatticeFourier.point i)) = _
  rw [LatticeFourier.point_transform]
  apply Lp.ext
  filter_upwards [LatticeFourier.multiplier_acts (half ha) (mFourierLp 2 (-i)),
    coeFn_mFourierLp 2 (-i),(Gram.square_integrable ha i).coeFn_toLp] with t u v w
  rw [u,v,Gram.vector,w]
  rfl

theorem bounded (ha : Occupation a) : ‖map ha‖ ≤ 1 := by
  rw [map,adjoint.norm_map]
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have g := (LatticeFourier.multiplier (half ha)).le_of_opNorm_le
    (LatticeFourier.multiplier_norm (half ha)) (toTorus d x)
  rw [one_mul,(toTorus d).norm_map] at g
  exact g

theorem base (ha : Occupation a) : push (map ha) 1 = op ha := by
  apply LayerFactor.ext_entries
  intro i j
  change ⟪cutPoint i,map ha (adjoint (map ha) (cutPoint j))⟫_ℂ =
    ⟪LatticeFourier.point i,op ha (LatticeFourier.point j)⟫_ℂ
  rw [← adjoint_inner_left,column,column,Gram.inner_eq,LatticeFourier.entry]

theorem cut_frame (ha : Occupation a) (S : Finset (Grid d)) :
    pull (map ha) (cut S) = frame (Gram.vector ha) S := by
  ext x : 1
  simp only [pull,cut,mask_rank_sum,comp_apply,sum_apply,map_sum,rankOne_apply,
    ← adjoint_inner_left,column,map_smul,FlowHessian.frame]
  rw [← Finset.sum_coe_sort (s:=S)]

def weights (X Y Z : Finset (Grid d)) (u t : ℝ) :=
  u • cut X+(t • cut Y+cut Z)

theorem pencil (ha : Occupation a) (X Y Z : Finset (Grid d)) (u t z : ℝ) :
    pull (map ha) (z • weights X Y Z u t) =
      z • (u • frame (Gram.vector ha) X+(t • frame (Gram.vector ha) Y+frame (Gram.vector ha) Z)) := by
  have g (A B : Operator (Grid d)) : pull (map ha) (A+B) = pull (map ha) A+pull (map ha) B :=
    by rw [pull,pull,pull,add_comp,comp_add]
  have k (s : ℝ) (A : Operator (Grid d)) : pull (map ha) (s • A) = s • pull (map ha) A := by
    ext x : 1
    simp only [pull,comp_apply,smul_apply]
    exact ((adjoint (map ha)).restrictScalars ℝ).map_smul s _
  rw [k,weights,g,g,k,k,cut_frame,cut_frame,cut_frame]

theorem entry (ha : Occupation a) (X Y Z : Finset (Grid d)) (u t z : ℝ) (i j : Grid d) :
    ⟪cutPoint i,TiltResolve.solve (map ha) (z • weights X Y Z u t) (cutPoint j)⟫_ℂ =
      ⟪Gram.vector ha i,dressed (Gram.vector ha) X Y Z z u t (Gram.vector ha j)⟫_ℂ := by
  rw [TiltResolve.solve,pencil,push,comp_apply,comp_apply,← adjoint_inner_left,column,column]
  rfl

theorem mass (ha : Occupation a) (X Y Z : Finset (Grid d)) (u t z : ℝ) :
    TiltCorners.mass X Y (TiltResolve.solve (map ha) (z • weights X Y Z u t)) =
      current (Gram.vector ha) X Y Z z u t := by
  simp only [TiltCorners.mass,entry,FlowHessian.current]

theorem bare (ha : Occupation a) (X Y : Finset (Grid d)) :
    TiltCorners.mass X Y (op ha) = FlowVariance.overlap a X Y := by
  unfold TiltCorners.mass FlowVariance.overlap
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖⟪LatticeFourier.point i,op ha (LatticeFourier.point j)⟫_ℂ‖^2 = _
  rw [LatticeFourier.entry,Complex.sq_norm]

#print axioms entry
#print axioms bare

end Lattice.TiltGram
