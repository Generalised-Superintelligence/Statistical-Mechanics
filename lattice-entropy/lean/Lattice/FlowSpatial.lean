module

public import Lattice.WarmFinite
public import Lattice.WarmCutRank
public import Lattice.FlowVariance

/-!
# Finite lattice traces in the spatial Hilbert space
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
open Lattice.SiteMask Lattice.WarmCut
open Lattice.SitePower (FiniteSpace lift lower)
open Continuum.PhaseSwitch (Marker)
open Continuum.PhaseDefect (comm)
open Continuum.RankBound (Cost)
namespace Lattice.FlowSpatial

variable {G : Type*} {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def cut (S : Finset G) := mask (S : Set G)

theorem project (S : Finset G) (x : Space G) : cut S x = lift S (lower S x) :=
  (DFunLike.congr_fun (range_projection S) x).symm

theorem projection (S : Finset G) (b : OrthonormalBasis S ℂ (FiniteSpace S)) (x : Space G) :
    cut S x = ∑ i : S, ⟪lift S (b i),x⟫_ℂ • lift S (b i) := by
  rw [project,← b.sum_repr (lower S x),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,OrthonormalBasis.repr_apply_apply,adjoint_inner_right]

theorem compact (S : Finset G) (P : Operator G) :
    IsCompactOperator (trim (S : Set G) P) := by
  have k : IsCompactOperator (mask (S : Set G)) := by
    rw [mask_rank_sum]
    exact Continuum.GramSeries.rank_sum (fun i : S => cutPoint i.1) Finset.univ
  exact k.comp_clm (P ∘L mask (S : Set G))

theorem action (ha : Occupation a) (S : Finset (d → ℤ)) (x : Space (d → ℤ)) :
    let H := (Gram.positive ha S).isHermitian
    let e := fun i => lift S (H.eigenvectorBasis i)
    HasSum (fun i => (H.eigenvalues i : ℂ) • (⟪e i,x⟫_ℂ • e i))
      (trim (S : Set (d → ℤ)) (LatticeFourier.op ha) x) := by
  intro H e
  let A := trim (S : Set (d → ℤ)) (LatticeFourier.op ha)
  have m : A (cut S x) = A x := by
    have sq : mask (S : Set (d → ℤ)) (cut S x) = mask (S : Set (d → ℤ)) x :=
      DFunLike.congr_fun (SiteMask.square (S : Set (d → ℤ))) x
    rw [show A = trim (S : Set (d → ℤ)) (LatticeFourier.op ha) from rfl,trim_apply,sq]
    rfl
  change HasSum _ (A x)
  rw [← m,projection S H.eigenvectorBasis,map_sum]
  apply (hasSum_fintype _).congr_fun
  intro i
  have g : A (e i) = H.eigenvalues i • e i := by
    rw [show e i = lift S (H.eigenvectorBasis i) from rfl]
    exact (WarmFinite.trim_lift S _ _).trans
      (by rw [WarmFinite.occupation_eigen_action,map_smul_of_tower])
  rw [map_smul]
  change _ = ⟪e i,x⟫_ℂ • A (e i)
  rw [g,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_comm]
  rfl

theorem represents (ha : Occupation a) (S : Finset (d → ℤ)) :
    Represents (Continuum.OrthogonalJoin.embed (cut S) (LatticeFourier.op ha))
      (fun f => SiteTrace.trace ha f S) := by
  rw [Continuum.OrthogonalJoin.embed,cut,mask_adjoint]
  let A := trim (S : Set (d → ℤ)) (LatticeFourier.op ha)
  let H := (Gram.positive ha S).isHermitian
  have hA : A.IsSymmetric :=
    (trim_selfAdjoint _ (show IsSelfAdjoint (LatticeFourier.op ha) from LatticeFourier.selfAdjoint ha)).isSymmetric
  have lt : Continuum.SpectrumCount.Light H.eigenvalues := fun _ _ => Summable.of_finite
  obtain ⟨t,p,v⟩ := Continuum.AmbientTrace.complete
    (compact S (LatticeFourier.op ha)) hA (H.eigenvectorBasis.orthonormal.comp_linearIsometry (embed S))
    (SiteTrace.eigenvalue_mem ha S) lt (action ha S)
  exact ⟨t,p,fun f pf => (v f pf.zero).trans (tsum_fintype _)⟩

#print axioms represents

end Lattice.FlowSpatial
