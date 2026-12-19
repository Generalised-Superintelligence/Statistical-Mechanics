module

public import Lattice.TiltFrame
public import Continuum.CompressionPair
public import Continuum.ResponseNorm

/-!
# Positive contractions and the change of weight
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace
open NormedSpace (exp)
open Lattice.HilbertToll (batch Batch Bound)
open Lattice.FlowConjugate
open Lattice.HilbertToll (left right add sub scale mono)
open Lattice.HilbertFlow (transport_bound displacement)
open Lattice.TiltAlgebra
open Lattice.TiltFrame (Data shift root image)
open Continuum.CompressionPair (push pull)
open Continuum.PencilBound (Effect)
open Continuum.ResolventPath (res)
open Continuum.RealResolvent (price)
open Continuum.WavePrice (logWeight)
open Continuum.SquareFTC (unit)
namespace Lattice.TiltResolve

universe v
variable {H G : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {f W : H →L[ℂ] H} {T : G →L[ℂ] H} {z : ℝ}

def solve (T : G →L[ℂ] H) (B : H →L[ℂ] H) := push T (res (pull T B))

theorem pair (hz : -1 < z) : 2 ≤ price z := by
  have h : 0 < 1+z := by linarith
  have c : 1-z ≤ (1+z)⁻¹ := by
    rw [← one_div,le_div_iff₀ h]
    nlinarith [sq_nonneg z]
  rw [price]
  linarith [le_abs_self z]

theorem pulled (h : ‖T‖ ≤ 1) (p : Effect W) : Effect (pull T W) := by
  intro x
  have a := (T.le_of_opNorm_le h x)
  rw [one_mul] at a
  change (⟪x,adjoint T (W (T x))⟫_ℂ).re ∈ _
  rw [adjoint_inner_right]
  exact ⟨(p (T x)).1, (p (T x)).2.trans (pow_le_pow_left₀ (norm_nonneg _) a _)⟩

theorem push_bound (h : ‖T‖ ≤ 1) (M : G →L[ℂ] G) : ‖push T M‖ ≤ ‖M‖ := by
  have g : ‖adjoint T‖ ≤ 1 := by rwa [adjoint.norm_map]
  exact (T.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans
    ((M.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) g)))

theorem resolvent (u : IsUnit (1+pull T W)) : Resolves (push T 1) W (solve T W) := by
  obtain ⟨l,r⟩ := Continuum.CompressionPair.solved u
  rw [Continuum.DressedProjection.left,sub_mul,one_mul,sub_eq_iff_eq_add] at l
  rw [Continuum.DressedProjection.right,mul_sub,mul_one,← mul_assoc,sub_eq_iff_eq_add] at r
  exact ⟨r.symm,l.symm⟩

theorem scaled (T : G →L[ℂ] H) (W : H →L[ℂ] H) (z : ℝ) :
    pull T (z • W) = z • pull T W := by
  ext x : 1
  simp only [pull,comp_apply,smul_apply]
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem data (h : ‖T‖ ≤ 1) (hz : -1 < z) (p : Effect W) (u : ‖W‖ ≤ 1)
    (a : shift f = z • W) (b : ‖f‖ ≤ Real.log (price z)) :
    Data (push T 1) f (solve T (shift f)) (price z) := by
  have g := pulled h p
  refine ⟨pair hz,(push_bound h _).trans norm_id_le,b,?_,resolvent ?_,?_⟩
  · rw [a,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) u).trans (Continuum.WavePrice.parameter hz)
  · rw [a,scaled]
    exact Continuum.PencilBound.invertible g hz
  · rw [solve,a,scaled]
    exact (push_bound h _).trans (Continuum.ResponseNorm.inverse g hz)

#print axioms data

end Lattice.TiltResolve
