module

public import Lattice.TiltProfile

/-!
# Endpoint factors for the logarithmic Hessian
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
open Lattice.SiteDiagonal (Acts)
open Continuum.SeparableResponse (attenuation)
open Lattice.TiltGram (weights)
open Lattice.TiltProfile
open Lattice.TiltCorners (mass)
open Lattice.FlowVariance (overlap)
open Lattice.HilbertToll (Bound)
open Lattice.TiltTransfer (Orbit Close)
open Lattice.TiltAlgebra (bracket)
namespace Lattice.TiltMass

universe v
variable {d : Type v} [Fintype d] {s : UnitAddTorus d → ℝ}
    {X Y Z : Finset (Grid d)} {f S V : Operator (Grid d)} {u t z c a b : ℝ}

theorem amplitude (hz : -1 < z) (hu : u ∈ unit) :
    ‖(Real.exp (1/2*logWeight z u):ℂ)‖^2 = 1+u*z := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two,← Real.exp_add,
    show 1/2*logWeight z u+1/2*logWeight z u=logWeight z u by ring,
    Continuum.WavePrice.logWeight,Real.exp_log (Continuum.SeparableResponse.positive hz hu)]

omit [Fintype d] in
theorem factor (xy : Disjoint X Y) (hu : u ∈ unit) (ht : t ∈ unit) (hz : -1 < z)
    (h : Acts f (logProfile X Y Z u t z)) (V : Operator (Grid d)) :
    mass X Y (image f V) = ((1+u*z)*(1+t*z))*mass X Y V := by
  have r := root_acts h
  rw [TiltCorners.mass,TiltCorners.mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have a : logProfile X Y Z u t z i = logWeight z u := by simp [logProfile,profile,hi]
  have b : logProfile X Y Z u t z j = logWeight z t := by
    simp [logProfile,profile,hj,Finset.disjoint_right.mp xy hj]
  rw [TiltFrame.image,TiltAlgebra.tilt,mul_apply_eq_comp,mul_apply_eq_comp,
    SiteDiagonal.on_point r,map_smul,map_smul,inner_smul_right,← adjoint_inner_left,
    SiteDiagonal.star r,SiteDiagonal.on_point r,inner_smul_left,a,b,norm_mul,norm_mul,
    Complex.norm_conj,mul_pow,mul_pow,amplitude hz hu,amplitude hz ht]
  ring

theorem exact_mass (hs : Occupation s) (xy : Disjoint X Y) (xz : Disjoint X Z)
    (yz : Disjoint Y Z) (hu : u ∈ unit) (ht : t ∈ unit) (hz : -1 < z)
    (h : Acts f (logProfile X Y Z u t z)) :
    FlowResponse.pair hs X Y Z z u t =
      attenuation z u t • (mass X Y (image f (TiltResolve.solve (TiltGram.map hs) (shift f))) : ℂ) := by
  rw [factor xy hu ht hz h,log_shift xy xz yz hu ht hz h,TiltGram.mass,FlowResponse.pair,
    ← Complex.coe_smul,smul_eq_mul,← Complex.ofReal_mul,attenuation,inv_mul_cancel_left₀
      (mul_pos (Continuum.SeparableResponse.positive hz hu)
        (Continuum.SeparableResponse.positive hz ht)).ne']

theorem response (hs : Occupation s) (xy : Disjoint X Y) (xz : Disjoint X Z)
    (yz : Disjoint Y Z) (hu : u ∈ unit) (ht : t ∈ unit) (hz : -1 < z)
    (h : Acts f (logProfile X Y Z u t z)) (hx : Orbit S)
    (close : Close S (cut X * image f (TiltResolve.solve (TiltGram.map hs) (shift f)) * cut Y)
      (cut X*op hs*cut Y) a) (bound : Bound (cut X*op hs*cut Y) b) (c : ℝ) :
    ‖c • (FlowResponse.pair hs X Y Z z u t - attenuation z u t • (overlap s X Y : ℂ))‖ ≤
      |c| * price z^2 * (a*(2*b+a)) := by
  have k := TiltCorners.difference hx close bound
  have q : |attenuation z u t| ≤ price z^2 := by
    have r := Continuum.SeparableResponse.positive hz hu
    have j := Continuum.SeparableResponse.positive hz ht
    rw [attenuation,abs_of_pos (by positivity : 0 < ((1+u*z)*(1+t*z))⁻¹),mul_inv,pow_two]
    exact mul_le_mul (Continuum.WavePrice.reciprocal hz hu)
      (Continuum.WavePrice.reciprocal hz ht) (by positivity) (Continuum.WavePrice.positive hz).le
  rw [exact_mass hs xy xz yz hu ht hz h,← TiltGram.bare hs,← smul_sub,← Complex.ofReal_sub,
    norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left q (abs_nonneg _)) k (abs_nonneg _) (by positivity)

#print axioms response

end Lattice.TiltMass
