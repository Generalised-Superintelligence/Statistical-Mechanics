module

public import Lattice.TiltInputs

/-!
# A normalized power saving for the separated response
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
open Lattice.TiltConclusion (Setup Approx)
open Lattice.TiltProbes (Probes Edge)
open Lattice.TiltInputs (Estimate)
namespace Lattice.TiltRate

universe v
variable {d : Type v} [Fintype d] {s : UnitAddTorus d → ℝ}
    {X Y Z : Finset (Grid d)} {f S V : Operator (Grid d)} {u t z c a b : ℝ}
variable {k r R C : ℝ} {m : ℕ}

theorem arithmetic {p v : ℝ} (hp : 1 ≤ p) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : |c| * R^2 ≤ 1)
    (x : a ≤ C*R*v*p^m) (y : b ≤ C*R) :
    let τ := 500*p^15*a
    |c| * p^2 * (τ*(2*b+τ)) ≤ (500*502*C^2)*v*p^(32+2*m) := by
  have cr : 0 ≤ C*R := hb.trans y
  have large : 1 ≤ p^(15+m) := one_le_pow₀ hp
  let τ := 500*p^15*a
  have lo : 0 ≤ τ := by unfold τ;positivity
  have t : τ ≤ 500*(C*R)*v*p^(15+m) := by
    refine (mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 500*p^15)).trans_eq ?_
    rw [pow_add];ring
  have s : 2*b+τ ≤ 502*(C*R)*p^(15+m) := by
    have f := (mul_le_of_le_one_right (show 0 ≤ 500*(C*R) by positivity) hv')
    have l := le_mul_of_one_le_right cr large
    linarith [mul_le_mul_of_nonneg_right f (zero_le_one.trans large)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul t s (by positivity) (by positivity))
    (by positivity : 0 ≤ |c| * p^2)) ?_
  calc
    _ = |c| * R^2 * (500*502*C^2 * v * p^(32+2*m)) := by
      rw [pow_add,pow_add,pow_mul]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) e

def Inputs (hs : Occupation s) (X Y Z : Finset (Grid d)) (c r k C : ℝ) (m : ℕ) :=
  ∀ z : ℝ, -1 < z → ∀ u ∈ unit, ∀ t ∈ unit,
    ∃ a b R : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ |c| * R^2 ≤ 1 ∧
      a ≤ C*R*r^(-k)*price z^m ∧ b ≤ C*R ∧ Estimate hs X Y (logProfile X Y Z u t z) z a b

theorem flat (hs : Occupation s) (xy : Disjoint X Y) (xz : Disjoint X Z)
    (yz : Disjoint Y Z) (hr : 1 ≤ r) (hk : 0 < k) (f : Inputs hs X Y Z c r k C m) :
    FlowResponse.Flat hs X Y Z c r k (↑(32+2*m:ℕ)) (500*502*C^2) := by
  intro z hz u hu t ht
  obtain ⟨a,b,R,ha,hb,e,x,y,g⟩ := f z hz u hu t ht
  have p : 1 ≤ price z := by linarith [TiltResolve.pair hz]
  have w : r^(-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  rw [Real.rpow_natCast]
  exact (TiltInputs.response hs xy xz yz hu ht hz g c).trans (arithmetic p (by positivity) w ha hb e x y)

#print axioms flat

end Lattice.TiltRate
