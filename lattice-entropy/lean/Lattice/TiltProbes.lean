module

public import Lattice.TiltTransfer

/-!
# Smoothing the endpoints of a separated correlation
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
open Lattice.TiltFrame (Data shift root image entry exit mul_norm root_bound)
open Lattice.TiltLocal (Screen)
open Lattice.TiltTransfer (Close Orbit fixed product product' smooth extend move take bracket_norm)
namespace Lattice.TiltProbes

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f X P : H →L[ℂ] H} {a b c F : ℝ}
variable {g V T M S : H →L[ℂ] H} {p : ℝ}
variable {A B C D U W : H →L[ℂ] H}

structure Probes (A B U W M : H →L[ℂ] H) : Prop where
  x : ‖A‖ ≤ 1
  y : ‖B‖ ≤ 1
  u : ‖U‖ ≤ 1
  w : ‖W‖ ≤ 1
  mask : ‖M‖ ≤ 1
  onX : (A-U)*M=A-U
  onY : M*(B-W)=B-W

def Edge (M C : H →L[ℂ] H) (a : ℝ) := Bound (M*C) a ∧ Bound (C*M) a

theorem corners (x : ‖A‖ ≤ 1) (y : ‖B‖ ≤ 1) (h : Bound (C-D) a) :
    Bound (A*C*B-A*D*B) a := by
  rw [← sub_mul,← mul_sub]
  simpa only [one_mul] using right (left h x) y

theorem crop (p : Probes A B U W M) (g : Edge M C a) :
    Bound (A*C*B-U*C*W) (4*a) := by
  have x : ‖A-U‖ ≤ 2 := (norm_sub_le ..).trans ((add_le_add p.x p.u).trans_eq (by norm_num))
  have y : ‖B-W‖ ≤ 2 := (norm_sub_le ..).trans ((add_le_add p.y p.w).trans_eq (by norm_num))
  have h := add (right (left g.1 x) p.y) (left (right g.2 y) p.u)
  rw [← mul_assoc (A-U),p.onX,mul_assoc C,p.onY,
    show (A-U)*C*B+U*(C*(B-W)) = A*C*B-U*C*W by noncomm_ring] at h
  exact mono h (le_of_eq (by ring))

theorem carried (hx : Orbit X) (u : Close X D C b) (m : ‖M‖ ≤ 1) (h : ‖C‖ ≤ 2)
    (v : Bound (X*M-M*X) a) (e : Edge M C a) :
    Edge M D (b+3*a) := by
  have l := TiltTransfer.take hx (product hx (fixed hx v) u m h) e.1
  have r := TiltTransfer.take hx (product' hx u (fixed hx v) h m) e.2
  exact ⟨mono l (le_of_eq (by ring)),mono r (le_of_eq (by ring))⟩

theorem placed (hx : Orbit X) (u : Close X D C b) (h : ‖C‖ ≤ 2)
    (p : Probes A B U W M) (x : Bound (X*U-U*X) a) (y : Bound (X*W-W*X) a) :
    Close X (U*D*W) (U*C*W) (b+4*a) := by
  have v := product hx (fixed hx x) u p.u h
  have w := product' hx v (fixed hx y) (mul_norm p.u h) p.w
  exact mono w (le_of_eq (by ring))

theorem replace (hx : Orbit X) (u : Close X D C b) (h : ‖C‖ ≤ 2)
    (p : Probes A B U W M) (x : Bound (X*U-U*X) a) (y : Bound (X*W-W*X) a)
    (e : Edge M C a) (t : Edge M D c) :
    Close X (A*D*B) (A*C*B) (b+8*a+4*c) := by
  have l := placed hx u h p x y
  have r := move hx (extend l (crop p t)) (by rw [← neg_sub];exact HilbertToll.neg (crop p e))
  exact mono r (le_of_eq (by ring))

#print axioms replace

end Lattice.TiltProbes
