module

public import Lattice.TiltLocal

/-!
# Transport estimates for smooth probes and correlation differences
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
namespace Lattice.TiltTransfer

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f X P : H →L[ℂ] H} {a b c F : ℝ}
variable {g V T M S : H →L[ℂ] H} {p : ℝ}
variable {A B C D : H →L[ℂ] H}

def Orbit (X : H →L[ℂ] H) := ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1
def Close (X A B : H →L[ℂ] H) (a : ℝ) := Bound (A-transport X 1 B) a

theorem fixed (hx : Orbit X) (h : Bound (X*A-A*X) a) : Close X A A a := by
  have u := HilbertToll.neg (displacement X A hx h 1)
  simpa only [Close,neg_sub,abs_one,one_mul] using u

theorem product (hx : Orbit X) (u : Close X A B a) (v : Close X C D b)
    {s t : ℝ} (l : ‖A‖ ≤ s) (r : ‖D‖ ≤ t) : Close X (A*C) (B*D) (s*b+t*a) := by
  unfold Close
  rw [transport_mul]
  have k := (FlowEstimate.transport_bound X D hx 1).trans r
  have e := add (left v l) (right u k)
  rwa [mul_sub,sub_mul,sub_add_sub_cancel] at e

omit [CompleteSpace H] in
theorem difference (u : Close X A B a) (v : Close X C D b) :
    Close X (A-C) (B-D) (a+b) := by
  rw [Close,transport_sub,show A-C-(transport X 1 B-transport X 1 D) =
    A-transport X 1 B-(C-transport X 1 D) by abel]
  exact HilbertToll.sub u v

omit [CompleteSpace H] in
theorem extend (h : Close X A B a) (g : Bound (C-A) b) :
    Close X C B (b+a) := by
  have e := add g h
  rwa [sub_add_sub_cancel] at e

theorem move (hx : Orbit X) (h : Close X A B a) (g : Bound (B-C) b) :
    Close X A C (a+b) := by
  have v := add h (HilbertFlow.transport_bound X hx g 1)
  rwa [transport_sub,sub_add_sub_cancel] at v

theorem take (hx : Orbit X) (h : Close X A B a) (g : Bound B b) : Bound A (a+b) := by
  have v := add h (HilbertFlow.transport_bound X hx g 1)
  rwa [sub_add_cancel] at v

theorem product' (hx : Orbit X) (u : Close X A B a) (v : Close X C D b)
    {s t : ℝ} (l : ‖B‖ ≤ s) (r : ‖C‖ ≤ t) : Close X (A*C) (B*D) (t*a+s*b) := by
  unfold Close
  rw [transport_mul]
  have k := (FlowEstimate.transport_bound X B hx 1).trans l
  have e := add (right u r) (left v k)
  rwa [sub_mul,mul_sub,sub_add_sub_cancel] at e

theorem base (hx : Orbit X) (w : Data P g T p)
    (h : Bound (defect g X P) a) (u : Bound (X*g-g*X) a) :
    Close X (image g T) P (9*p^7*a) := by
  exact mono (TiltFrame.approximation w hx h u) (le_of_eq (by ring))

omit [CompleteSpace H] in
theorem bracket_norm (p : ‖P‖ ≤ 1) (s : ‖S‖ ≤ 1) : ‖bracket S P‖ ≤ 2 :=
  (norm_sub_le ..).trans ((add_le_add (mul_norm s p) (mul_norm p s)).trans_eq (by norm_num))

theorem smooth (hx : Orbit X) (w : Data P g T p) (s : ‖S‖ ≤ 1)
    (h : Bound (defect g X P) a) (u : Bound (X*g-g*X) a) (j : Bound (X*S-S*X) a) :
    Close X (bracket S (image g T)) (bracket S P) (20*p^7*a) := by
  have f := base hx w h u
  have left' := product hx (fixed hx j) f s w.base
  have right' : Close X (image g T*S) (P*S) (9*p^7*a+a) := by
    simpa only [one_mul] using product' hx f (fixed hx j) w.base s
  have low : 1 ≤ p^7 := one_le_pow₀ (by linarith [w.lower])
  exact mono (difference left' right') (by linarith [mul_le_mul_of_nonneg_right low h.1])

#print axioms smooth

end Lattice.TiltTransfer
