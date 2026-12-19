module

public import Lattice.TiltProbes

/-!
# A separated correlation from a smooth approximation and four commutators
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
open Lattice.TiltProbes (Probes Edge corners carried)
namespace Lattice.TiltConclusion

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f X P : H →L[ℂ] H} {a b c F : ℝ}
variable {g V T M S : H →L[ℂ] H} {p : ℝ}
variable {A B C D U W : H →L[ℂ] H}

structure Setup (P f V S A B : H →L[ℂ] H) (p : ℝ) : Prop where
  data : Data P f V p
  x : ‖A‖ ≤ 1
  y : ‖B‖ ≤ 1
  on : A*S=A
  off : S*B=0
  cut : ‖S‖ ≤ 1
  shifted : Commute S (shift f)
  rooted : Commute S (root f)

structure Approx (P f S A B X g T U W M : H →L[ℂ] H) (p a : ℝ) : Prop where
  data : Data P g T p
  shifted : Commute S (shift g)
  rooted : Commute S (root g)
  change : Screen f g M
  endpoints : Probes A B U W M
  thin : Edge M (bracket S P) a
  orbit : Orbit X
  source : Bound (defect g X P) a
  tilt : Bound (X*g-g*X) a
  cut : Bound (X*S-S*X) a
  edge : Bound (X*M-M*X) a
  x : Bound (X*U-U*X) a
  y : Bound (X*W-W*X) a

omit [CompleteSpace H] in
theorem reduce (on : A*S=A) (off : S*B=0) (C : H →L[ℂ] H) :
    A*bracket S C*B=A*C*B := by
  rw [bracket,mul_sub,sub_mul,← mul_assoc A S,on,mul_assoc A (C*S),mul_assoc C S,
    off,mul_zero,mul_zero,sub_zero]

theorem comparison (h : Setup P f V S A B p) (w : Approx P f S A B X g T U W M p a) :
    Close X (A*image f V*B) (A*P*B) (500*p^15*a) := by
  have z := smooth w.orbit w.data h.cut w.source w.tilt w.cut
  have k := bracket_norm h.data.base h.cut
  have r := carried w.orbit z w.endpoints.mask k w.edge w.thin
  have m := TiltLocal.estimate h.data w.data w.change h.shifted h.rooted
    w.shifted w.rooted r.1 r.2
  have u := TiltProbes.replace w.orbit z k w.endpoints w.x w.y w.thin r
  have v := extend u (corners h.x h.y m)
  rw [reduce h.on h.off,reduce h.on h.off] at v
  refine mono v ?_
  have hp : 1 ≤ p := by linarith [h.data.lower]
  have l (j : ℕ) (hj : j ≤ 15) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hj) w.source.1
  linarith [l 0 (by decide),l 7 (by decide),l 8 (by decide),w.source.1]

theorem screened (h : Setup P f V S A B p) (v : Bound (bracket S P) a) :
    Close 0 (A*image f V*B) (A*P*B) (500*p^15*a) := by
  have u := TiltFrame.commutator h.data h.shifted h.rooted v
  have g := corners h.x h.y (HilbertToll.sub u v)
  rw [reduce h.on h.off,reduce h.on h.off] at g
  rw [Close,transport_fixed (Commute.zero_left _)]
  refine mono g ?_
  have hp : 1 ≤ p := by linarith [h.data.lower]
  have l (j : ℕ) (hj : j ≤ 15) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hj) v.1
  linarith [l 0 (by decide),l 8 (by decide),v.1]

#print axioms comparison
#print axioms screened

end Lattice.TiltConclusion
