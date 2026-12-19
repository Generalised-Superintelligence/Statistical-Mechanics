module

public import Lattice.TiltAlgebra
public import Lattice.HilbertTransport

/-!
# Polynomial stability of the weighted correlation operator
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
namespace Lattice.TiltFrame

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f X P : H →L[ℂ] H} {a b c F : ℝ}
variable {V S : H →L[ℂ] H} {p : ℝ}

def root (f : H →L[ℂ] H) := exp ((1/2:ℝ) • f)
def shift (f : H →L[ℂ] H) := exp f - 1
def image (f V : H →L[ℂ] H) := tilt (root f) V
def entry (f V : H →L[ℂ] H) := front (root f) V (shift f)
def exit (f V : H →L[ℂ] H) := back (root f) V (shift f)

structure Data (P f V : H →L[ℂ] H) (p : ℝ) : Prop where
  lower : 2 ≤ p
  base : ‖P‖ ≤ 1
  log : ‖f‖ ≤ Real.log p
  change : ‖shift f‖ ≤ p
  solve : Resolves P (shift f) V
  norm : ‖V‖ ≤ p

theorem inv (f : H →L[ℂ] H) : root f*root (-f) = 1 := by
  rw [root,root,smul_neg,← neg_smul]
  exact exp_opposite f (1/2)

theorem root_bound (hp : 2 ≤ p) (hf : ‖f‖ ≤ Real.log p) : ‖root f‖ ≤ p := by
  have u : 0 < p := by linarith
  have g : ‖(1/2:ℝ) • f‖ ≤ Real.log p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [norm_nonneg f]
  exact (FlowEstimate.exp_norm_bound norm_id_le _).trans
    ((Real.exp_le_exp.mpr g).trans_eq (Real.exp_log u))

omit [CompleteSpace H] in
theorem mul_norm {A B : H →L[ℂ] H} (h : ‖A‖ ≤ a) (k : ‖B‖ ≤ b) : ‖A*B‖ ≤ a*b :=
  (norm_mul_le ..).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

omit [CompleteSpace H] in
theorem factor_bound {A B : H →L[ℂ] H} (h : ‖A‖ ≤ p) (k : ‖B‖ ≤ p)
    (hp : 2 ≤ p) : ‖1-A*B‖ ≤ p^3 := by
  have u : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
  exact (norm_sub_le ..).trans ((add_le_add u (mul_norm h k)).trans
    (by nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sq_nonneg p)]))

theorem entry_bound (h : Data P f V p) : ‖entry f V‖ ≤ p^4 := by
  exact (mul_norm (root_bound h.lower h.log)
    (factor_bound h.norm h.change h.lower)).trans_eq (by ring)

theorem exit_bound (h : Data P f V p) : ‖exit f V‖ ≤ p^4 := by
  exact (mul_norm (factor_bound h.change h.norm h.lower)
    (root_bound h.lower h.log)).trans_eq (by ring)

theorem solve (h : Data P f V p) :
    factor f P 1 * exit f V = 1 ∧ image f V*factor f P 1=source f P 1 := by
  have j : root (-f)*root f=1 := by simpa only [neg_neg] using inv (-f)
  have g := from_factor h.solve (inv f) j
  have u : root (-f) = exp ((-(1:ℝ)/2) • f) := by
    rw [root,smul_neg,neg_div,neg_smul]
  rw [u,shift] at g
  simpa only [factor,source,exit,image,shift,one_smul,root] using g

theorem approximation (w : Data P f V p)
    (hx : ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1)
    (h : Bound (defect f X P) a) (u : Bound (X*f-f*X) b) :
    Bound (image f V-transport X 1 P) (3*p^7*(a+2*b)) := by
  have v := HilbertTransport.estimate w.log w.base hx h u
  obtain ⟨j,k⟩ := solve w
  have e : FlowConjugate.residual f X P 1*exit f V = transport X 1 P-image f V := by
    rw [FlowConjugate.residual,← k,sub_mul,mul_assoc,mul_assoc,j,mul_one,mul_one]
  have g := HilbertToll.neg (right v (exit_bound w))
  rw [e,neg_sub] at g
  have pp : 0 < p := by linarith [w.lower]
  have t : Real.exp (3*Real.log p) = p^3 := by
    simpa only [Nat.cast_ofNat,Real.exp_log pp] using Real.exp_nat_mul (Real.log p) 3
  exact mono g (by rw [t];exact le_of_eq (by ring))

theorem commutator (w : Data P f V p) (c : Commute S (shift f)) (e : Commute S (root f))
    (h : Bound (bracket S P) a) : Bound (bracket S (image f V)) (p^8*a) := by
  rw [image,TiltAlgebra.change w.solve c e]
  exact mono (right (left h (entry_bound w)) (exit_bound w)) (le_of_eq (by ring))

#print axioms approximation
#print axioms commutator

end Lattice.TiltFrame
