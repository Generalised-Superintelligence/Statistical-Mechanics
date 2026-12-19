module

public import Lattice.TiltFrame

/-!
# Local changes of a tilt act only through the changed sites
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
namespace Lattice.TiltLocal

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {f X P : H →L[ℂ] H} {a b c F : ℝ}
variable {g V T M S : H →L[ℂ] H} {p : ℝ}

structure Screen (f g M : H →L[ℂ] H) : Prop where
  root_left : M*(root f-root g) = root f-root g
  root_right : (root f-root g)*M = root f-root g
  shift_left : M*(shift f-shift g) = shift f-shift g
  shift_right : (shift f-shift g)*M = shift f-shift g
  inverse : Commute M (root (-g))

def frontChange (f g V : H →L[ℂ] H) :=
  front (root f) V (shift f-shift g)*root (-g)

def backChange (f g V : H →L[ℂ] H) :=
  root (-g)*back (root f) V (shift f-shift g)

theorem transfer (a : Data P f V p) (b : Data P g T p)
    (sf : Commute S (shift f)) (rf : Commute S (root f))
    (sg : Commute S (shift g)) (rg : Commute S (root g)) :
    bracket S (image f V) =
      frontChange f g V * bracket S (image g T) * backChange f g V := by
  have e : root (-g)*root g=1 := by simpa using TiltFrame.inv (-g)
  rw [TiltFrame.image,TiltFrame.image,TiltAlgebra.change a.solve sf rf,TiltAlgebra.change b.solve sg rg,
    TiltAlgebra.compare a.solve b.solve e,compare_back a.solve b.solve (TiltFrame.inv g)]
  simp only [frontChange,backChange,mul_assoc]

theorem first (h : Screen f g M) (V : H →L[ℂ] H) :
    (frontChange f g V-1)*M = frontChange f g V-1 := by
  have e : frontChange f g V-1 =
      ((root f-root g)-root f*V*(shift f-shift g))*root (-g) := by
    unfold frontChange front
    rw [sub_mul,sub_mul,TiltFrame.inv]
    noncomm_ring
  rw [e,mul_assoc,← h.inverse.eq,← mul_assoc,sub_mul,h.root_right,
    mul_assoc (root f*V),h.shift_right]

theorem last (h : Screen f g M) (V : H →L[ℂ] H) :
    M*(backChange f g V-1) = backChange f g V-1 := by
  have u : root (-g)*root g=1 := by simpa using TiltFrame.inv (-g)
  have e : backChange f g V-1 =
      root (-g)*((root f-root g)-(shift f-shift g)*V*root f) := by
    unfold backChange back
    rw [mul_sub (root (-g)) (root f-root g),mul_sub _ (root f),u]
    noncomm_ring
  rw [e,← mul_assoc,h.inverse.eq,mul_assoc,mul_sub M,h.root_left,← mul_assoc M,
    ← mul_assoc M,h.shift_left]

theorem identity (h : Screen f g M) (V C : H →L[ℂ] H) :
    frontChange f g V*C*backChange f g V-C =
      (frontChange f g V-1)*(M*C)*backChange f g V+C*M*(backChange f g V-1) := by
  rw [← mul_assoc (frontChange f g V-1),first h,mul_assoc C,last h]
  noncomm_ring

#print axioms transfer
#print axioms identity

omit [CompleteSpace H] in
theorem cost {A B : H →L[ℂ] H} (u : 2 ≤ p) (a : ‖A‖ ≤ p) (b : ‖B‖ ≤ 2*p) :
    ‖1-A*B‖ ≤ 3*p^2 := by
  have v : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
  exact (norm_sub_le ..).trans ((add_le_add v (mul_norm a b)).trans (by nlinarith))

theorem change_bound (u : Data P f V p) (v : Data P g T p) :
    ‖frontChange f g V‖ ≤ 3*p^4 ∧ ‖backChange f g V‖ ≤ 3*p^4 := by
  have l := root_bound u.lower u.log
  have r := root_bound (f:=-g) v.lower (by rw [norm_neg];exact v.log)
  have b : ‖shift f-shift g‖ ≤ 2*p :=
    (norm_sub_le ..).trans ((add_le_add u.change v.change).trans_eq (by ring))
  have a : ‖1-(shift f-shift g)*V‖ ≤ 3*p^2 := by
    have z : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
    exact (norm_sub_le ..).trans ((add_le_add z (mul_norm b u.norm)).trans (by nlinarith [u.lower]))
  exact ⟨(mul_norm (mul_norm l (cost u.lower u.norm b)) r).trans_eq (by ring),
    (mul_norm r (mul_norm a l)).trans_eq (by ring)⟩

omit [CompleteSpace H] in
theorem shift_norm {A : H →L[ℂ] H} (hp : 2 ≤ p) (h : ‖A‖ ≤ 3*p^4) :
    ‖A-1‖ ≤ 4*p^4 := by
  have v : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
  have g : 1 ≤ p^4 := one_le_pow₀ (by linarith)
  exact (norm_sub_le ..).trans (by linarith)

theorem estimate (u : Data P f V p) (v : Data P g T p) (h : Screen f g M)
    (sf : Commute S (shift f)) (rf : Commute S (root f))
    (sg : Commute S (shift g)) (rg : Commute S (root g))
    (l : Bound (M*bracket S (image g T)) a)
    (r : Bound (bracket S (image g T)*M) a) :
    Bound (bracket S (image f V)-bracket S (image g T)) (16*p^8*a) := by
  rw [transfer u v sf rf sg rg,identity h]
  obtain ⟨x,y⟩ := change_bound u v
  refine mono (add (right (left l (shift_norm u.lower x)) y) (right r (shift_norm u.lower y))) ?_
  have b : 1 ≤ p^4 := one_le_pow₀ (by linarith [u.lower])
  have k := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ p^4)
  have m := mul_le_mul_of_nonneg_right k l.1
  linarith

#print axioms estimate

end Lattice.TiltLocal
