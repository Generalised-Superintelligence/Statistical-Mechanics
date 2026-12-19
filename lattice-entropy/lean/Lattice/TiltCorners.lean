module

public import Lattice.TiltConclusion
public import Lattice.FlowSpatial

/-!
# Measuring the two finite corners by Hilbert–Schmidt tests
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
open scoped lp ENNReal
open Lattice.SiteMask (Space mask mask_apply)
open Lattice.WarmCut (Operator cutPoint cutPoint_norm cutPoint_inner mask_adjoint)
open Lattice.FlowSpatial (cut)
namespace Lattice.TiltCorners

universe v
variable {G : Type v} {A B : Operator G} {X Y : Finset G} {a b : ℝ}

def mass (X Y : Finset G) (A : Operator G) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, ‖⟪cutPoint i,A (cutPoint j)⟫_ℂ‖^2

theorem positive (X Y : Finset G) (A : Operator G) : 0 ≤ mass X Y A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem point_system (Y : Finset G) :
    Orthonormal ℂ (fun i : Y => cutPoint i.1) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [cutPoint_inner,cutPoint,lp.single_apply,Pi.single_apply]
  simp

theorem point_fixed {i : G} (hi : i ∈ Y) : cut Y (cutPoint i) = cutPoint i := by
  apply Subtype.ext
  funext j
  by_cases e : j=i
  · subst j;simp [cut,hi]
  simp [cut,cutPoint,lp.single_apply,e]

theorem cut_sq (X : Finset G) (u : Space G) :
    ‖cut X u‖^2 = ∑ i ∈ X, ‖⟪cutPoint i,u⟫_ℂ‖^2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (cut X u)
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat] at h
  rw [h,tsum_eq_sum (s:=X)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [cut,hi,cutPoint_inner]
  · intro i hi
    simp [cut,hi]

theorem sum_eq (X Y : Finset G) (A : Operator G) :
    ∑ j : Y, ‖(cut X*A*cut Y) (cutPoint j)‖^2 = mass X Y A := by
  unfold mass
  rw [Finset.sum_comm,← Finset.sum_coe_sort (s:=Y)]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_apply_eq_comp,point_fixed j.2,mul_apply_eq_comp,cut_sq]

theorem lower (h : Bound (cut X*A*cut Y) a) : mass X Y A ≤ a^2 := by
  rw [← sum_eq]
  exact HilbertToll.test h (point_system Y)

theorem flip (X Y : Finset G) (A : Operator G) :
    mass Y X (adjoint A) = mass X Y A := by
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [adjoint_inner_right,norm_inner_symm]

theorem upper (ha : 0 ≤ a) (h : mass X Y A ≤ a^2) :
    Bound (cut X*A*cut Y) a := by
  apply HilbertToll.of_test ha
  intro ι _ x hx
  simp only [mul_apply_eq_comp,cut_sq]
  rw [Finset.sum_comm]
  refine le_trans ?_ h
  unfold mass
  refine Finset.sum_le_sum fun i hi => ?_
  have u := hx.sum_inner_products_le (s:=Finset.univ) (cut Y (adjoint A (cutPoint i)))
  rw [cut_sq] at u
  refine le_trans (le_of_eq ?_) (u.trans_eq ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← adjoint_inner_left A,← adjoint_inner_left (cut Y),
      show adjoint (cut Y) = cut Y from mask_adjoint _,norm_inner_symm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [adjoint_inner_right,norm_inner_symm]

#print axioms lower
#print axioms upper

variable {Z : Operator G}

theorem transport_inverse (Z P : Operator G) (t : ℝ) :
    transport Z (-t) (transport Z t P) = P := by
  have u := exp_opposite Z (-t)
  rw [neg_neg] at u
  rw [transport,transport,neg_neg,← mul_assoc,← mul_assoc,u,one_mul,mul_assoc,u,mul_one]

theorem reverse (h : Orbit Z) (v : Close Z A B a) (c : Bound A b) : Bound B (b+a) := by
  have e := HilbertToll.sub c v
  rw [sub_sub_cancel] at e
  have g := HilbertFlow.transport_bound Z h e (-1)
  rwa [transport_inverse] at g

theorem difference (h : Orbit Z) (v : Close Z (cut X*A*cut Y) (cut X*B*cut Y) a)
    (c : Bound (cut X*B*cut Y) b) : |mass X Y A-mass X Y B| ≤ a*(2*b+a) := by
  have u (D : Operator G) : Bound (cut X*D*cut Y) (Real.sqrt (mass X Y D)) :=
    upper (Real.sqrt_nonneg _) (Real.sq_sqrt (positive ..)).symm.le
  have f := lower (TiltTransfer.take h v (u B))
  have g := lower (reverse h v (u A))
  have fa := Real.sqrt_nonneg (mass X Y A)
  have fb := Real.sqrt_nonneg (mass X Y B)
  have p := v.1
  have q := c.1
  have eq := Real.sq_sqrt (positive X Y B)
  have ea := Real.sq_sqrt (positive X Y A)
  have y : Real.sqrt (mass X Y B) ≤ b := Real.sqrt_le_iff.mpr ⟨q,lower c⟩
  have x : Real.sqrt (mass X Y A) ≤ a+Real.sqrt (mass X Y B) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,f⟩
  have z : Real.sqrt (mass X Y B) ≤ Real.sqrt (mass X Y A)+a :=
    Real.sqrt_le_iff.mpr ⟨by positivity,g⟩
  have r : |Real.sqrt (mass X Y A)-Real.sqrt (mass X Y B)| ≤ a :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show mass X Y A-mass X Y B =
    (Real.sqrt (mass X Y A)-Real.sqrt (mass X Y B))*
      (Real.sqrt (mass X Y A)+Real.sqrt (mass X Y B)) by nlinarith,
    abs_mul,abs_of_nonneg (add_nonneg fa fb)]
  exact mul_le_mul r (by linarith) (by positivity) p

#print axioms difference

end Lattice.TiltCorners
