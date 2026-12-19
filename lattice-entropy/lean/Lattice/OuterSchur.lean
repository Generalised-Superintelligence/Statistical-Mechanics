module

public import Lattice.ResponseFinite
public import Lattice.ResponseDerivative
public import Lattice.LayerSchurSector

/-!
# Schur complement against the full exterior of a finite set

The complement is an infinite lattice projection. The inverse on the
full Hilbert space identifies the finite remaining Schur complement,
and its first variation is obtained from the same block algebra.
-/

@[expose] public section
noncomputable section
open scoped Classical lp InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Lattice.LayerFactor Lattice.LayerSchur Lattice.LayerResponse
namespace Lattice.OuterSchur

variable {G : Type*}

abbrev inside (E : Finset G) : Operator G := SiteMask.mask (↑E : Set G)
abbrev outside (E : Finset G) : Operator G := SiteMask.mask (↑E : Set G)ᶜ

theorem middle_projectors {P A : Operator G} (pp : P*P=P) :
    P * middle P A = middle P A ∧ middle P A * P = middle P A := by
  constructor
  · unfold middle
    rw [← mul_assoc,← mul_assoc,pp]
  · unfold middle
    rw [mul_assoc,pp]

theorem diagonal_projectors {P A : Operator G} (pp : P*P=P) :
    diagonal P A * P = P*A*P ∧ P * diagonal P A = P*A*P := by
  constructor
  · rw [diagonal,add_mul,sub_mul,one_mul,pp,sub_self,zero_add,mul_assoc,pp]
  · rw [diagonal,mul_add,mul_sub,mul_one,pp,sub_self,zero_add,← mul_assoc,← mul_assoc,pp]

theorem middle_solves {P A : Operator G} (pp : P*P=P) (unit : IsUnit (diagonal P A)) :
    P*A*middle P A=P ∧ middle P A*A*P=P := by
  let D := diagonal P A
  let I := Ring.inverse D
  let M := middle P A
  have p := middle_projectors (A := A) pp
  have d := diagonal_projectors (A := A) pp
  have dI : D*I=1 := Ring.mul_inverse_cancel _ unit
  have Id : I*D=1 := Ring.inverse_mul_cancel _ unit
  have comm : D*P=P*D := d.1.trans d.2.symm
  have left : D*M=P := by
    calc
      D*M = D*P*I*P := by dsimp only [M,middle,I,D]; noncomm_ring
      _ = P*(D*I)*P := by rw [comm]; noncomm_ring
      _ = P := by rw [dI,mul_one,pp]
  have right : M*D=P := by
    calc
      M*D = P*I*(P*D) := by dsimp only [M,middle,I,D]; noncomm_ring
      _ = P*(I*D)*P := by rw [← comm]; noncomm_ring
      _ = P := by rw [Id,mul_one,pp]
  have dleft : D*M=P*A*M := by
    change diagonal P A * M = _
    rw [diagonal,add_mul,sub_mul,one_mul,p.1,sub_self,zero_add,mul_assoc,p.1]
  have dright : M*D=M*A*P := by
    change M*diagonal P A = _
    rw [diagonal,mul_add,mul_sub,mul_one,p.2,sub_self,zero_add,
      ← mul_assoc,← mul_assoc M P A,p.2]
  exact ⟨dleft.symm.trans left,dright.symm.trans right⟩

theorem schur_annihilates {P A : Operator G} (pp : P*P=P) (unit : IsUnit (diagonal P A)) :
    P * Schur P A = 0 ∧ Schur P A * P = 0 := by
  have s := middle_solves pp unit
  rw [formula]
  constructor
  · calc
      _ = P*A - (P*A*middle P A)*A := by simp only [mul_sub,mul_assoc]
      _ = 0 := by rw [s.1,sub_self]
  · calc
      _ = A*P - A*(middle P A*A*P) := by simp only [sub_mul,mul_assoc]
      _ = 0 := by rw [s.2,sub_self]

theorem schur_inverse_factors {P A B : Operator G} (ab : A*B=1) (ba : B*A=1) :
    Schur P A * B = 1-A*middle P A ∧ B*Schur P A = 1-middle P A*A := by
  rw [formula]
  constructor
  · calc
      _ = A*B-A*middle P A*(A*B) := by simp only [sub_mul,mul_assoc]
      _ = _ := by rw [ab,mul_one]
  · calc
      _ = B*A-(B*A)*middle P A*A := by simp only [mul_sub,mul_assoc]
      _ = _ := by rw [ba,one_mul]

theorem tangent_factor {P A B D : Operator G} (ab : A*B=1) (ba : B*A=1) :
    tangent P A D = Schur P A * (B*D*B) * Schur P A := by
  have e := schur_inverse_factors (P := P) ab ba
  let M := middle P A
  calc
    tangent P A D = (1-A*M)*D*(1-M*A) := by
      unfold LayerResponse.tangent
      simp only [M,sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
      abel
    _ = (Schur P A*B)*D*(B*Schur P A) := by rw [e.1,e.2]
    _ = _ := by noncomm_ring

theorem restrict_mask_mul (E : Finset G) (A B : Operator G) :
    restrict E (A*inside E*B) = restrict E A*restrict E B := by
  ext i j
  exact ResponseFinite.mask_product E A B i.val j.val

theorem restrict_mask_right (E : Finset G) (A : Operator G) :
    restrict E (A*inside E) = restrict E A := by
  rw [show A*inside E = A*inside E*1 by rw [mul_one],restrict_mask_mul,ResponseFinite.restrict_one,mul_one]

theorem restrict_one (E : Finset G) [DecidableEq G] : restrict E (1 : Operator G) = 1 := by
  ext i j
  change entry (1 : Operator G) i.val j.val = (1 : Matrix E E ℂ) i j
  rw [ResponseFinite.entry_apply]
  change point j.val i.val = _
  rw [point_apply,Matrix.one_apply]
  by_cases h : i.val=j.val
  · rw [ite_eq_left h,ite_eq_left (Subtype.ext h)]
  · rw [ite_eq_right h,ite_eq_right (fun e => h (congrArg Subtype.val e))]

theorem restrict_mask (E : Finset G) [DecidableEq G] : restrict E (inside E) = 1 := by
  simpa only [one_mul,restrict_one] using restrict_mask_right E (1 : Operator G)

theorem schur_inside (E : Finset G) {A : Operator G} (unit : IsUnit (diagonal (outside E) A)) :
    inside E * Schur (outside E) A = Schur (outside E) A ∧
      Schur (outside E) A * inside E = Schur (outside E) A := by
  have annih := schur_annihilates (SiteMask.square _) unit
  have q : inside E = 1-outside E := by
    change SiteMask.mask (↑E : Set G) = 1 - SiteMask.mask (↑E : Set G)ᶜ
    rw [SiteMask.mask_compl]; abel
  constructor
  · rw [q,sub_mul,one_mul,annih.1,sub_zero]
  · rw [q,mul_sub,mul_one,annih.2,sub_zero]

theorem middle_inside_zero (E : Finset G) (A : Operator G) : middle (outside E) A * inside E=0 := by
  have m := (middle_projectors (A := A) (SiteMask.square (↑E : Set G)ᶜ)).2
  have q : inside E = 1-outside E := by
    change SiteMask.mask (↑E : Set G) = 1 - SiteMask.mask (↑E : Set G)ᶜ
    rw [SiteMask.mask_compl]; abel
  rw [q,mul_sub,mul_one,m,sub_self]

/-- Multiplication of the finite Schur complement by the finite restriction
of the full inverse gives the identity. -/
theorem restrict_inverse_product (E : Finset G) [DecidableEq G] {A B : Operator G}
    (ab : A*B=1) (ba : B*A=1) (unit : IsUnit (diagonal (outside E) A)) :
    restrict E (Schur (outside E) A) * restrict E B = 1 := by
  let S := Schur (outside E) A
  have sQ := (schur_inside E unit).2
  have e := (schur_inverse_factors (P := outside E) ab ba).1
  have h : S*inside E*B*inside E=inside E := by
    calc
      _ = S*B*inside E := by rw [sQ]
      _ = (1-A*middle (outside E) A)*inside E := by rw [e]
      _ = _ := by rw [sub_mul,one_mul,mul_assoc,middle_inside_zero,mul_zero,sub_zero]
  rw [← restrict_mask_mul,← restrict_mask_right E (S*inside E*B),h,restrict_mask]

theorem restrict_outer_inverse (E : Finset G) [DecidableEq G] {A B : Operator G}
    (ab : A*B=1) (ba : B*A=1) (unit : IsUnit (diagonal (outside E) A)) :
    restrict E (Schur (outside E) A) = (restrict E B)⁻¹ :=
  (Matrix.inv_eq_left_inv (restrict_inverse_product E ab ba unit)).symm

theorem restrict_outer_tangent (E : Finset G) [DecidableEq G] {A B D : Operator G}
    (ab : A*B=1) (ba : B*A=1) (unit : IsUnit (diagonal (outside E) A)) :
    restrict E (tangent (outside E) A D) =
      (restrict E B)⁻¹ * restrict E (B*D*B) * (restrict E B)⁻¹ := by
  let S := Schur (outside E) A
  have q := schur_inside E unit
  have e : S*(B*D*B)*S = S*inside E*(B*D*B)*inside E*S := by
    rw [q.2,mul_assoc (S*(B*D*B)) (inside E) S,q.1]
  rw [tangent_factor ab ba,e,restrict_mask_mul,restrict_mask_mul,restrict_outer_inverse E ab ba unit]

theorem restrict_outer_trace (E : Finset G) [DecidableEq G] {A B D : Operator G}
    (ab : A*B=1) (ba : B*A=1) (unit : IsUnit (diagonal (outside E) A)) :
    Matrix.trace ((restrict E (Schur (outside E) A))⁻¹ * restrict E (tangent (outside E) A D)) =
      Matrix.trace ((restrict E B)⁻¹ * restrict E (B*D*B)) := by
  let R := (restrict E B)⁻¹
  have r : IsUnit R := IsUnit.of_mul_eq_one (restrict E B) (by
    change (restrict E B)⁻¹ * restrict E B = 1
    rw [← restrict_outer_inverse E ab ba unit]
    exact restrict_inverse_product E ab ba unit)
  have rr : R⁻¹*R=1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp r)
  rw [restrict_outer_inverse E ab ba unit,restrict_outer_tangent E ab ba unit]
  change Matrix.trace (R⁻¹ * (R * restrict E (B*D*B) * R)) = _
  rw [← mul_assoc,← mul_assoc,rr,one_mul,Matrix.trace_mul_comm]

end Lattice.OuterSchur
