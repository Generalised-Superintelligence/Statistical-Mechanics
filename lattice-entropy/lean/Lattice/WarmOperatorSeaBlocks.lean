module

public import Lattice.WarmOperatorVariance

/-! The finite-dimensional pairing governing both halves of a cut
orthogonal projection. -/

@[expose] public section
noncomputable section

open Set ContinuousLinearMap InnerProductSpace Polynomial
open scoped Classical InnerProductSpace lp ComplexConjugate ComplexOrder MatrixOrder Lattice.WarmSeriesLimit
open Lattice.Symbol (sea)
open Lattice.SiteMask Lattice.WarmCut
open Lattice.SitePower (lift lower compression)
open Lattice.LatticeFourier (op)

namespace Lattice.WarmOperatorSea

variable {d : Type*} [Fintype d] {Γ : Set (UnitAddTorus d)}
variable (m : MeasurableSet Γ) (E : Finset (d → ℤ))

abbrev P : Operator (d → ℤ) := op (sea m)
abbrev Q : Operator (d → ℤ) := mask (E : Set (d → ℤ))
abbrev R : Operator (d → ℤ) := mask (E : Set (d → ℤ))ᶜ
abbrev S : Operator (d → ℤ) := splitAt E (P m)

def K : Operator (d → ℤ) := S m E - S m E ^ 2

def lambda (i : E) : ℝ := (Gram.positive (sea m) E).isHermitian.eigenvalues i
def mu (i : E) : ℝ := lambda m E i * (1-lambda m E i)

def u (i : E) : Space (d → ℤ) :=
  lift E ((Gram.positive (sea m) E).isHermitian.eigenvectorBasis i)

def v (i : E) : Space (d → ℤ) := R E (P m (u m E i))

theorem projection_square : P m * P m = P m := LatticeFourier.projection m

theorem projection_selfAdjoint : IsSelfAdjoint (P m) :=
  LatticeFourier.selfAdjoint (sea m)

omit [Fintype d] in
theorem q_r : Q E * R E = 0 := by
  rw [WarmCut.mask_mul,Set.inter_compl_self,mask_empty]

omit [Fintype d] in
theorem r_q : R E * Q E = 0 := by
  rw [WarmCut.mask_mul,Set.compl_inter_self,mask_empty]

omit [Fintype d] in
theorem r_eq : R E = 1-Q E := mask_compl (E : Set (d → ℤ))

omit [Fintype d] in
theorem q_partition : Q E + R E = 1 := by rw [r_eq]; abel

theorem split_formula : S m E = Q E * P m * Q E + R E * P m * R E := rfl

theorem k_blocks : K m E =
    Q E * P m * R E * P m * Q E + R E * P m * Q E * P m * R E := by
  let P₀ := P m
  let Q₀ := Q E
  let R₀ := R E
  have eP : P₀*P₀ = P₀ := projection_square m
  have eQ : Q₀*Q₀ = Q₀ := SiteMask.square _
  have eR : R₀*R₀ = R₀ := SiteMask.square _
  have qr : Q₀*R₀ = 0 := q_r E
  have rq : R₀*Q₀ = 0 := r_q E
  have partition : Q₀+R₀ = 1 := q_partition E
  have e1 : (Q₀*P₀*Q₀)*(R₀*P₀*R₀) = 0 := by
    rw [show (Q₀*P₀*Q₀)*(R₀*P₀*R₀) =
      (Q₀*P₀)*(Q₀*R₀)*P₀*R₀ by simp only [mul_assoc], qr]
    simp
  have e2 : (R₀*P₀*R₀)*(Q₀*P₀*Q₀) = 0 := by
    rw [show (R₀*P₀*R₀)*(Q₀*P₀*Q₀) =
      (R₀*P₀)*(R₀*Q₀)*P₀*Q₀ by simp only [mul_assoc], rq]
    simp
  have left : Q₀*P₀*Q₀ =
      (Q₀*P₀*Q₀)*(Q₀*P₀*Q₀) + Q₀*P₀*R₀*P₀*Q₀ := by
    rw [show (Q₀*P₀*Q₀)*(Q₀*P₀*Q₀) =
      (Q₀*P₀)*(Q₀*Q₀)*P₀*Q₀ by simp only [mul_assoc],eQ,
      ← add_mul,← add_mul,← mul_add,partition,mul_one,
      show Q₀*P₀*P₀ = Q₀*(P₀*P₀) by simp only [mul_assoc],eP]
  have right : R₀*P₀*R₀ =
      (R₀*P₀*R₀)*(R₀*P₀*R₀) + R₀*P₀*Q₀*P₀*R₀ := by
    rw [show (R₀*P₀*R₀)*(R₀*P₀*R₀) =
      (R₀*P₀)*(R₀*R₀)*P₀*R₀ by simp only [mul_assoc],eR,
      ← add_mul,← add_mul,← mul_add,add_comm R₀ Q₀,partition,mul_one,
      show R₀*P₀*P₀ = R₀*(P₀*P₀) by simp only [mul_assoc],eP]
  unfold K
  rw [split_formula]
  change Q₀*P₀*Q₀ + R₀*P₀*R₀ - (Q₀*P₀*Q₀ + R₀*P₀*R₀)^2 = _
  rw [pow_two,add_mul,mul_add,mul_add,e1,e2,zero_add,add_zero]
  calc
    _ = (Q₀*P₀*Q₀-(Q₀*P₀*Q₀)*(Q₀*P₀*Q₀))+
        (R₀*P₀*R₀-(R₀*P₀*R₀)*(R₀*P₀*R₀)) := by abel
    _ = _ := by
      congr 1
      · exact sub_eq_of_eq_add (left.trans (add_comm _ _))
      · exact sub_eq_of_eq_add (right.trans (add_comm _ _))

theorem q_u (i : E) : Q E (u m E i) = u m E i := by
  exact DFunLike.congr_fun (SitePower.mask_lift E) _

theorem r_u (i : E) : R E (u m E i) = 0 := by
  rw [r_eq,sub_apply,one_apply_eq_self,q_u,sub_self]

theorem u_norm (i : E) : ‖u m E i‖ = 1 := by
  change ‖SiteMask.embed E ((Gram.positive (sea m) E).isHermitian.eigenvectorBasis i)‖ = 1
  rw [(SiteMask.embed E).norm_map,(Gram.positive (sea m) E).isHermitian.eigenvectorBasis.orthonormal.norm_eq_one]

theorem q_p_u (i : E) :
    Q E (P m (u m E i)) = lambda m E i • u m E i := by
  let b := (Gram.positive (sea m) E).isHermitian.eigenvectorBasis i
  have h := WarmFinite.trim_lift E (P m) b
  rw [WarmCut.trim_apply] at h
  change Q E (P m (Q E (u m E i))) = lift E (compression (P m) E b) at h
  rw [q_u, WarmFinite.occupation_eigen_action] at h
  exact h.trans (map_smul_of_tower (lift E) _ _)

theorem p_u (i : E) :
    P m (u m E i) = lambda m E i • u m E i+v m E i := by
  rw [← q_p_u,v]
  exact (mask_partition (E : Set (d → ℤ)) _).symm

theorem q_v (i : E) : Q E (v m E i) = 0 := by
  rw [v,← mul_apply_eq_comp,q_r,zero_apply]

theorem r_v (i : E) : R E (v m E i) = v m E i := by
  unfold v
  rw [← mul_apply_eq_comp,SiteMask.square]

theorem q_p_v (i : E) : Q E (P m (v m E i)) = mu m E i • u m E i := by
  have hv : v m E i = P m (u m E i)-lambda m E i • u m E i := by
    rw [p_u]; abel
  have hp : P m (P m (u m E i)) = P m (u m E i) :=
    DFunLike.congr_fun (LatticeFourier.projection m) _
  rw [hv,map_sub,map_smul_of_tower,hp,map_sub,map_smul_of_tower,
    q_p_u,smul_smul,← sub_smul]
  congr 1
  unfold mu
  ring

theorem k_u (i : E) : K m E (u m E i) = mu m E i • u m E i := by
  rw [k_blocks,add_apply]
  simp only [mul_apply_eq_comp,q_u,r_u,map_zero,add_zero]
  change Q E (P m (v m E i)) = _
  exact q_p_v m E i

theorem k_v (i : E) : K m E (v m E i) = mu m E i • v m E i := by
  rw [k_blocks,add_apply]
  simp only [mul_apply_eq_comp,q_v,r_v,map_zero,zero_add,q_p_v,map_smul_of_tower]
  rfl

theorem v_inner (i : E) : ⟪v m E i,v m E i⟫_ℂ = (mu m E i : ℂ) := by
  have hR : adjoint (R E) = R E := mask_adjoint _
  have hQ : adjoint (Q E) = Q E := mask_adjoint _
  have hP : adjoint (P m) = P m := projection_selfAdjoint m
  calc
    _ = ⟪P m (u m E i),v m E i⟫_ℂ := by
      rw [show v m E i = R E (P m (u m E i)) by rfl,← adjoint_inner_right,hR,
        ← mul_apply_eq_comp,SiteMask.square]
    _ = ⟪u m E i,P m (v m E i)⟫_ℂ := by rw [← adjoint_inner_right,hP]
    _ = ⟪u m E i,Q E (P m (v m E i))⟫_ℂ := by
      rw [← adjoint_inner_left (Q E),hQ,q_u]
    _ = _ := by
      rw [q_p_v,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
        inner_self_eq_norm_sq_to_K,u_norm]
      simp

theorem q_expansion (x : Space (d → ℤ)) :
    Q E x = ∑ i : E, ⟪u m E i,x⟫_ℂ • u m E i := by
  let b := (Gram.positive (sea m) E).isHermitian.eigenvectorBasis
  have eh : Q E x = lift E (lower E x) := (DFunLike.congr_fun (range_projection E) x).symm
  rw [eh,← b.sum_repr (lower E x),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (b.repr (lower E x)).ofLp i • u m E i = _
  rw [OrthonormalBasis.repr_apply_apply,adjoint_inner_right]
  rfl

/-- The variance of the split projection is the sum of two finite
frames, with the same nonzero weights on both halves. -/
theorem k_expansion (x : Space (d → ℤ)) :
    K m E x = (∑ i : E, ⟪u m E i,x⟫_ℂ • (mu m E i • u m E i)) +
      ∑ i : E, ⟪v m E i,x⟫_ℂ • v m E i := by
  have hR : adjoint (R E) = R E := mask_adjoint _
  have hQ : adjoint (Q E) = Q E := mask_adjoint _
  have hP : adjoint (P m) = P m := projection_selfAdjoint m
  rw [k_blocks,add_apply]
  simp only [mul_apply_eq_comp]
  conv_lhs => lhs; rw [q_expansion m E x]
  simp only [map_sum,map_smul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← v,q_p_v]
  · rw [q_expansion m E (P m (R E x))]
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← adjoint_inner_left,hP,← adjoint_inner_left,hR]
    rfl

#print axioms k_expansion
#print axioms v_inner
end Lattice.WarmOperatorSea
