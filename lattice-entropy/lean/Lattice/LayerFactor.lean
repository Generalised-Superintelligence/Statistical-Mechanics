module

public import Lattice.LatticeFourier
public import Lattice.SiteMask
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Finite convolution operators on a lattice

A frequency h is represented by the translation x(i) ↦ x(i+h).
This fixes the sign of the coefficients to agree with `Lattice.Symbol`.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open Set Filter Topology ContinuousLinearMap InnerProductSpace
namespace Lattice.LayerFactor

variable {G : Type*} [AddCommGroup G]

abbrev Space (G : Type*) := SiteMask.Space G
abbrev Operator (G : Type*) := Space G →L[ℂ] Space G

def shifted (h : G) (x : Space G) : Space G :=
  ⟨fun i => x (i+h), (memℓp_gen_iff (by norm_num)).mpr
    ((Equiv.addRight h).summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)))⟩

theorem shifted_apply (h : G) (x : Space G) (i : G) : shifted h x i = x (i+h) := rfl

theorem shifted_norm (h : G) (x : Space G) : ‖shifted h x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [shifted_apply]
  congr 1
  exact (Equiv.addRight h).tsum_eq (fun i => ‖x i‖ ^ (2:ℝ≥0∞).toReal)

def shift (h : G) : Operator G :=
  ({ toFun := shifted h
     map_add' := by intro x y; apply Subtype.ext; funext i; rfl
     map_smul' := by intro c x; apply Subtype.ext; funext i; rfl
   } : Space G →ₗ[ℂ] Space G).mkContinuous 1 (by
    intro x; rw [one_mul]; exact (shifted_norm h x).le)

@[simp] theorem shift_apply (h : G) (x : Space G) (i : G) : shift h x i = x (i+h) := rfl

theorem shift_mul (h k : G) : shift h * shift k = shift (h+k) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  simp only [mul_apply_eq_comp,shift_apply,add_assoc]

theorem shift_commute (h k : G) : Commute (shift h) (shift k) := by
  rw [Commute,SemiconjBy,shift_mul,shift_mul,add_comm]

theorem shift_adjoint (h : G) : adjoint (shift h) = shift (-h) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,lp.inner_eq_tsum,lp.inner_eq_tsum]
  simp only [shift_apply]
  rw [← (Equiv.addRight (-h)).tsum_eq (fun i => ⟪y (i+h),x i⟫_ℂ)]
  simp [add_assoc]

/-- A finite sum with frequencies outside S omitted. -/
def convolution (S : Finset G) (w : G → ℂ) : Operator G :=
  ∑ h ∈ S, w h • shift h

theorem convolution_apply (S : Finset G) (w : G → ℂ) (x : Space G) (i : G) :
    convolution S w x i = ∑ h ∈ S, w h * x (i+h) := by
  rw [convolution,sum_apply,lp.coeFn_sum,Finset.sum_apply]
  simp only [smul_apply,lp.coeFn_smul,Pi.smul_apply,shift_apply,smul_eq_mul]

theorem convolution_multiply (S T : Finset G) (w v : G → ℂ) :
    convolution S w * convolution T v =
      ∑ h ∈ S, ∑ k ∈ T, (w h * v k) • shift (h+k) := by
  unfold convolution
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ContinuousLinearMap.mul_def,smul_comp,comp_smul,smul_smul,← ContinuousLinearMap.mul_def,shift_mul]

theorem convolution_commute (S T : Finset G) (w v : G → ℂ) :
    Commute (convolution S w) (convolution T v) := by
  change convolution S w * convolution T v = convolution T v * convolution S w
  rw [convolution_multiply,convolution_multiply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm (w k),add_comm k]

theorem convolution_adjoint (S : Finset G) (w : G → ℂ) :
    adjoint (convolution S w) = ∑ h ∈ S, conj (w h) • shift (-h) := by
  rw [convolution,map_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [map_smulₛₗ,shift_adjoint]

def point (i : G) : Space G := lp.single 2 i 1

omit [AddCommGroup G] in
theorem point_inner (i : G) (x : Space G) : ⟪point i,x⟫_ℂ = x i := by
  rw [point,lp.inner_single_left,RCLike.inner_apply,map_one,mul_one]

omit [AddCommGroup G] in
theorem point_apply (i j : G) : point j i = if i = j then 1 else 0 := by
  rw [point,lp.single_apply,Pi.single_apply]

theorem convolution_entry (S : Finset G) (w : G → ℂ) (i j : G) :
    ⟪point i,convolution S w (point j)⟫_ℂ = if j-i ∈ S then w (j-i) else 0 := by
  rw [point_inner,convolution_apply]
  simp only [point_apply]
  by_cases hm : j-i ∈ S
  · rw [ite_eq_left hm,Finset.sum_eq_single (j-i)]
    · rw [show i+(j-i)=j by abel,ite_eq_left rfl,mul_one]
    · intro k hk ne
      rw [ite_eq_right (show i+k ≠ j from by intro e; apply ne; rw [← e]; abel),mul_zero]
    · exact fun e => (e hm).elim
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [ite_eq_right (show i+k ≠ j from by intro e; apply hm; rw [← e,add_comm,add_sub_cancel_right]; exact hk),mul_zero]

omit [AddCommGroup G] in
theorem ext_entries {A B : Operator G}
    (e : ∀ i j, ⟪point i,A (point j)⟫_ℂ = ⟪point i,B (point j)⟫_ℂ) : A = B := by
  have p (j : G) : A (point j) = B (point j) := by
    apply Subtype.ext
    funext i
    simpa only [point_inner] using e i j
  apply ContinuousLinearMap.ext
  intro x
  have h := lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x
  have a := A.hasSum h
  have b := B.hasSum h
  apply a.unique
  apply b.congr_fun
  intro j
  rw [show lp.single 2 j (x j) = x j • point j by
    rw [point,← lp.single_smul,smul_eq_mul,mul_one],map_smul,map_smul,p]

theorem convolution_eq_op {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
    (ha : Lattice.Symbol.Occupation a) (S : Finset (d → ℤ))
    (outside : ∀ h ∉ S, Lattice.Symbol.coeff a h = 0) :
    convolution S (Lattice.Symbol.coeff a) = LatticeFourier.op ha := by
  apply ext_entries
  intro i j
  rw [convolution_entry]
  change _ = ⟪LatticeFourier.point i,LatticeFourier.op ha (LatticeFourier.point j)⟫_ℂ
  rw [LatticeFourier.entry]
  by_cases h : j-i ∈ S
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,outside _ h]

end Lattice.LayerFactor
