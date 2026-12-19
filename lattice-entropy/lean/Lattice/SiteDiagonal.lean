module

public import Lattice.TiltResolve
public import Lattice.FlowSpatial

/-!
# Bounded real multipliers on lattice sites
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
namespace Lattice.SiteDiagonal

universe v
variable {G : Type v} {A B : Operator G} {a b : G → ℝ} {K z : ℝ}

def Acts (A : Operator G) (w : G → ℝ) : Prop :=
  ∀ (x : Space G) (i : G), A x i = (w i:ℂ)*x i

theorem single (S : Finset G) : Acts (cut S) (fun i => if i ∈ S then 1 else 0) := by
  intro x i
  by_cases e : i ∈ S <;> simp [cut,e]

theorem unit : Acts (1 : Operator G) (fun _ => 1) := by
  intro x i
  simp [one_apply_eq_self]

theorem scale (h : Acts A a) (s : ℝ) : Acts (s • A) (fun i => s*a i) := by
  intro x i
  rw [smul_apply,lp.coeFn_smul,Pi.smul_apply,← Complex.coe_smul,smul_eq_mul,h,
    Complex.ofReal_mul,mul_assoc]

theorem add (h : Acts A a) (g : Acts B b) : Acts (A+B) (fun i => a i+b i) := by
  intro x i
  rw [add_apply,lp.coeFn_add,Pi.add_apply,h,g,Complex.ofReal_add,add_mul]

theorem sub (h : Acts A a) (g : Acts B b) : Acts (A-B) (fun i => a i-b i) := by
  intro x i
  rw [sub_apply,lp.coeFn_sub,Pi.sub_apply,h,g,Complex.ofReal_sub,sub_mul]

theorem mul (h : Acts A a) (g : Acts B b) : Acts (A*B) (fun i => a i*b i) := by
  intro x i
  rw [mul_apply_eq_comp,h,g,Complex.ofReal_mul,mul_assoc]

theorem neg (h : Acts A a) : Acts (-A) (fun i => -a i) := by
  intro x i
  rw [neg_apply,lp.coeFn_neg,Pi.neg_apply,h,Complex.ofReal_neg,neg_mul]

theorem eq (h : Acts A a) (g : Acts B b) (e : ∀ i, a i=b i) : A=B := by
  ext x i
  rw [h,g,e]

theorem commute (h : Acts A a) (g : Acts B b) : Commute A B :=
  eq (mul h g) (mul g h) (fun _ => mul_comm ..)

theorem zero (h : Acts A a) (e : ∀ i, a i=0) : A = 0 := by
  ext x i
  rw [h,e,Complex.ofReal_zero,zero_mul]
  rfl

theorem on_point (h : Acts A a) (i : G) : A (cutPoint i) = (a i:ℂ) • cutPoint i := by
  ext j
  rw [h,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases g : i=j
  · rw [g]
  simp [cutPoint,lp.single_apply,Ne.symm g]

theorem norm (h : Acts A a) (hp : 0 ≤ K) (u : ∀ i, |a i| ≤ K) : ‖A‖ ≤ K := by
  refine opNorm_le_bound _ hp fun x => ?_
  rw [← Real.norm_of_nonneg hp,← norm_smul]
  apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
  intro i
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,lp.coeFn_smul,
    Pi.smul_apply,norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (u i) (norm_nonneg _)

theorem exists_op (hp : 0 ≤ K) (u : ∀ i, |a i| ≤ K) : ∃ A : Operator G, Acts A a := by
  have le (x : Space G) (i : G) : ‖(a i:ℂ)*x i‖ ≤ ‖((K:ℂ) • x) i‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,lp.coeFn_smul,Pi.smul_apply,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (u i) (norm_nonneg _)
  let f (x : Space G) : Space G := ⟨fun i => (a i:ℂ)*x i,(lp.memℓp ((K:ℂ) • x)).mono' (le x)⟩
  let A : Space G →ₗ[ℂ] Space G :=
    { toFun := f
      map_add' := by
        intro x y
        ext i
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        ext i
        exact mul_left_comm _ _ _ }
  have b (x : Space G) : ‖A x‖ ≤ K*‖x‖ :=
    (lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0) (le x)).trans_eq
      (by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp])
  exact ⟨A.mkContinuous K b,fun _ _ => rfl⟩

#print axioms exists_op

theorem star (h : Acts A a) : adjoint A=A := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [h,h,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem effect (h : Acts A a) (u : ∀ i, a i ∈ Icc (0:ℝ) 1) : Effect A := by
  obtain ⟨B,hb⟩ := exists_op (a:=fun i => Real.sqrt (a i)) zero_le_one (fun i =>
    by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_one.mpr (u i).2)
  have k : ‖B‖ ≤ 1 := norm hb zero_le_one (fun i =>
    by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_one.mpr (u i).2)
  have e : B*B=A := eq (mul hb hb) h (fun i => Real.mul_self_sqrt (u i).1)
  intro x
  have r := B.le_of_opNorm_le k x
  rw [one_mul] at r
  change RCLike.re ⟪x,A x⟫_ℂ ∈ _
  rw [← e,mul_apply_eq_comp,← adjoint_inner_left,star hb,inner_self_eq_norm_sq (𝕜:=ℂ)]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) r _⟩

theorem powers (h : Acts A a) (n : ℕ) : Acts (A^n) (fun i => a i^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (unit (G:=G))
  | succ n ih =>
    simp only [pow_succ]
    exact mul ih h

theorem exponential (h : Acts A a) : Acts (exp A) (fun i => Real.exp (a i)) := by
  intro x i
  have s := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 i).hasSum
    ((ContinuousLinearMap.apply ℂ (Space G) x).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A))
  have g := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (a i:ℂ)).mul_right (x i)
  rw [← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp] at g
  apply s.unique
  apply g.congr_fun
  intro n
  change (((n.factorial:ℂ)⁻¹ • A^n) x) i = _
  rw [smul_apply,lp.coeFn_smul,Pi.smul_apply,powers h,Complex.ofReal_pow,
    smul_eq_mul,smul_eq_mul,mul_assoc]

#print axioms effect
#print axioms exponential

end Lattice.SiteDiagonal
