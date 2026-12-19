module

public import Continuum.Mixer
public import Continuum.PhaseModulation

/-!
# Scalar multipliers on a general measure space
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open scoped ENNReal
open Continuum.Mixer (UnitaryMap)
namespace Continuum.Multipliers

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {f g : Ω → ℂ} {x y : Lp ℂ 2 μ}
variable {A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

def Acts (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : Ω → ℂ) :=
  ∀ x, A x =ᵐ[μ] fun p => f p * x p

theorem congr (h : Acts A f) (e : f =ᵐ[μ] g) : Acts A g := by
  intro x
  filter_upwards [h x,e] with p d l
  rw [d,l]

theorem unique (h : Acts A f) (k : Acts B f) : A = B := by
  apply ContinuousLinearMap.ext
  exact fun x => Lp.ext ((h x).trans (k x).symm)

theorem zero : Acts (μ := μ) 0 0 := by
  intro x
  simp only [zero_apply,Pi.zero_apply,zero_mul]
  exact Lp.coeFn_zero ℂ 2 μ

theorem one : Acts (μ := μ) 1 1 := by
  intro x
  exact ae_of_all _ fun p => (one_mul _).symm

theorem sub (h : Acts A f) (k : Acts B g) : Acts (A-B) (f-g) := by
  intro x
  filter_upwards [h x,k x,Lp.coeFn_sub (A x) (B x)] with p d l m
  rw [sub_apply,m,Pi.sub_apply,d,l,Pi.sub_apply,sub_mul]

theorem add (h : Acts A f) (k : Acts B g) : Acts (A+B) (f+g) := by
  intro x
  filter_upwards [h x,k x,Lp.coeFn_add (A x) (B x)] with p d l m
  rw [add_apply,m,Pi.add_apply,d,l,Pi.add_apply,add_mul]

theorem scale (h : Acts A f) (c : ℂ) : Acts (c • A) (c • f) := by
  intro x
  filter_upwards [h x,Lp.coeFn_smul c (A x)] with p d m
  rw [smul_apply,m,Pi.smul_apply,Pi.smul_apply,d,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem product (h : Acts A f) (k : Acts B g) : Acts (A ∘L B) (f*g) := by
  intro x
  filter_upwards [h (B x),k x] with p d l
  rw [comp_apply,d,l,Pi.mul_apply,mul_assoc]

theorem power (h : Acts A f) (n : ℕ) : Acts (A^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact product ih h

theorem bound (h : Acts A f) {c : ℝ} (u : 0 ≤ c) (l : ∀ᵐ p ∂μ, ‖f p‖ ≤ c) : ‖A‖ ≤ c := by
  apply opNorm_le_bound _ u
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h x,l] with p j k
  rw [j,norm_mul]
  exact mul_le_mul_of_nonneg_right k (norm_nonneg _)

variable (μ) in
theorem exists_map (d : Measurable f) (l : ∀ p, ‖f p‖ ≤ 1) :
    ∃ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, Acts A f := by
  have m (x : Lp ℂ 2 μ) : MemLp (fun p => f p * x p) 2 μ := by
    refine (Lp.memLp x).mono (d.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)) ?_
    exact ae_of_all _ fun p => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (l p)
  let T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun x => (m x).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        refine ((m (x+y)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
        filter_upwards [(m x).coeFn_toLp,(m y).coeFn_toLp,Lp.coeFn_add x y] with p t u v
        simp only [Pi.add_apply,t,u,v,mul_add]
      map_smul' := by
        intro c x
        change _ = c • (m x).toLp _
        apply Lp.ext
        refine ((m (c • x)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
        filter_upwards [(m x).coeFn_toLp,Lp.coeFn_smul c x] with p t u
        simp only [Pi.smul_apply,t,u,smul_eq_mul,mul_left_comm] }
  have q (x : Lp ℂ 2 μ) : ‖T x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(m x).coeFn_toLp] with p j
    change ‖(m x).toLp _ p‖ ≤ _
    rw [j,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (l p)
  exact ⟨T.mkContinuous 1 q,fun x => (m x).coeFn_toLp⟩

theorem duality (h : Acts A f) (k : Acts B (fun p => conj (f p))) : adjoint A = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h y,k x] with p t u
  rw [t,u,RCLike.inner_apply',RCLike.inner_apply',map_mul]
  ring

theorem adj (h : Acts A f) (d : Measurable f) (l : ∀ p, ‖f p‖ ≤ 1) :
    Acts (adjoint A) (fun p => conj (f p)) := by
  obtain ⟨B,v⟩ := exists_map μ (f := fun p => conj (f p))
    (Complex.continuous_conj.measurable.comp d) (by simpa only [RCLike.norm_conj])
  rw [duality h v]
  exact v

theorem unitary (h : Acts A f) (d : Measurable f) (l : ∀ p, ‖f p‖ = 1) : UnitaryMap A := by
  have b := adj h d fun p => (l p).le
  have j : (f * fun p => conj (f p)) = 1 := by
    ext1 p
    simp only [Pi.mul_apply,Pi.one_apply,RCLike.mul_conj,l,one_pow,RCLike.ofReal_one]
  have r := unique (product h b) (show Acts (μ := μ) 1 _ by rw [j]; exact one)
  have e := unique (product b h) (show Acts (μ := μ) 1 _ by rw [mul_comm,j]; exact one)
  exact ⟨fun x => DFunLike.congr_fun e x,fun x => DFunLike.congr_fun r x⟩

end Continuum.Multipliers
