module

public import Thermal.Cylinder

/-!
# Summable influence bounds

A single nonnegative matrix controls the covariance of local tests
on disjoint sets. Summable rows suffice for both the exterior bound
needed for purity and absolute summability of spin correlations.
Neither translation invariance nor a bound at coinciding sites is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Thermal.Cuts Thermal.Specification Thermal.Pure Thermal.Mixing
namespace Thermal.KernelMixing

variable {I : Type}

structure Kernel (I : Type) where
  w : I → I → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  finite : ∀ i, Summable (w i)

def cost (W : Kernel I) (S T : Finset I) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, W.w i j

theorem cost_nonneg (W : Kernel I) (S T : Finset I) : 0 ≤ cost W S T :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => W.nonneg i j

def Controlled (W : Kernel I) (μ : Law I) : Prop :=
  ∀ (S T : Finset I) (f g : Test I), LocalOn S f → LocalOn T g → Disjoint S T →
    |cov μ f g| ≤ ‖f‖ * ‖g‖ * cost W S T

def spin (i : I) : Test I := ⟨fun x => sign x i, continuous_sign i⟩

theorem norm_spin_le (i : I) : ‖spin i‖ ≤ 1 := by
  apply ((spin i).norm_le zero_le_one).mpr
  intro x
  change ‖sign x i‖ ≤ _
  unfold sign
  split <;> simp

theorem local_spin (i : I) : LocalOn {i} (spin i) := by
  intro x y h
  change sign x i = sign y i
  simp [sign,h i (Finset.mem_singleton_self _)]

theorem spin_summable {W : Kernel I} {μ : Law I} (h : Controlled W μ) (i : I) :
    Summable (fun j => |cov μ (spin i) (spin j)|) := by
  apply (W.finite i).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne i] with j hj
  rw [Real.norm_eq_abs,abs_abs]
  refine (h _ _ _ _ (local_spin i) (local_spin j) (Finset.disjoint_singleton.mpr hj.symm)).trans ?_
  simp only [cost,Finset.sum_singleton]
  exact mul_le_of_le_one_left (W.nonneg i j)
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_spin_le _)).trans (norm_spin_le _))

variable [DecidableEq I]

theorem cost_tail (W : Kernel I) (S : Finset I) {δ : ℝ} (pos : 0 < δ) :
    ∃ A : Finset I, S ⊆ A ∧ ∀ T : Finset I, Disjoint T A → cost W S T < δ := by
  have h : Summable (fun j => ∑ i ∈ S, W.w i j) := summable_sum fun i _ => W.finite i
  obtain ⟨A,hA⟩ := summable_iff_vanishing_norm.mp h δ pos
  refine ⟨S ∪ A, Finset.subset_union_left,fun T hd => ?_⟩
  have b := hA T (hd.mono_right Finset.subset_union_right)
  rw [Finset.sum_comm,Real.norm_eq_abs] at b
  exact lt_of_le_of_lt (le_abs_self _) b

theorem local_sdiff {A T : Finset I} {g : Test I} (locality : LocalOn T g)
    (ext : Exterior A g) : LocalOn (T \ A) g := by
  intro x y h
  rw [← ext x (fun i => y i)]
  apply locality
  intro i hi
  by_cases hi' : i ∈ A
  · simp [patch,hi']
  · simp [patch,hi',h i (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)]

theorem cylinder_bound {W : Kernel I} {μ : Law I} (h : Controlled W μ) :
    CylinderMixing μ := by
  intro S f hf ε pos
  have hd : 0 < ‖f‖ * ‖f‖ + 1 := by positivity
  obtain ⟨A,sub,tail⟩ := cost_tail W S (div_pos pos hd)
  refine ⟨A,?_⟩
  intro T g hg ext bound
  have dis : Disjoint (T \ A) A :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 h₂
  have b := h S _ f g hf (local_sdiff hg ext) (dis.symm.mono_left sub)
  have hnorm : ‖g‖ ≤ ‖f‖ := (g.norm_le (norm_nonneg _)).mpr bound
  refine b.trans ((mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg f)).trans (le_add_of_nonneg_right zero_le_one))
    (cost_nonneg _ _ _)).trans ?_)
  rw [mul_comm]
  exact ((lt_div_iff₀ hd).mp (tail _ dis)).le

variable [Countable I]

omit [DecidableEq I] in
theorem continuous_cov (f g : Test I) : Continuous fun μ => cov μ f g :=
  (continuous_mean (f*g).continuous).sub
    ((continuous_mean f.continuous).mul (continuous_mean g.continuous))

theorem pure_of_kernel {W : Kernel I} {P : Pair I} {β : ℝ} {μ : Law I}
    (gibbs : IsGibbs P β μ) (h : Controlled W μ) : IsPure P β μ :=
  pure_of_cylinders gibbs (cylinder_bound h)

end Thermal.KernelMixing
