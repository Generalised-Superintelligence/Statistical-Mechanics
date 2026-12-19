module

public import Dipolar.SideTransform

/-!
# The straight-side gap at the first crossing

Subtract the crossing exchange under the same integral. The two
shortest lengths give rational functions of the decay ratio.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.StrongPlaquette Dipolar.RectangleSplit
open Dipolar.SideTransform Dipolar.WidthKernel
namespace Dipolar.SideGap

def crossing (p : Space) :=
  2 * (Moments.weight true p * profile (ratio true p) 1) -
    Moments.weight true p * profile (ratio true p) 2

def net (m : ℕ) (p : Space) := value m p - crossing p

theorem finite : Integrable crossing (law true) :=
  (((Moments.data true).integrable 1).const_mul 2).sub ((Moments.data true).integrable 2)

theorem exchange : c₁ = ∫ p, crossing p ∂law true := by
  unfold crossing
  rw [integral_sub (((Moments.data true).integrable 1).const_mul 2)
    ((Moments.data true).integrable 2),integral_const_mul]
  unfold c₁ CheckerSelection.tie GibbsStability.exchange LineRigidity.crossing Moments.D widths
  norm_num

theorem integrable (m : ℕ) : Integrable (net m) (law true) :=
  (SideTransform.finite m).sub finite

theorem side_eq {m : ℕ} (p : 0 < m) : side m = 4 * ∫ t, net m t ∂law true := by
  rw [SideSum.sum p,SideTransform.representation,exchange,← integral_sub (SideTransform.finite _) finite]
  rfl

theorem shortest {p : Space} (u : 0 < ratio true p) (v : ratio true p < 1) :
    net 1 p = amplitude true p * ratio true p / (1 + ratio true p ^ 2) ∧
    net 2 p = net 1 p * (ratio true p * (1-ratio true p) / (1+ratio true p)) := by
  have w : 0 < 1-ratio true p := sub_pos.mpr v
  unfold net value poly crossing Moments.weight profile
  constructor <;> field_simp <;> ring

theorem pointwise : ∀ᵐ t ∂law true,
    0 < net 2 t ∧ 4 * net 2 t < net 1 t ∧ net 1 t ≤ amplitude true t * ratio true t := by
  filter_upwards [valid true,half_gap] with t v h
  obtain ⟨a,u,l⟩ := v
  obtain ⟨e,b⟩ := shortest u l
  have g := h.trans StaggerBound.exp_bound
  have w := sub_pos.mpr l
  have p : 0 < net 1 t := by rw [e]; positivity
  have r : ratio true t * (1-ratio true t) / (1+ratio true t) < 1/4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [g,u,sq_nonneg (ratio true t)]
  rw [b]
  refine ⟨by positivity,by linarith only [mul_lt_mul_of_pos_left r p],?_⟩
  rw [e]
  exact div_le_self (by positivity) (by linarith only [sq_nonneg (ratio true t)])

theorem strict {g : Space → ℝ} (s : Integrable g (law true))
    (h : ∀ᵐ t ∂law true, 0 < g t) : 0 < ∫ t, g t ∂law true := by
  have nn : 0 ≤ᵐ[law true] g := h.mono (fun _ p => p.le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun e => ?_
  obtain ⟨t,v,z⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae nn s).mp e.symm)).exists
  exact v.ne' z

theorem positive : 0 < side 2 := by
  rw [side_eq (by decide : 0 < 2)]
  exact mul_pos (by norm_num) (strict (integrable _) (pointwise.mono fun _ p => p.1))

theorem short : 4 * side 2 < side 1 := by
  have v := strict ((integrable 1).sub ((integrable 2).const_mul 4))
    (pointwise.mono fun _ p => sub_pos.mpr p.2.1)
  simp only [Pi.sub_apply] at v
  rw [integral_sub (integrable 1) ((integrable 2).const_mul 4),integral_const_mul] at v
  rw [side_eq (by decide : 0 < 1),side_eq (by decide : 0 < 2)]
  linarith only [v]

theorem upper : side 1 < 4 * (6316/1000000) := by
  have k := PhysicalMix.representation true 1
  norm_num at k
  have b := PhysicalMix.term_integrable true 1
  simp only [pow_one] at b
  have t := integral_mono_ae (integrable 1) b (pointwise.mono fun _ p => p.2.2)
  rw [side_eq (by decide : 0 < 1)]
  linarith only [t,k,StaggerBound.second_sharp]

theorem minimum {m : ℕ} (h : 2 ≤ m) : side 2 ≤ side m := by
  rw [side_eq (by decide : 0 < 2),side_eq (show 0 < m by omega)]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable _) (integrable _) ?_) (by norm_num)
  filter_upwards [valid true] with p v
  unfold net value poly
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ v.1.le
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub_left
  rw [neg_sq]
  apply le_trans (le_abs_self _)
  rw [abs_pow,abs_neg,abs_of_pos v.2.1]
  exact pow_le_pow_of_le_one v.2.1.le v.2.2.le h

end Dipolar.SideGap
