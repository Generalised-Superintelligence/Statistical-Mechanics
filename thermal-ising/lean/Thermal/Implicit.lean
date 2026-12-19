module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-!
# Differentiating a cutoff root inside a moving strip

A mean-value point between the old and new roots controls both
continuity and the derivative. We need partial derivatives only on the
segments actually traversed by the roots. Global uniqueness of roots
outside the strip plays no role.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Thermal.Implicit

private theorem segment_lt {f g : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hyp : ∀ x ∈ Icc a b, HasDerivAt f (g x) x ∧ c ≤ g x) :
    ∃ w ∈ Icc a b, c ≤ g w ∧ g w * (b-a) = f b - f a := by
  have cont : ContinuousOn f (Icc a b) := fun x hx =>
    (hyp x hx).1.continuousAt.continuousWithinAt
  obtain ⟨w,hw,eq⟩ := exists_hasDerivAt_eq_slope f g hab cont (fun x hx =>
    (hyp x (Ioo_subset_Icc_self hx)).1)
  have hi := Ioo_subset_Icc_self hw
  exact ⟨w,hi,(hyp _ hi).2,(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp eq⟩

theorem segment {f g : ℝ → ℝ} {a b c : ℝ}
    (hyp : ∀ x ∈ uIcc a b, HasDerivAt f (g x) x ∧ c ≤ g x) :
    ∃ w ∈ uIcc a b, c ≤ g w ∧ g w * (b-a) = f b - f a := by
  rcases lt_trichotomy a b with lt|eq|gt
  · rw [uIcc_of_le lt.le] at *
    exact segment_lt lt hyp
  · subst b
    exact ⟨a,left_mem_uIcc,(hyp _ left_mem_uIcc).2,by simp⟩
  · rw [uIcc_of_ge gt.le] at *
    obtain ⟨w,hw,cw,eq⟩ := segment_lt gt hyp
    exact ⟨w,hw,cw,by linarith only [eq]⟩

variable {P A D : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {β c : ℝ}

/-- A is the partial derivative at fixed displacement. D is the
partial derivative in displacement at fixed inverse temperature. -/
structure LocalData (P A D : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (β c : ℝ) : Prop where
  pos : 0 < c
  root : ∀ᶠ b in 𝓝 β, P b (z b) = 0
  horizontal : HasDerivAt (fun b => P b (z β)) (A β (z β)) β
  vertical : ∀ᶠ b in 𝓝 β, ∀ w ∈ uIcc (z β) (z b), HasDerivAt (P b) (D b w) w ∧ c ≤ D b w
  continuous : ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (β,z β)

theorem intermediate (h : LocalData P A D z β c) :
    ∃ w : ℝ → ℝ, ∀ᶠ b in 𝓝 β, w b ∈ uIcc (z β) (z b) ∧ c ≤ D b (w b) ∧
      D b (w b) * (z b - z β) = -P b (z β) := by
  classical
  let R (b v : ℝ) := v ∈ uIcc (z β) (z b) ∧ c ≤ D b v ∧ D b v * (z b - z β) = -P b (z β)
  let w (b : ℝ) := if hw : ∃ v, R b v then hw.choose else 0
  refine ⟨w,?_⟩
  filter_upwards [h.root,h.vertical] with b hb hd
  obtain ⟨v,mem,low,eq⟩ := segment hd
  have hw : ∃ v, R b v := ⟨v,mem,low,by rw [eq,hb,zero_sub]⟩
  change R b (w b)
  unfold w
  rw [dite_eq_left hw]
  exact hw.choose_spec

theorem root_continuous (h : LocalData P A D z β c) : ContinuousAt z β := by
  obtain ⟨w,hw⟩ := intermediate h
  have zero : Tendsto (fun b => |P b (z β)| / c) (𝓝 β) (𝓝 0) := by
    have t := h.horizontal.continuousAt.tendsto.abs.div_const c
    simpa only [h.root.self_of_nhds,abs_zero,zero_div] using t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ zero
  filter_upwards [hw] with b hb
  rw [Real.norm_eq_abs,le_div_iff₀ h.pos,mul_comm]
  calc
    _ ≤ D b (w b) * |z b - z β| := mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _)
    _ = |P b (z β)| := by
      simpa only [abs_mul,abs_of_pos (h.pos.trans_le hb.2.1),abs_neg] using congrArg abs hb.2.2

theorem implicit_derivative (h : LocalData P A D z β c) :
    HasDerivAt z (-A β (z β) / D β (z β)) β := by
  obtain ⟨w,hw⟩ := intermediate h
  have tz := (root_continuous h).tendsto
  have tw : Tendsto w (𝓝 β) (𝓝 (z β)) := by
    have h₀ : Tendsto (fun _ : ℝ => z β) (𝓝 β) (𝓝 (z β)) := tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using h₀.min tz) (by simpa using h₀.max tz)
      (hw.mono fun _ hh => hh.1.1) (hw.mono fun _ hh => hh.1.2)
  have td : Tendsto (fun b => D b (w b)) (𝓝 β) (𝓝 (D β (z β))) :=
    h.continuous.tendsto.comp (tendsto_id.prodMk_nhds tw)
  have dn := (h.pos.trans_le (h.vertical.self_of_nhds _ left_mem_uIcc).2).ne'
  rw [hasDerivAt_iff_tendsto_slope]
  refine (((hasDerivAt_iff_tendsto_slope.mp h.horizontal).neg.div
    (td.mono_left nhdsWithin_le_nhds) dn).congr' ?_)
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds] with b hb
  simp only [Pi.div_apply,slope_def_field,h.root.self_of_nhds,sub_zero]
  have ne := (h.pos.trans_le hb.2.1).ne'
  rw [← neg_div,div_right_comm,← hb.2.2,mul_div_cancel_left₀ _ ne]

theorem of_open_strip {l r : ℝ → ℝ}
    (pc : 0 < c) (root : ∀ᶠ b in 𝓝 β, P b (z b) = 0)
    (lo : ContinuousAt l β) (hi : ContinuousAt r β)
    (inside : ∀ᶠ b in 𝓝 β, z b ∈ Ioo (l b) (r b))
    (partialB : HasDerivAt (fun b => P b (z β)) (A β (z β)) β)
    (partialZ : ∀ᶠ b in 𝓝 β, ∀ w ∈ Ioo (l b) (r b), HasDerivAt (P b) (D b w) w ∧ c ≤ D b w)
    (dc : ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (β,z β)) :
    LocalData P A D z β c := by
  refine ⟨pc,root,partialB,?_,dc⟩
  have mem := inside.self_of_nhds
  filter_upwards [inside,lo.eventually (Iio_mem_nhds mem.1),
    hi.eventually (Ioi_mem_nhds mem.2),partialZ] with b hb bl bh hd
  intro w hw
  apply hd
  exact (Icc_subset_Ioo (lt_min bl hb.1) (max_lt bh hb.2)) hw

/-- Change in the implicit derivative from a change in the two partials.
Only the older numerator needs an absolute bound. -/
theorem quotient_change {x y p q u : ℝ} (hp : 1/2 ≤ p) (hq : 1/2 ≤ q)
    (hx : |x| ≤ 1) (num : |y-x| ≤ u) (den : |q-p| ≤ u) :
    |(-y/q) - (-x/p)| ≤ 6*u := by
  have pp : 0 < p := by linarith
  have qq : 0 < q := by linarith
  have up : 0 ≤ u := (abs_nonneg _).trans num
  have a : |(x-y)/q| ≤ 2*u := by
    rw [abs_div,abs_of_pos qq,abs_sub_comm x y,div_le_iff₀ qq]
    nlinarith
  have b : |x*(q-p)/(p*q)| ≤ 4*u := by
    rw [abs_div,abs_of_pos (mul_pos pp qq),abs_mul,div_le_iff₀ (mul_pos pp qq)]
    have B : (1:ℝ)/4 ≤ p*q := by nlinarith
    refine (mul_le_mul hx den (abs_nonneg _) zero_le_one).trans ?_
    nlinarith
  rw [show -y/q - -x/p = (x-y)/q + x*(q-p)/(p*q) by field_simp; ring]
  exact (abs_add_le _ _).trans (by linarith only [a,b])

end Thermal.Implicit
