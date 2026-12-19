module

public import Continuum.TwoScaleLimit

/-!
# Choosing the mesoscopic length and retaining a power remainder
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
open Continuum.TangentBound (rate)
namespace Continuum.BalanceLimit

variable {f g h : ℝ → ℝ} {r s η K q C L : ℝ} {d : ℕ}

variable {p c : ℝ}

theorem choose_length (u : 0 < η) (v : 0 < q) (d : ℕ) :
    ∃ p ∈ Ioo (0:ℝ) 1, p*(q+2*d+η) = q := by
  have h : 0 < q+2*d+η := by positivity
  refine ⟨q/(q+2*d+η),⟨by positivity,?_⟩,div_mul_cancel₀ _ h.ne'⟩
  rw [div_lt_iff₀ h]
  linarith [(Nat.cast_nonneg (α:=ℝ) d)]

theorem shift (l : 0 < L) (p : ℝ) : L^p/L = L^(-(1-p)) := by
  rw [neg_sub,Real.rpow_sub l,Real.rpow_one]

theorem match_rate (a : p*(q+2*d+η) = q) (l : 0 < L) :
    rate d (L^p) (L^p/L) q = L^(-(p*η)) := by
  unfold rate
  rw [shift l,← Real.rpow_mul l.le,← Real.rpow_mul_natCast l.le,
    ← Real.rpow_mul_natCast l.le,← Real.rpow_add l]
  congr 1
  push_cast
  linarith

theorem ratio (j : p < 1) : Tendsto (fun L : ℝ => L^p/L) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · apply (tendsto_rpow_neg_atTop (sub_pos.mpr j)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L l using (shift l p).symm
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L l
  exact div_pos (Real.rpow_pos_of_pos l p) l

theorem transfer (a : TwoScaleLimit.Approx f g d η K q C)
    (m : ∀ r : ℝ, 1 ≤ r → |g r-c| ≤ K*r^(-η)) (b : p ∈ Ioo (0:ℝ) 1)
    (e : p*(q+2*d+η) = q) :
    ∀ᶠ L : ℝ in atTop, |f L - c| ≤ (2*K+C)*L^(-(p*η)) := by
  filter_upwards [(ratio b.2).eventually a,eventually_ge_atTop (1:ℝ)] with L h j
  have l := zero_lt_one.trans_le j
  have k := Real.one_le_rpow j b.1.le
  have w := h _ k
  have r := zero_lt_one.trans_le k
  rw [show L^p/(L^p/L) = L by field_simp,match_rate e l] at w
  refine (abs_sub_le _ (g (L^p)) _).trans ((add_le_add w (m _ k)).trans_eq ?_)
  rw [← Real.rpow_mul l.le,mul_neg]
  ring

theorem expansion (u : 0 < η) (v : 0 < q) (a : TwoScaleLimit.Approx f g d η K q C) :
    ∃ c ε : ℝ, 0 < ε ∧ Tendsto g atTop (𝓝 c) ∧
      (∀ r : ℝ, 1 ≤ r → |g r - c| ≤ K*r^(-η)) ∧
      ∀ᶠ L : ℝ in atTop, |f L - c| ≤ (2*K+C)*L^(-ε) := by
  obtain ⟨c,j,m⟩ := TwoScaleLimit.flat_limit u v a
  obtain ⟨p,h,e⟩ := choose_length u v d
  exact ⟨c,p*η,mul_pos h.1 u,j,m,transfer a m h e⟩

end Continuum.BalanceLimit
