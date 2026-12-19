module
public import Lattice.CrossBalanceCore
@[expose] public section
noncomputable section
namespace Lattice.CrossBalance

open Real

def constant (C1 C2 C3 C4 T0 : ℝ) := C1+C2+(C3+C4)*max 1 T0

theorem constant_ge_first {C1 C2 C3 C4 T0 : ℝ}
    (h2 : 0 ≤ C2) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4) :
    C1 ≤ constant C1 C2 C3 C4 T0 := by
  unfold constant
  have hK : 0 ≤ max 1 T0 := zero_le_one.trans (le_max_left _ _)
  have h := mul_nonneg (add_nonneg h3 h4) hK
  linarith

theorem balance_independent {Q : ℝ → ℝ → ℝ} {B J ψ : ℝ → ℝ}
    {a b C1 C2 C3 C4 T0 : ℝ}
    (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4)
    (hQ : ∀ L ≥ 1, ∀ T > 0, |Q L T - (B T+J (L*T))| ≤ C1/L^(1/3:ℝ))
    (hQ0 : ∀ L ≥ 1, |Q L 0 - (a*log L+b)| ≤ C2/L^(1/3:ℝ))
    (hshift : ∀ L ≥ 1, ∀ T > 0, |Q L T - Q L 0| ≤ C3*L*T)
    (hψ : ∀ r > 0, |ψ r| ≤ C4*r)
    (hJ : ∀ r s : ℝ, 0 < r → 0 < s →
      J r-J s = a*log (r/s) - (ψ r-ψ s)) :
    ∀ L ≥ 1, ∀ T > 0, T ≤ T0 →
      |B T + J (L*T) - (a*log L+b-ψ (L*T))| ≤
        constant C1 C2 C3 C4 T0 * T^(1/4:ℝ) := by
  intro L hL T hT hT0
  change |mismatch B J ψ a b L T| ≤ _
  have hp : 0 < scale T := zero_lt_one.trans_le (scale_one T)
  rw [mismatch_const hJ (zero_lt_one.trans_le hL) hp hT]
  refine (mismatch_bound_at_scale hQ hQ0 hshift hψ (scale_one T) hT).trans ?_
  calc
    _ = (C1+C2)*(1/(scale T)^(1/3:ℝ)) + (C3+C4)*(scale T*T) := by ring
    _ ≤ (C1+C2)*T^(1/4:ℝ) + (C3+C4)*(max 1 T0*T^(1/4:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (scale_error hT) (add_nonneg h1 h2))
        (mul_le_mul_of_nonneg_left (scale_shift hT hT0) (add_nonneg h3 h4))
    _ = _ := by unfold constant; ring

theorem cold_independent {Q : ℝ → ℝ → ℝ} {B J ψ : ℝ → ℝ}
    {a b C1 C2 C3 C4 T0 : ℝ}
    (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4)
    (hQ : ∀ L ≥ 1, ∀ T > 0, |Q L T - (B T+J (L*T))| ≤ C1/L^(1/3:ℝ))
    (hQ0 : ∀ L ≥ 1, |Q L 0 - (a*log L+b)| ≤ C2/L^(1/3:ℝ))
    (hshift : ∀ L ≥ 1, ∀ T > 0, |Q L T - Q L 0| ≤ C3*L*T)
    (hψ : ∀ r > 0, |ψ r| ≤ C4*r)
    (hJ : ∀ r s : ℝ, 0 < r → 0 < s →
      J r-J s = a*log (r/s) - (ψ r-ψ s)) :
    ∀ L ≥ 1, ∀ T > 0, T ≤ T0 →
      |Q L T - (a*log L+b-ψ (L*T))| ≤
        constant C1 C2 C3 C4 T0 * (1/L^(1/3:ℝ) + T^(1/4:ℝ)) := by
  intro L hL T hT hT0
  have hp : 0 < L := zero_lt_one.trans_le hL
  have h := balance_independent h1 h2 h3 h4 hQ hQ0 hshift hψ hJ L hL T hT hT0
  have he : Q L T - (a*log L+b-ψ (L*T)) =
      (Q L T - (B T+J (L*T))) + (B T+J (L*T) - (a*log L+b-ψ (L*T))) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (hQ L hL T hT) h).trans ?_)
  rw [mul_add]
  apply add_le_add_left
  rw [← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (constant_ge_first (C1:=C1) (T0:=T0) h2 h3 h4)
    (Real.rpow_nonneg hp.le _)

theorem balance {Q : ℝ → ℝ → ℝ} {B J ψ : ℝ → ℝ} {a b C T0 : ℝ}
    (hC : 0 ≤ C)
    (hQ : ∀ L ≥ 1, ∀ T > 0, |Q L T - (B T+J (L*T))| ≤ C/L^(1/3:ℝ))
    (hQ0 : ∀ L ≥ 1, |Q L 0 - (a*log L+b)| ≤ C/L^(1/3:ℝ))
    (hshift : ∀ L ≥ 1, ∀ T > 0, |Q L T - Q L 0| ≤ C*L*T)
    (hψ : ∀ r > 0, |ψ r| ≤ C*r)
    (hJ : ∀ r s : ℝ, 0 < r → 0 < s →
      J r-J s = a*log (r/s) - (ψ r-ψ s)) :
    ∀ L ≥ 1, ∀ T > 0, T ≤ T0 →
      |B T + J (L*T) - (a*log L+b-ψ (L*T))| ≤
        (2*C*(1+max 1 T0))* T^(1/4:ℝ) := by
  have he : constant C C C C T0 = 2*C*(1+max 1 T0) := by unfold constant; ring
  rw [← he]
  exact balance_independent hC hC hC hC hQ hQ0 hshift hψ hJ

theorem cold {Q : ℝ → ℝ → ℝ} {B J ψ : ℝ → ℝ} {a b C T0 : ℝ}
    (hC : 0 ≤ C)
    (hQ : ∀ L ≥ 1, ∀ T > 0, |Q L T - (B T+J (L*T))| ≤ C/L^(1/3:ℝ))
    (hQ0 : ∀ L ≥ 1, |Q L 0 - (a*log L+b)| ≤ C/L^(1/3:ℝ))
    (hshift : ∀ L ≥ 1, ∀ T > 0, |Q L T - Q L 0| ≤ C*L*T)
    (hψ : ∀ r > 0, |ψ r| ≤ C*r)
    (hJ : ∀ r s : ℝ, 0 < r → 0 < s →
      J r-J s = a*log (r/s) - (ψ r-ψ s)) :
    ∀ L ≥ 1, ∀ T > 0, T ≤ T0 →
      |Q L T - (a*log L+b-ψ (L*T))| ≤
        (2*C*(1+max 1 T0)) * (1/L^(1/3:ℝ)+T^(1/4:ℝ)) := by
  have he : constant C C C C T0 = 2*C*(1+max 1 T0) := by unfold constant; ring
  rw [← he]
  exact cold_independent hC hC hC hC hQ hQ0 hshift hψ hJ

end Lattice.CrossBalance
