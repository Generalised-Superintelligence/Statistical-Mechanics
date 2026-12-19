module

public import Dipolar.ClosedReference

/-!
# Keeping the width dependence of the angular error terms
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WindowProfile Dipolar.Frequency Dipolar.OddMesh
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open Dipolar.JumpCurve Dipolar.OffsetMix
open Dipolar.WideEnclosure (A loc grid)
open Dipolar.WideProfile (B)
namespace Dipolar.HeatMargin

def mesh (l : ℝ) (q : Zone) :=
  (ProfileMesh.curvature q / 24 + ProfileMesh.edge q / 8) * (1/l^2 + 1/width 96^2)
def shift (l : ℝ) (q : Zone) :=
  (1001/500 / (10*l^2) + PriceControl.first q) +
    (101/100 / (10*l^2) + PriceControl.last q)
def margin (l : ℝ) (q : Zone) := target q - mesh l q - chargeError q - shift l q

variable {q : Zone} {x y l d s U V P Q m : ℝ} {h : ℕ}

theorem uniform (u : Inside q x y) (w : d ∈ Set.Icc (0:ℝ) (1/256))
    (p : 32 ≤ l) (t : l ≤ width h) :
    |mean h (value q x y d) - mean 96 (value q x y d)| ≤ mesh l q * area x y := by
  apply le_trans (MeshError.comparison (ProfileMesh.regular u w) (p.trans t)
    (k:=96) (by norm_num [width]))
  have a : 0 < l := by linarith
  have j : l^2 ≤ width h^2 := pow_le_pow_left₀ a.le t _
  have i := one_div_le_one_div_of_le (by positivity) j
  have g : 0 ≤ ProfileMesh.curvature q/24 + ProfileMesh.edge q/8 := by
    cases q <;> norm_num [ProfileMesh.curvature,ProfileMesh.edge]
  rw [show ProfileMesh.curvature q*area x y/24+ProfileMesh.edge q*area x y/8 =
    (ProfileMesh.curvature q/24+ProfileMesh.edge q/8)*area x y by ring,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left i _) g)
    (area_nn _ _)

theorem transfer (u : Inside q x y) (p : 32 ≤ l) (t : l ≤ width h) :
    (target q - mesh l q - chargeError q)*area x y ≤ test q x y h := by
  have r := ClosedReference.certified q x y u
  have k (d : ℝ) (e : d = 0 ∨ d = 1/256) :
      (target q - mesh l q)*area x y ≤ mean h (value q x y d) := by
    have j : d ∈ Set.Icc (0:ℝ) (1/256) := by rcases e with rfl|rfl <;> norm_num
    linarith only [r d e,(abs_le.mp (uniform u j p t)).1]
  have a := mul_le_mul_of_nonneg_left (k _ (.inl rfl)) (sub_nonneg.mpr (weight (p.trans t)).2)
  have b := mul_le_mul_of_nonneg_left (k _ (.inr rfl)) (weight (p.trans t)).1
  exact le_trans (by linarith only [a,b]) (average u (p.trans t))

theorem radial (p : 32 ≤ l) (a : l ≤ m) (e : (m*x)^2+(m*y)^2 ≤ 100) (n : ℕ) :
    |StripeContact.drop n (NodeWindow.radial x y) - drop (z (m*x) (m*y)) (n/m)| ≤
      (n/m)^2 / (10*l^2) * area (m*x) (m*y) := by
  have h : 0 < l := by linarith
  have r := h.trans_le a
  have q : l^2 ≤ m^2 := pow_le_pow_left₀ h.le a 2
  have j := FrequencyScale.mismatch (FrequencyScale.rescaled (p.trans a) e)
  rw [FrequencyScale.scale r.le,StripeContact.drop,EdgeSeries.cosine,drop,
    show m*z x y*(n/m)=n*z x y by field_simp]
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply le_trans (Frequency.lipschitz _ _)
  rw [mul_pow,mul_pow,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left j (sq_nonneg _)) (by norm_num))
  rw [area,area]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right q
    (show 0 ≤ (n:ℝ)^2*(x^2*y^2) by positivity),q]

theorem perturb {u v f g c e w : ℝ}
    (a : |u| * w ≤ c) (b : |f-g| ≤ w/(10*l^2)*area x y)
    (z : |(u-v)*g| ≤ e*area x y) :
    v*g-u*f ≤ (c/(10*l^2)+e)*area x y := by
  have t := (abs_le.mp (times (le_refl |u|) b)).1
  have j := (abs_le.mp z).1
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t,j,mul_le_mul_of_nonneg_right a
    (mul_nonneg (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 10*l^2)) (area_nn x y))]

theorem paired (u : Inside q x y) (p : 0 < s) (t : s < 1)
    (a' : a s d ∈ Set.Icc (0:ℝ) 1) (b' : b s d ∈ Set.Icc (0:ℝ) 1)
    (v : s^2 * |U-A s| ≤ 1/625) (w : |V-B s| ≤ 41/100000*s)
    (e : |P-gap x y s| ≤ s^2/(10*l^2)*area x y)
    (f : |Q-gap x y (n s)| ≤ (n s)^2/(10*l^2)*area x y) :
    value q x y d s - shift l q*area x y ≤ U*P + V*(Q-fee q x y s d) := by
  have j := perturb (PriceTransfer.short_size p t v) e (PriceControl.short u p.le t.le v)
  have z : |(Q-fee q x y s d) - (gap x y (n s)-fee q x y s d)| ≤
      (n s)^2/(10*l^2)*area x y := by rw [sub_sub_sub_cancel_right];exact f
  have k := perturb (PriceTransfer.long_size p.le t w) z
    (PriceControl.long u ⟨p.le,t.le⟩ a' b' w)
  unfold value price shift
  linarith only [j,k]

end Dipolar.HeatMargin
