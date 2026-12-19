module

public import Dipolar.TriangleCap
public import Dipolar.CornerChart

/-!
# Truncation at zeros of the axial remainder

The mixed Jacobi difference is monotone in either cosine drop. At a
contact frequency the axial remainder vanishes. We may therefore clip
either coordinate at a contact frequency, provided we still pay for
the *original* triangle. The payment can be chosen after clipping.
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.StripeContact Dipolar.TriangleLift Dipolar.TriangleSymbol
open Dipolar.HermiteEdge
open Dipolar.SecondPolynomial (X)
open Dipolar.CornerChart (same)

namespace Dipolar.NodeComparison

def first (h : ℕ) : ℝ := π / (h+1)
def third (h : ℕ) : ℝ := 3*π / (h+1)
def gain (h : ℕ) (x y z : ℝ) := polynomial h x + polynomial h y - polynomial h z
def rate (h : ℕ) : ℝ := (X (first h))^2/80

variable {h : ℕ} {x y u v z : ℝ}

theorem zeros (h : ℕ) : R h (first h) = 0 ∧ R h (third h) = 0 := by
  have t : (h:ℝ)+1 ≠ 0 := by positivity
  have e : cos (3*π) = -1 := by rw [show 3*π = π+2*π by ring,cos_add_two_pi,cos_pi]
  constructor <;> apply contact
  · simp [nodes,EdgeSeries.cosine,first,mul_div_cancel₀ _ t]
  · simp [nodes,EdgeSeries.cosine,third,mul_div_cancel₀ _ t,e]

theorem increasing (i : 0 ≤ u) (j : u ≤ x) (k : x ≤ π) : X u ≤ X x :=
  sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi i k j) 1

theorem location (w : 2 ≤ h) :
    0 < first h ∧ first h ≤ third h ∧ third h ≤ π := by
  have p : (2:ℝ) ≤ h := by exact_mod_cast w
  have q : 0 < (h:ℝ)+1 := by positivity
  unfold first third
  refine ⟨by positivity,div_le_div_of_nonneg_right (by linarith [pi_pos]) q.le,
    (div_le_iff₀ q).mpr ?_⟩
  nlinarith only [pi_pos,p]

theorem positive (w : 2 ≤ h) : 0 < rate h := by
  obtain ⟨a,b,c⟩ := location w
  have t := strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    ⟨a.le,b.trans c⟩ a
  rw [cos_zero] at t
  have r : 0 < X (first h) := sub_pos.mpr t
  unfold rate
  positivity

theorem clip (w : 1 ≤ h) (i : X u ≤ X x) (j : X v ≤ X y)
    (r : R h u ≤ R h x) (s : R h v ≤ R h y)
    (e : X z = X u + X v) (c : P h (TriangleLift.split h) x y ≤ gain h u v z) :
    (1/5 : ℝ) * (X u * X v) ≤ Z h (TriangleLift.split h) x y := by
  have a := CornerCore.identity w u v z
  have b := CornerCore.near e
  have f := mul_nonneg (SecondPolynomial.range u).1 (SecondPolynomial.range v).1
  norm_num [CornerCore.angular,EdgeIntervals.unit] at b
  unfold Z CornerRows.sum at a
  unfold Z
  unfold gain at c
  linarith only [a,b,c,f,StripeContact.positive w z,MixedOrder.both i j,r,s]

theorem pay (h : ℕ) (i : X (first h) * X x ≤ 2 * X u)
    (j : X (first h) * X y ≤ 2 * X v)
    (c : (1/5 : ℝ) * (X u * X v) ≤ Z h (TriangleLift.split h) x y) :
    4 * rate h * (X x * X y) ≤ Z h (TriangleLift.split h) x y := by
  have p := mul_le_mul i j (mul_nonneg (SecondPolynomial.range _).1 (SecondPolynomial.range _).1)
    (mul_nonneg (by norm_num) (SecondPolynomial.range _).1)
  unfold rate
  linarith only [p,c]

theorem uncut (h : ℕ) (x : ℝ) : X (first h) * X x ≤ 2 * X x :=
  mul_le_mul_of_nonneg_right (SecondPolynomial.range _).2 (SecondPolynomial.range _).1

theorem cut (i : X (first h) ≤ X u) (x : ℝ) : X (first h) * X x ≤ 2 * X u := by
  linarith only [i,mul_le_mul_of_nonneg_left (SecondPolynomial.range x).2
    (SecondPolynomial.range (first h)).1]

theorem canonical {x' y' : ℝ} (i : X x = X x') (j : X y = X y') :
    Z h (TriangleLift.split h) x y = Z h (TriangleLift.split h) x' y' := by
  have a : mixed x y = mixed x' y' :=
    le_antisymm (MixedOrder.both i.le j.le) (MixedOrder.both i.ge j.ge)
  have b {t t' : ℝ} (l : X t = X t') : R h t = R h t' := by
    simp only [R,EdgeMean.mean,EdgeMean.weighted,HermiteEdge.rest,HermiteEdge.nodes,same l,
      show cos t = cos t' by unfold X at l;linarith]
  simp only [Z,b i,b j,a,P,TriangleSymbol.price,drop,same i,same j]

end Dipolar.NodeComparison
