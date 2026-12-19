module

public import Dipolar.FieldAssembly
public import Dipolar.ReferenceReduction

/-!
# Uniform field tests above width thirty-one

The finite mesh has a positive reserve after transferring its estimates
to the physical Fourier coefficients. The cosine drop converts this
reserve to the near-field payment at every width.
-/

@[expose] public section
noncomputable section
open Set Real Dipolar.FieldTests Dipolar.ReferenceReduction Dipolar.PhysicalNode
open Dipolar.TailMoments (width)
open Dipolar.SecondPolynomial (X)

namespace Dipolar.FieldWidth

variable {h : ℕ}

theorem near (r : Certificate) (w : 32 ≤ h) (x : ℝ)
    (i : x ∈ Icc 0 (NodeComparison.third h)) (y : ℝ)
    (j : y ∈ Icc 0 (NodeComparison.first h)) :
    extra h * Diagonal.mid h ^ 3 * (X x*X y) ≤
      CornerRows.sum h x y (NodeWindow.radial x y) := by
  have u := interior w i j
  have e := margin w u (r _ _ _ u)
  rw [center_price,PriceTransfer.spare,Frequency.area,mul_pow,mul_pow] at e
  have f (t : ℝ) : 2*X t ≤ t^2 := by unfold X;linarith only [one_sub_sq_div_two_le_cos (x:=t)]
  have q := mul_le_mul (f x) (f y) (mul_nonneg (by norm_num)
    (SecondPolynomial.range y).1) (sq_nonneg _)
  have t := mul_le_mul_of_nonneg_left q (show 0 ≤ width h ^ 4 by positivity)
  rw [extra,ite_eq_right (not_lt.mpr w)]
  apply le_of_mul_le_mul_left _ (WidePowers.dim h)
  change width h * (1/250 * (width h)^3 * (X x*X y)) ≤ width h *
    (NodeComparison.gain h x y (NodeWindow.radial x y) - TriangleSymbol.P h (TriangleLift.split h) x y)
  linarith only [e,t]

theorem high (r : Certificate) (w : 32 ≤ h) :
    let x := NodeComparison.first h
    1/100 ≤ Diagonal.mid h * (NodeComparison.gain h x x (NodeWindow.radial x x) -
      8 * StripeContact.mass h) := by
  have u := vertex w
  have e := margin w u (r _ _ _ u)
  rw [high_price,PriceTransfer.spare,Frequency.area] at e
  have l : 9 ≤ (width h * NodeComparison.first h)^2 := by
    simpa [WindowProfile.lowX] using u.left
  exact le_trans (by nlinarith only [l]) e

theorem broad (r : Certificate) (w : 32 ≤ h) : Strong h :=
  ⟨near r w,(reduction r w).side,high r w⟩

end Dipolar.FieldWidth
