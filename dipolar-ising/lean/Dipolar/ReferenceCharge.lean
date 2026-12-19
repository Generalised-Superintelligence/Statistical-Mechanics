module

public import Dipolar.ReferenceRadial

/-!
# Reading the cost of each leg of the split jump
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Packed Dipolar.ReferenceCode Dipolar.ReferenceSeries
open Dipolar.OddMesh Dipolar.WindowProfile Dipolar.ReferenceUnits
open Dipolar.WideProfile (B)
open Dipolar.TaylorPrice (feeT)

namespace Dipolar.ReferenceCharge

def cost (q : Zone) (x y : ℝ) (r : ℕ) (s : ℝ) := B s*feeT q x y s (r/256)

variable {k m i r : ℕ} {u v x y U V : ℝ} {dx dy p q : Code}

theorem triangle_term (a : 0 ≤ u) (b : 0 ≤ v) (e : Gives k m u v dx U)
    (f : Gives k m u v dy V) (g : Gives k m u v p (U*x^2)) (h : Gives k m u v q (V*y^2))
    (t : i ∈ range 96) (z : r ≤ 1) :
    Gives k m u v (triangle r dx dy p q i)
      ((unit:ℝ)*(U^32*ReferenceUnits.norm 32)*(V^16*ReferenceUnits.norm 16)*
        cost .near x y r (site 96 i)) := by
  have X {a₀ : ℕ} {s : ℝ} (w : (a₀:ℝ) = M*s) := projection w (by decide : 0 < 32) e g
  have Y {a₀ : ℕ} {s : ℝ} (w : (a₀:ℝ) = M*s) := projection w (by decide : 0 < 16) f h
  have w := (ReferenceMoments.upper a b i).mul
    ((((X (ReferenceUnits.left t z)).mul (Y (reflected t))).add
      ((X (reflected t)).mul (Y (ReferenceUnits.left t z)))).add
      ((X (ReferenceUnits.right t r)).mul (Y (ReferenceUnits.right t r))))
  simp only [triangle,cost,feeT]
  convert w using 1
  ring

theorem side_term (a : 0 ≤ u) (b : 0 ≤ v) (f : Gives k m u v dy V)
    (h : Gives k m u v q (V*y^2)) (t : i ∈ range 96) (z : r ≤ 1) (x : ℝ) :
    Gives k m u v (side r dy q i)
      ((unit:ℝ)*(V^16*ReferenceUnits.norm 16)/2*cost .side x y r (site 96 i)) := by
  have Y {a₀ : ℕ} {s : ℝ} (w : (a₀:ℝ) = M*s) := projection w (by decide : 0 < 16) f h
  have w := (ReferenceMoments.upper a b i).mul
    (((Y (ReferenceUnits.left t z)).add (Y (reflected t))).add (Y (ReferenceUnits.right t r)))
  simp only [side,cost,feeT]
  convert w using 1
  ring

theorem sum_code {c : ℕ → Code} {W : ℝ} {F : ℝ → ℝ}
    (h : ∀ i ∈ range 96, Gives k m u v (c i) (W * F (site 96 i))) :
    Gives k m u v (accum c 96) (W * sample 96 F) := by
  rw [sample,mul_sum]
  exact accumulate h

theorem first_scale :
    (↑(Nat.factorial 96 / (Nat.factorial 64*Nat.factorial 32):ℕ):ℝ) *
      ReferenceUnits.norm 32 * ReferenceUnits.norm 16 = (common:ℝ) := by
  unfold ReferenceUnits.norm common
  rw [Nat.cast_mul,Nat.cast_pow]
  have e : (↑(Nat.factorial 96 / (Nat.factorial 64*Nat.factorial 32):ℕ):ℝ) *
      (Nat.factorial 64:ℝ) * (Nat.factorial 32:ℝ) = (Nat.factorial 96:ℝ) := by
    exact_mod_cast (by decide +kernel :
      (Nat.factorial 96 / (Nat.factorial 64*Nat.factorial 32)) *
        Nat.factorial 64 * Nat.factorial 32 = Nat.factorial 96)
  rw [← e,show 2*32=64 by rfl,show 2*16=32 by rfl]
  ring

theorem side_scale :
    (↑(2*(Nat.factorial 96 / Nat.factorial 32) * M^64:ℕ):ℝ) *
      ReferenceUnits.norm 16 = 2 * (common:ℝ) := by
  unfold ReferenceUnits.norm common
  have e : (↑(Nat.factorial 96 / Nat.factorial 32:ℕ):ℝ) *
      (Nat.factorial 32:ℝ) = (Nat.factorial 96:ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by decide : 32 ≤ 96)))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,← e,
    show 2*16=32 by rfl]
  ring

theorem charge (a : 0 ≤ u) (b : 0 ≤ v) (e : Gives k m u v dx U)
    (f : Gives k m u v dy V) (g : Gives k m u v p (U*x^2)) (h : Gives k m u v q (V*y^2))
    (z : r ≤ 1) (w : Zone) :
    Gives k m u v (bill w r dx dy p q)
      ((U*V)^34 * ReferenceRadial.size * sample 96 (cost w x y r)) := by
  cases w with
  | near =>
    have j := sum_code (fun _ t => triangle_term a b e f g h t z)
    have d := (constant (Nat.factorial 96 / (Nat.factorial 64*Nat.factorial 32))).mul
      (((e.pow 2).mul (f.pow 18)).mul j)
    rw [bill,ReferenceRadial.size,← first_scale]
    convert d using 1
    ring
  | side =>
    have j := sum_code (fun _ t => side_term a b f h t z x)
    have d := (constant (2*(Nat.factorial 96 / Nat.factorial 32) * M^64)).mul
      (((e.pow 34).mul (f.pow 18)).mul j)
    rw [bill,ReferenceRadial.size,show (common:ℝ) = _ from
      (show (common:ℝ) = (↑(2*(Nat.factorial 96 / Nat.factorial 32)*M^64:ℕ):ℝ) *
        ReferenceUnits.norm 16 / 2 by linarith only [side_scale])]
    convert d using 1
    ring
  | high =>
    have j : Gives k m u v (accum hi 96) ((unit:ℝ)/8 * sample 96 (cost .high x y r)) := by
      apply sum_code
      intro i _
      convert ReferenceMoments.upper a b i using 1
      rw [cost,feeT]
      ring
    have d := (constant (8*common)).mul (((e.mul f).pow 34).mul j)
    rw [bill,ReferenceRadial.size]
    convert d using 1
    push_cast
    ring

end Dipolar.ReferenceCharge
