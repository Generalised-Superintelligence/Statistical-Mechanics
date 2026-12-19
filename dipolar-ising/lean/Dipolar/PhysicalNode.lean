module

public import Dipolar.JumpPair

/-!
# From the exact cosine differences to the rescaled profiles

The first two short weights were decreased in the approximation.
Their respective contributions vanish and have the correct sign,
so the same comparison holds for the original physical weights.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WindowProfile Dipolar.JumpPair Dipolar.OddMesh
open Dipolar.HermiteWeights Dipolar.StripeContact Dipolar.WideControl
open Dipolar.WideEnclosure (loc grid)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open Dipolar.NodeWindow (radial)
open Dipolar.SecondPolynomial (X)

namespace Dipolar.PhysicalNode

def term (x y : ℝ) (i : ℕ) := drop i x + drop i y - drop i (radial x y)

def due (q : Zone) (h : ℕ) (x y : ℝ) (j : ℕ) :=
  let u := TriangleLift.split h j
  let v := TriangleLift.small (TriangleLift.split h) j
  match q with
  | .near => TriangleSymbol.price v u x y
  | .side => 2*(drop v y + drop u y + drop j y)
  | .high => 8

def cost (q : Zone) (h : ℕ) (x y : ℝ) := ∑ i ∈ long h, H h i * due q h x y i

def total (q : Zone) (h : ℕ) (x y : ℝ) (i : ℕ) :=
  H h (i+1)*term x y (i+1) + H h (mate h i)*(term x y (mate h i) - due q h x y (mate h i))

variable {h i : ℕ} {x y : ℝ} {q : Zone}

theorem scale (h j : ℕ) (x : ℝ) : Frequency.drop (width h*x) (loc h j) = drop j x := by
  have p := dim h
  unfold Frequency.drop drop EdgeSeries.cosine loc
  rw [show width h*x*((j:ℝ)/width h) = j*x by field_simp]

theorem actual (e : i ∈ range h) (q : Zone) (x y : ℝ) :
    fee q (width h*x) (width h*y) (site h i) (rounding h i) = due q h x y (mate h i) := by
  cases q <;> simp only [fee,← shorter e,← longer e,← opposite e,scale,due,
    TriangleSymbol.price,JumpPair.join (location e)]

theorem drift (u : Inside q (width h*x) (width h*y)) (t : 32 ≤ width h) (j : ℕ) :
    |term x y j - Frequency.gap (width h*x) (width h*y) (loc h j)| ≤
    (loc h j)^2/10240 * Frequency.area (width h*x) (width h*y) := by
  have z := FrequencyScale.drift t u.limit j
  rw [term,Frequency.gap,scale,scale,sub_sub_sub_cancel_left,abs_sub_comm]
  exact z

theorem recovery (p : x^2+y^2 ≤ 1/10) (h i : ℕ) :
    saved h (i+1)*term x y (i+1) ≤ H h (i+1)*term x y (i+1) := by
  unfold saved
  split
  next v =>
    apply mul_le_mul_of_nonneg_right (sub_nonneg.mp (WideEnclosure.satellite h (Nat.succ_pos i)).1)
    have a := (FrequencyScale.bounds p).2.2
    rcases show i+1 = 1 ∨ i+1 = 2 by omega with t|t
    · rw [t,term,SecondPolynomial.first,SecondPolynomial.first,SecondPolynomial.first,a,sub_self]
    · rw [t,term,SecondPolynomial.second,SecondPolynomial.second,SecondPolynomial.second,a]
      unfold SecondPolynomial.D₂
      linarith only [mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1]
  · exact le_rfl

theorem control (w : 32 ≤ h) (t : 32 ≤ width h)
    (u : Inside q (width h*x) (width h*y)) (e : i ∈ range h) :
    value q (width h*x) (width h*y) (rounding h i) (site h i) -
      (OffsetMix.reserve q - PriceTransfer.spare q)*Frequency.area (width h*x) (width h*y) ≤
      width h^2 * total q h x y i := by
  have a := Nat.succ_pos i
  have v : i+1 ≤ h := mem_range.mp e
  obtain ⟨l,r⟩ := grid a v
  obtain ⟨f,g⟩ := legal_positions e
  have d := drift u t (mate h i)
  rw [opposite e] at d
  have b := PriceTransfer.paired u l r f g (short_error (by omega : 20 ≤ h) a v)
    (long_error (by omega : 20 ≤ h) a v) (drift u t (i+1)) d
  change _ ≤ _ + width h^2 * H h (mate h i) * (_ - fee _ _ _ (site h i) _) at b
  rw [actual e] at b
  refine b.trans ?_
  rw [total,mul_add,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (recovery (FrequencyScale.rescaled t u.limit) h i) (sq_nonneg _)) le_rfl

theorem identity (h : ℕ) (q : Zone) (x y : ℝ) :
    ∑ i ∈ range h, total q h x y i = NodeComparison.gain h x y (radial x y) - cost q h x y := by
  have e : NodeComparison.gain h x y (radial x y) =
      ∑ j ∈ HermiteWeights.all h, H h j * term x y j := by
    unfold NodeComparison.gain polynomial term
    simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [e,HermiteWeights.split,short_sum,long_sum,cost,long_sum]
  unfold total
  simp_rw [mul_sub,sum_add_distrib,sum_sub_distrib]
  ring

theorem margin (w : 32 ≤ h) (u : Inside q (width h*x) (width h*y))
    (z : OffsetMix.Reference q (width h*x) (width h*y)) :
    PriceTransfer.spare q * Frequency.area (width h*x) (width h*y) ≤
      width h * (NodeComparison.gain h x y (radial x y) - cost q h x y) := by
  have a : (h:ℝ) ≥ 32 := by exact_mod_cast w
  have t : 32 ≤ width h := by unfold width;linarith
  have j := OffsetMix.transfer u t z
  rw [test,le_div_iff₀ (dim h)] at j
  have c := sum_le_sum (s:=range h) (fun _ e => control w t u e)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,identity] at c
  have p : 0 ≤ OffsetMix.reserve q - PriceTransfer.spare q := by
    cases q <;> norm_num [OffsetMix.reserve,PriceTransfer.spare]
  have k := mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ width h by unfold width;linarith)
    (mul_nonneg p (Frequency.area_nn (width h*x) (width h*y)))
  apply le_of_mul_le_mul_left _ (dim h)
  linarith only [k,j,c]

theorem estimate (w : 32 ≤ h) (u : Inside q (width h*x) (width h*y))
    (z : OffsetMix.Reference q (width h*x) (width h*y)) :
    cost q h x y ≤ NodeComparison.gain h x y (radial x y) := by
  have p : 0 ≤ PriceTransfer.spare q := by cases q <;> norm_num [PriceTransfer.spare]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg p (Frequency.area_nn _ _)).trans (margin w u z)) (dim h))

theorem center_price (h : ℕ) (x y : ℝ) :
    cost .near h x y = TriangleSymbol.P h (TriangleLift.split h) x y := rfl

theorem side_price (h : ℕ) (x y : ℝ) :
    cost .side h x y = TriangleCap.axis h (TriangleLift.split h) y := by
  rw [cost,TriangleCap.axis,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [due]
  ring

theorem high_price (h : ℕ) (x y : ℝ) : cost .high h x y = 8 * mass h := by
  rw [cost,mass,mul_sum]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

end Dipolar.PhysicalNode
