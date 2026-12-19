module

public import Dipolar.TaylorPrice

/-!
# The remaining margin on the reference mesh
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WindowProfile Dipolar.JumpCurve Dipolar.SeriesTail
open Dipolar.Frequency Dipolar.OddMesh Dipolar.TaylorPrice
open Dipolar.WideEnclosure (A grid)
open Dipolar.WideProfile (B)
open Dipolar.TailMoments (width)
open Dipolar.MixedTaylor (joint)
open Dipolar.ReferenceCode (want)

namespace Dipolar.TaylorMesh

def part (q : Zone) (x y d s : ℝ) :=
  A s*MixedTaylor.radial x y s + B s*MixedTaylor.radial x y (n s) - B s*feeT q x y s d

def lower (q : Zone) (x y : ℝ) := (want q:ℝ)/100000*area x y
def Sufficient (q : Zone) (x y d : ℝ) :=
  width 96 * lower q x y ≤ sample 96 (part q x y d)

variable {q : Zone} {x y s d : ℝ}

theorem size (p : 0 < s) (r : s < 1) : |A s| * s^2 ≤ 3 ∧ |B s| ≤ 2 := by
  have k := PriceTransfer.short_size p r (U:=A s) (by simp)
  obtain ⟨_,_,l,t⟩ := ProfileBounds.size p.le r
  rw [abs_of_nonneg l]
  exact ⟨by linarith only [k],by linarith only [t,r]⟩

theorem bound (u : Inside q x y) (p : 0 < s) (r : s < 1)
    (e : d ∈ Set.Icc (0:ℝ) (1/256)) :
    |value q x y d s-part q x y d s| ≤ 50*eps*area x y := by
  obtain ⟨v,w⟩ := size p r
  have g : s^2 ≤ 4 := by nlinarith only [p,r]
  have h := (node ⟨p.le,r.le⟩ e).2.2
  have a := times (le_refl |A s|) (joint g u.limit)
  have b := times w (joint h u.limit)
  have c := times w (error u ⟨p.le,r.le⟩ e)
  rw [value,part,price,sub_sub_sub_comm,add_sub_add_comm,← mul_sub,← mul_sub,← mul_sub]
  refine (minus (plus a b) c).trans ?_
  have z := mul_nonneg ep (area_nn x y)
  linarith only [mul_le_mul_of_nonneg_right v z,mul_le_mul_of_nonneg_right h z,z]

theorem margin (q : Zone) :
    OffsetMix.target q + 50*eps ≤ (want q:ℝ)/100000 := by
  cases q <;> norm_num [want,eps,OffsetMix.target]

theorem reference (u : Inside q x y) (e : d ∈ Set.Icc (0:ℝ) (1/256))
    (v : Sufficient q x y d) :
    OffsetMix.target q*area x y ≤ mean 96 (value q x y d) := by
  have point (i : ℕ) (p : i ∈ range 96) :
      part q x y d (site 96 i)-value q x y d (site 96 i) ≤ 50*eps*area x y := by
    obtain ⟨a,b⟩ := grid (Nat.succ_pos i) (mem_range.mp p)
    have g := (abs_le.mp (bound u a b e)).1
    exact sub_le_iff_le_add'.mpr (by unfold site;rw [Nat.succ_eq_add_one] at g;linarith only [g])
  have h := sum_le_sum point
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  rw [mean,le_div_iff₀ (WidePowers.dim _)]
  unfold Sufficient lower at v
  unfold sample width at *
  push_cast at *
  have a := mul_le_mul_of_nonneg_right (margin q) (area_nn x y)
  linarith only [a,h,v,mul_nonneg ep (area_nn x y)]

end Dipolar.TaylorMesh
