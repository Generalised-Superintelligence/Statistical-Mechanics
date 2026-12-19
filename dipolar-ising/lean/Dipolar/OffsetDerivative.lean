module

public import Dipolar.ProfileMesh

/-!
# First variation in the integer rounding offset

For the mean-zero part of the rounding pattern only the size of this
derivative and its Lipschitz constant in s enter the summation by parts.
-/

@[expose] public section
noncomputable section
open Set Dipolar.JumpCurve Dipolar.Frequency Dipolar.WindowProfile
open Dipolar.BillCurve Dipolar.Majorants
open Dipolar.WideProfile (B)

namespace Dipolar.OffsetDerivative

def early (x : ℝ) := JumpCurve.tangent x (-3/4) (fun t => a t 0)
def late (x : ℝ) := JumpCurve.tangent x (-1/4) (fun t => b t 0)
def rate (q : Zone) (x y : ℝ) : Curve :=
  match q with
  | .near =>
    ((((early x).mul (full y)).add ((full x).mul (early y))).smul (-1)).add
      (((late x).mul (large y 0)).add ((large x 0).mul (late y)))
  | .side => ((late y).sub (early y)).smul 2
  | .high => const 0
def G (q : Zone) (x y : ℝ) := ProfileCurve.high.mul (rate q x y)

def bound : Zone → ℝ
  | .near => 7/10
  | .side => 3/100
  | .high => 0
def lip : Zone → ℝ
  | .near => 4
  | .side => 1/10
  | .high => 0

variable {q : Zone} {s x y : ℝ}

theorem near (p : s ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    Smooth (rate .near x y) s ∧ |(rate .near x y).fn s| ≤ g0 s*area x y ∧
    |(rate .near x y).d s| ≤ g1 s*area x y := by
  obtain ⟨l,r,_⟩ := lengths p (d:=0) (by norm_num)
  have i (z : ℝ) := motion z (da s 0) (by norm_num : |(-3/4:ℝ)| ≤ 3/4) l
  have j (z : ℝ) := motion z (db s 0) (by norm_num : |(-1/4:ℝ)| ≤ 1/4) r
  have k (z : ℝ) := oscillation z (db s 0) (by norm_num : |(-1/4:ℝ)| ≤ 1/4) r
  have e := ((((i x).mul (whole p y)).add ((whole p x).mul (i y))).smul (-1)
    (by norm_num : |(-1:ℝ)| ≤ 1)).add (((j x).mul (k y)).add ((k x).mul (j y)))
  refine ⟨e.smooth,e.value.trans (le_of_eq ?_),e.first.trans (le_of_eq ?_)⟩
  · unfold g0 area;ring
  · unfold g1 area;ring

theorem side (p : s ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    Smooth (rate .side x y) s ∧ |(rate .side x y).fn s| ≤ 2*n s*y^2 ∧
    |(rate .side x y).d s| ≤ 2*y^2 := by
  obtain ⟨l,r,_⟩ := lengths p (d:=0) (by norm_num)
  have i := motion y (da s 0) (by norm_num : |(-3/4:ℝ)| ≤ 3/4) l
  have j := motion y (db s 0) (by norm_num : |(-1/4:ℝ)| ≤ 1/4) r
  have e := (j.sub i).smul 2 (by norm_num : |(2:ℝ)| ≤ 2)
  refine ⟨e.smooth,e.value.trans (le_of_eq ?_),e.first.trans (le_of_eq ?_)⟩
  · unfold a b n;ring
  · ring

theorem regular (u : Inside q x y) (p : s ∈ Icc (0:ℝ) 1) :
    Smooth (G q x y) s ∧ |(G q x y).fn s| ≤ bound q*area x y ∧
    |(G q x y).d s| ≤ lip q*area x y := by
  have e := RadialCurve.upper p
  cases q with
  | near =>
    obtain ⟨i,j,k⟩ := near p x y
    refine ⟨e.smooth.mul i,(times e.value j).trans ?_,
      (plus (times e.first j) (times e.value k)).trans ?_⟩
    · rw [bound]
      linarith only [mul_le_mul_of_nonneg_right (shift_size p.1 p.2) (area_nn x y)]
    · rw [lip]
      linarith only [mul_le_mul_of_nonneg_right (shift_change p.1 p.2) (area_nn x y)]
  | side =>
    obtain ⟨i,j,k⟩ := side p x y
    refine ⟨e.smooth.mul i,(times e.value j).trans ?_,
      (plus (times e.first j) (times e.value k)).trans ?_⟩
    · rw [bound]
      linarith only [mul_le_mul_of_nonneg_right (side_size p.1 p.2) (sq_nonneg y),u.side,
        sq_nonneg y]
    · rw [lip]
      linarith only [mul_le_mul_of_nonneg_right (side_change p.1 p.2) (sq_nonneg y),u.side]
  | high =>
    refine ⟨e.smooth.mul (constant s 0 le_rfl).smooth,?_,?_⟩ <;>
      simp [G,rate,Curve.mul,const,bound,lip]

theorem origin (q : Zone) (x y : ℝ) : (G q x y).fn 0 = 0 := by
  simp [G,Curve.mul,ProfileCurve.high,B,WideProfile.b,Reciprocal.eval]

theorem continuous_bound (u : Inside q x y) {t : ℝ} (i : s ∈ Icc (0:ℝ) 1)
    (j : t ∈ Icc (0:ℝ) 1) :
    |(G q x y).fn t - (G q x y).fn s| ≤ lip q*area x y*|t-s| :=
  TaylorControl.lipschitz (convex_Icc _ _) (fun _ p => (regular u p).1.1)
    (fun _ p => (regular u p).2.2) i j

end Dipolar.OffsetDerivative
