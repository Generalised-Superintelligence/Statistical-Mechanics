module

public import Dipolar.RowVariation

/-!
# The integer mixed difference of a finite alteration
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Stationary Dipolar.SparseCorners Dipolar.RectangleFlip
open Dipolar.SpectralGap (sign sign_norm)
open Dipolar.PlaneEnergy (sign_add sign_square)
open Dipolar.Corners Dipolar.GradientPrice
open Dipolar.RowVariation (slope)
namespace Dipolar.CornerArray

def entry (u : Array2) (i j : ℤ) := mixed u i j / 2

def integral (u : Array2) := ∀ i j, ∃ n : ℤ, entry u i j = n
def charge (u : Array2) (i j : ℤ) :=
  241/1200 * entry u i j ^ 2 + 47/4000 *
    (slope (fun k => entry u k j) i ^ 2 + slope (entry u i) j ^ 2)

variable {x y : Config} {u : Array2}

theorem value (v : CheckerGeometry.flat x) (i j : ℤ) :
    entry (delta x y) i j = -(sign i * sign j) * total (shift (i,j) y) / 2 := by
  have h := v (i,j)
  simp only [entry,mixed,delta,sign_add,SpectralGap.sign_one,
    total,spin_shift,zero_add,east,north,Prod.mk_add_mk,add_comm (1:ℤ)] at h ⊢
  linear_combination sign i * sign j / 2 * h

theorem integer (v : CheckerGeometry.flat x) (y : Config) : integral (delta x y) := by
  intro i j
  rw [value v]
  let z := shift (i,j) y
  obtain ⟨n,h⟩ := IntegerFilter.parity [north] z (shift east z)
  have a : total z = 2 * n := (expand z).symm.trans h
  rw [a]
  have q : |sign i * sign j| = 1 := by
    rw [← Real.norm_eq_abs,norm_mul,sign_norm,sign_norm,mul_one]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp q with e|e
  · exact ⟨-n,by rw [e,Int.cast_neg]; ring⟩
  · exact ⟨n,by rw [e]; ring⟩

theorem square (i j : ℤ) (a : ℝ) : (sign i * sign j * a / 2)^2 = a^2 / 4 := by
  have t : (sign i * sign j)^2 = 1 := by
    rw [pow_two,mul_mul_mul_comm,sign_square,sign_square,one_mul]
  rw [div_pow,mul_pow,t]
  ring

theorem price_eq (v : CheckerGeometry.flat x) (y : Config) (i j : ℤ) :
    price (shift (i,j) y) = charge (delta x y) i j := by
  have a : shift east (shift (i,j) y) = shift (i+1,j) y := by
    simp [shift_add,east,Prod.mk_add_mk,add_comm]
  have b : shift north (shift (i,j) y) = shift (i,j+1) y := by
    simp [shift_add,north,Prod.mk_add_mk,add_comm]
  have l : slope (fun k => entry (delta x y) k j) i =
      sign i * sign j * (total (shift (i,j) y) + total (shift (i+1,j) y)) / 2 := by
    simp only [RowVariation.slope,value v,sign_add,SpectralGap.sign_one]
    ring
  have r : slope (entry (delta x y) i) j =
      sign i * sign j * (total (shift (i,j) y) + total (shift (i,j+1) y)) / 2 := by
    simp only [RowVariation.slope,value v,sign_add,SpectralGap.sign_one]
    ring
  rw [price,charge,l,r,square,square,value v,neg_mul,neg_div,neg_sq,square,
    penalty,increment,increment,a,b]

theorem transpose (u : Array2) (i j : ℤ) :
    entry (fun a b => u b a) i j = entry u j i := by unfold entry mixed; ring

theorem integral.transpose (e : integral u) : integral (fun a b => u b a) :=
  fun i j => by rw [CornerArray.transpose]; exact e j i

end Dipolar.CornerArray
