module

public import Dipolar.TriangleLift

/-!
# The exact two-dimensional residual

Expanding a triangle gives one loss for each of its three projected
lengths and a mixed product at each edge. The first moment identity
absorbs the exchange. The mass identity fixes the energy offset.
-/

@[expose] public section
noncomputable section
open Finset Real
open Dipolar.Torus Dipolar.HermiteWeights Dipolar.Triangle Dipolar.TriangleLift
open Dipolar.FirstBand Dipolar.StripeContact
open Dipolar.StripeEnergy (reference)
open Dipolar.FourierSquare (dipole)

namespace Dipolar.TriangleSymbol

def Angles (x y : ℝ) (k : Space) := ∀ i j : ℤ, Torus.mode (i,j) k = cos (i*x+j*y)
def price (a b : ℕ) (x y : ℝ) :=
  drop a x * drop (a+b) y + drop (a+b) x * drop a y + drop b x * drop b y
def P (h : ℕ) (b : ℕ → ℕ) (x y : ℝ) :=
  ∑ i ∈ long h, H h i * price (small b i) (b i) x y
def mixed (x y : ℝ) := dipole x y - dipole x 0 - dipole y 0 + dipole 0 0
def Z (h : ℕ) (b : ℕ → ℕ) (x y : ℝ) :=
  R h x + R h y - R h 0 + mixed x y - P h b x y

variable {h : ℕ} {b : ℕ → ℕ} {x y : ℝ} {k : Space}

theorem projected (a : Angles x y k) (i : ℕ) : loss i k = drop i x + drop i y := by
  unfold Angles at a
  simp [loss,a,drop,EdgeSeries.cosine]

theorem expense (a : Angles x y k) (i j : ℕ) :
    face i j k = 4 - loss i k - loss j k - loss (i+j) k + price i j x y := by
  unfold Angles at a
  simp only [face,cross,loss,a,price,drop,EdgeSeries.cosine,Int.cast_natCast,Int.cast_zero,
    zero_mul,add_zero,zero_add]
  ring

theorem charge (a : Angles x y k) (l : Legal h b) {i : ℕ} (u : i ∈ long h) :
    face (small b i) (b i) k - (excess (small b i) k + excess (b i) k) =
      excess i k - 2*i*loss 1 k + 4 + price (small b i) (b i) x y := by
  rw [expense a]
  simp only [lengths l u,excess]
  have t : ((small b i:ℕ):ℝ) + b i = i := by exact_mod_cast lengths l u
  linear_combination -loss 1 k*t

theorem lift (a : Angles x y k) (l : Legal h b) (w : 1 ≤ h) :
    Q h b k = 4 * mass h + s h * loss 1 k -
      (polynomial h x + polynomial h y) + P h b x y := by
  have t : Q h b k = (∑ i ∈ all h, H h i * excess i k) -
      2 * (∑ i ∈ long h, H h i * i) * loss 1 k + 4 * mass h + P h b x y := by
    rw [Q,balance,sub_add,sub_eq_add_neg,neg_sub,HermiteWeights.split h,
      add_sub_assoc,add_assoc,add_assoc,mass,P]
    congr 1
    rw [← sum_sub_distrib,mul_sum, sum_mul,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    linear_combination H h i * charge a l hi
  rw [t,← calibrated w,polynomial,polynomial]
  simp only [excess,projected a,mul_sub,mul_add,← mul_assoc,sum_sub_distrib,
    sum_add_distrib,← sum_mul]
  ring

theorem potential (a : Angles x y k) : FirstIntegral.potential k = dipole x y := by
  unfold Angles at a
  simp [FirstIntegral.potential,dipole,FirstIntegral.term,FourierSquare.mode,a]

theorem identity (a : Angles x y k) (l : Legal h b) (w : 1 ≤ h) :
    FirstIntegral.potential k =
       reference (s h) h + s h * (Torus.mode Corners.east k + Torus.mode Corners.north k) +
         Q h b k + Z h b x y := by
  rw [lift a l w,potential a,StripeContact.price w,Z,exact_edge w x,exact_edge w y,
    origin w,mixed]
  simp only [loss,Nat.cast_one,Corners.east,Corners.north]
  ring

theorem symmetric (h : ℕ) (b : ℕ → ℕ) (x y : ℝ) : Z h b x y = Z h b y x := by
  have t : P h b x y = P h b y x := by
    unfold P
    exact sum_congr rfl fun _ _ => by unfold price;ring
  rw [Z,Z,t,mixed,mixed,FourierSquare.swap x y]
  ring

end Dipolar.TriangleSymbol
