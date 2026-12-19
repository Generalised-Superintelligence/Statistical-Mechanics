module

public import Dipolar.StripConstants

/-!
# Exact cost of an arbitrary finite reversal

Separate the sum of the isolated costs from the double count of
interactions with both endpoints reversed. The isolated costs may
vary with position.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.TiedBackground Dipolar.ReversalEnergy
open Dipolar.OpenHamiltonian Dipolar.StripShape
open scoped Classical
namespace Dipolar.FlipEnergy

variable {x y : Config} {J C : ℝ} {R D : Finset Site} {i : Site} {H : Site → ℝ}

def link (x : Config) (J : ℝ) (i j : Site) :=
  coupling J (j-i) * (spin i x * spin j x)

theorem single (b : reversal x y R) (h : i ∈ R) (a : Site) :
    coupling J a * term x y i a = -2 * (coupling J a * mid x i a) +
      4 * (∑ j ∈ R, if a = j-i then link x J i j else 0) := by
  have e : (∑ j ∈ R, if a = j-i then link x J i j else 0) =
      if a+i ∈ R then link x J i (a+i) else 0 := by
    simp only [eq_sub_iff_add_eq,sum_ite_eq]
  rw [e,term,turn b h,mid]
  split
  · next k =>
    rw [turn b k,link,add_sub_cancel_right]
    ring
  · next k =>
    have u : y (a+i) = x (a+i) := not_ne_iff.mp (mt (b _).mp k)
    rw [show spin (a+i) y = spin (a+i) x by simp [spin,u]]
    ring

theorem energy (r : ∀ i, HasSum (fun a => coupling J a * mid x i a) (-H i))
    (g : Agrees D x y) (b : reversal x y R) :
    difference J D x y = ∑ i ∈ R, (H i + 2 * ∑ j ∈ R, link x J i j) := by
  have l : R ⊆ D := fun i h => by_contra fun k => (b i).mpr h (g _ k)
  have a : Agrees R x y := fun i h => not_ne_iff.mp (mt (b i).mp h)
  have t (i : Site) (h : i ∈ R) :
      HasSum (fun a => coupling J a * term x y i a)
        (2 * (H i + 2 * ∑ j ∈ R, link x J i j)) := by
    have e := hasSum_sum (s := R) fun j _ => hasSum_ite_eq (j-i) (link x J i j)
    have k := ((r i).mul_left (-2:ℝ)).add (e.mul_left 4)
    convert k.congr_fun (fun a => single (J := J) b h a) using 1
    ring
  rw [BlockDefect.shrink _ l a,difference]
  simp only [loss,mul_sum, (hasSum_sum t).tsum_eq]
  rw [← mul_sum]; ring

theorem uniform (r : UniformField.constant J C x)
    (g : Agrees D x y) (b : reversal x y R) :
    difference J D x y = R.card * C + 2 * ∑ i ∈ R, ∑ j ∈ R, link x J i j := by
  rw [energy (H := fun _ => C) r g b,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]

theorem translated (r : UniformField.constant J C x)
    (g : Agrees D x y) (p : Site) (b : reversal x y (place p R)) :
    difference J D x y = R.card * C +
      2 * ∑ i ∈ R, ∑ j ∈ R, link x J (p+i) (p+j) := by
  have inj : Set.InjOn (fun i : Site => p+i) ↑R := (add_right_injective p).injOn
  simp only [uniform r g b,place,card_image_of_injOn inj,sum_image inj]

end Dipolar.FlipEnergy
