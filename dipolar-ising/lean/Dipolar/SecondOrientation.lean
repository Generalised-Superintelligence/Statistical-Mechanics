module

public import Dipolar.SecondPrice

/-!
# Translating the local tests independently
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Finset MeasureTheory
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.Torus Dipolar.SpectralLaw Dipolar.FilterMoments Dipolar.Neighbours
open Dipolar.LocalTriangle (test planar localCost)
open Dipolar.OrdinaryWitness (corner)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.SecondPrice
namespace Dipolar.SecondOrientation

structure Layout where
  horizontal : Site
  vertical : Site
  origin : ℕ → ℤ → ℤ → Site

def mono (a : ℕ) (d e : ℤ) (x : Config) :=
  test 1 ((a:ℤ)*d,(a+2:ℤ)*e) ((a+2:ℤ)*d,(a:ℤ)*e) x

def side (u : Layout) (a : ℕ) (e : ℤ) (x : Config) :=
  mono a 1 e (shift (u.origin a 1 e) x) + mono a (-1) e (shift (u.origin a (-1) e) x)

def triangles (u : Layout) (e : ℤ) (x : Config) :=
  44/4 * side u 1 e x + 15/4 * side u 2 e x

def isolated (u : Layout) (x : Config) :=
  Htest (shift u.horizontal x) + Vtest (shift u.vertical x)

def price (u : Layout) (x : Config) :=
  225/4 * defect x + 390/4 * isolated u x + triangles u 1 x + triangles u (-1) x

variable (u : Layout)

@[fun_prop] theorem mono_cont (a : ℕ) (d e : ℤ) : Continuous (mono a d e) := by unfold mono;fun_prop
@[fun_prop] theorem side_cont (a : ℕ) (e : ℤ) : Continuous (side u a e) := by unfold side;fun_prop
@[fun_prop] theorem tr_cont (e : ℤ) : Continuous (triangles u e) := by unfold triangles;fun_prop
@[fun_prop] theorem is_cont : Continuous (isolated u) := by unfold isolated;fun_prop
@[fun_prop] theorem cont : Continuous (price u) := by unfold price;fun_prop

theorem mono_nn (a : ℕ) (d e : ℤ) (x : Config) : 0 ≤ mono a d e x := OrdinaryPrice.mono ..
theorem side_nn (a : ℕ) (e : ℤ) (x : Config) : 0 ≤ side u a e x :=
  add_nonneg (mono_nn ..) (mono_nn ..)
theorem tr_nn (e : ℤ) (x : Config) : 0 ≤ triangles u e x :=
  add_nonneg (mul_nonneg (by norm_num) (side_nn ..)) (mul_nonneg (by norm_num) (side_nn ..))
theorem is_nn (x : Config) : 0 ≤ isolated u x := add_nonneg (hn _) (vn _)
theorem nn (x : Config) : 0 ≤ price u x :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (is_nn ..))) (tr_nn ..)) (tr_nn ..)

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem average (inv : Invariant μ) (a : ℕ) :
    (∫ x, side u a 1 x ∂μ) + (∫ x, side u a (-1) x ∂μ) = 4 * ∫ x, planar a 2 x ∂μ := by
  unfold side planar
  rw [Corners.add,Corners.add,integral_div,Corners.add,DiscreteSpins.translate inv,
    DiscreteSpins.translate inv,DiscreteSpins.translate inv,DiscreteSpins.translate inv] <;> try fun_prop
  have b := CenterScore.reverse inv (a,(a:ℤ)+2) ((a:ℤ)+2,a)
  have c := CenterScore.reverse inv (a,-((a:ℤ)+2)) ((a:ℤ)+2,-(a:ℤ))
  simp only [mono,Prod.neg_mk,mul_one,mul_neg_one,neg_neg,Nat.cast_ofNat] at b c ⊢
  linarith only [b,c]

theorem mean (inv : Invariant μ) : (∫ x, price u x ∂μ) = ∫ x, raw x ∂μ := by
  unfold price raw
  have h : (∫ x, isolated u x ∂μ) = ∫ x, Htest x + Vtest x ∂μ := by
    unfold isolated
    rw [Corners.add,Corners.add,DiscreteSpins.translate inv,DiscreteSpins.translate inv] <;> fun_prop
  have r (e : ℤ) : (∫ x, triangles u e x ∂μ) =
      44/4 * (∫ x, side u 1 e x ∂μ) + 15/4 * (∫ x, side u 2 e x ∂μ) := by
    unfold triangles
    rw [Corners.add,integral_const_mul,integral_const_mul] <;> fun_prop
  rw [Corners.add,Corners.add,Corners.add,
    Corners.add (f := fun x => 225/4 * defect x + 390/4 * (Htest x + Vtest x) + 44 * planar 1 2 x),
    Corners.add (f := fun x => 225/4 * defect x + 390/4 * (Htest x + Vtest x)),
    Corners.add (f := fun x => 225/4 * defect x)] <;> try fun_prop
  simp only [integral_const_mul,r,h]
  linarith only [average u inv 1,average u inv 2]

theorem bound {F : Finset Site} {y : Config} {w : ℕ}
    (k : w = 2 ∨ w = 3) (t : Agrees F (OrdinaryTie.phase w) y) (A : Finset Site) :
    (∑ i ∈ A, price u (shift i y)) ≤ 500 * difference (s 2) F (OrdinaryTie.phase w) y := by
  have v (z : Config) : 0 ≤ price u z / 500 := div_nonneg (nn _ _) (by norm_num)
  have m (μ : Measure Config) [IsProbabilityMeasure μ] (inv : Invariant μ) :
      (∫ z, price u z / 500 ∂μ) ≤ LocalLoss.gap 2 μ := by
    rw [integral_div,mean u inv,div_le_iff₀ (by norm_num)]
    linarith only [estimate inv]
  have a := LocalPenalty.transfer StripeCell.preserved
    (fun _ _ inv h => StripeMinimum.sufficient inv (BandCost.chosen (by decide : 1 ≤ 2)) h 0)
    (optimal k) (StripePeierls.periodic (optimal k)) t ((cont u).div_const 500) v
    (fun μ _ inv => m μ inv) A
  rw [← sum_div] at a
  linarith only [a]

end Dipolar.SecondOrientation
