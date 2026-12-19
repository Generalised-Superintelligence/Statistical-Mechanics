module

public import Dipolar.MarkEnvelope
public import Dipolar.CellChannels

/-!
# Symmetric log interaction between two marks

The first entry of a mark is the mean divided by two. It carries
the entire slowly decaying part. Retaining both orientations makes
the energy identity independent of the symmetry of the cutoff and
of the paths chosen in the period expansion.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.DefectChannels
open Dipolar.PeriodMark Dipolar.MarkEnergy Dipolar.HeatKernels
open Dipolar.MarkEnvelope (main short)
open Dipolar.CellScore Dipolar.BoundaryBudget

namespace Dipolar.MarkPair

variable (P : Exponent)

variable (n : ℕ) (B : Finset Site) (β : ℝ)

def pair (i j : Site) (x y : Mark) :=
  -β * ((oriented P n B (j-i) x y + oriented P n B (i-j) y x)/2)

def gain (i j : Site) (y : Mark) :=
  -β * ((bulk P (SpectralLaw.box n) B (j-i) + bulk P (SpectralLaw.box n) B (i-j))/2) * y.scalar

theorem sym (i j : Site) (x y : Mark) : pair P n B β i j x y = pair P n B β j i y x := by
  rw [pair,pair,add_comm]

theorem empty (i j : Site) (x : Mark) : pair P n B β i j 0 x = 0 := by
  have : (0:Mark).scalar = 0 := rfl
  simp [pair,oriented,this,OffsetPairs.left,OffsetPairs.right]

variable {β} (t : 0 ≤ β)
include t in
theorem large (i j : Site) (y : Mark) :
    |gain P n B β i j y| ≤ matrix (atTemp β (main P n B)) i j := by
  unfold gain matrix atTemp main reflect
  rw [neg_sub,abs_mul,abs_mul,abs_neg,abs_of_nonneg t,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_of_le_one_right (mul_nonneg t (by positivity)) y.size).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)) t

include t in
theorem small (i j : Site) (x y : Mark) :
    |pair P n B β i j x y - gain P n B β i j y * x.scalar| ≤ matrix (atTemp β (short P n B)) i j := by
  let f := OffsetPairs.kernel P (Nat.succ_pos n) (SpectralLaw.box n) B
  have k : pair P n B β i j x y - gain P n B β i j y * x.scalar =
      -β * ((f (j-i) x y + f (i-j) y x)/2) := by
    unfold pair gain oriented f
    ring
  rw [k,abs_mul,abs_neg,abs_of_nonneg t,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold matrix atTemp short reflect
  rw [neg_sub]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((abs_add_le ..).trans (add_le_add ?_ ?_)) (by norm_num)) t
  · exact OffsetPairs.limit P _ (SpectralLaw.point n) _ _ _ _
  · exact OffsetPairs.limit P _ (SpectralLaw.point n) _ _ _ _

def bounds {A Λ : Type} {M : CellLabels.System A Λ} (t : 0 ≤ β) (W : Weights M Mark)
    (h : W.pair = pair P n B β) :
    CellChannels.Bounds W Mark.scalar (atTemp β (main P n B)) (atTemp β (short P n B)) where
  main := HeatKernels.finite (MarkEnvelope.finite ..) t
  nn _ := mul_nonneg t (MarkEnvelope.pos ..)
  short := scaling (MarkEnvelope.moment ..) _
  norm i a := (W.mark i a).size
  empty := rfl
  gain i j a := gain P n B β i j (W.mark j a)
  large _ _ _ := large P _ _ t ..
  small i j a w := by rw [h]; exact small P _ _ t ..

theorem identity (D : Finset Site) (y : Config) (s : supported (SpectralLaw.box n) (n+1) D y) :
    (∑ i ∈ D, ∑ j ∈ D, pair P n B β i j (read n y i) (read n y j))/2 =
      -β * TailSplit.longPart P (Nat.succ_pos n) (SpectralLaw.box n) B D y := by
  rw [← MarkEnergy.identity P s]
  simp only [pair,← mul_sum,← sum_div,sum_add_distrib]
  have e : ∑ i ∈ D, ∑ j ∈ D, oriented P n B (i-j) (read n y j) (read n y i) =
      ∑ j ∈ D, ∑ i ∈ D, oriented P n B (i-j) (read n y j) (read n y i) := sum_comm
  rw [e]
  ring

end Dipolar.MarkPair
