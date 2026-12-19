module

public import Dipolar.MiddleWindow
public import Dipolar.Middle44
public import Dipolar.Middle59
public import Dipolar.StencilCutoff
public import Dipolar.ExchangeTest

/-!
# Ordinary crossings from thirty-two through fifty-nine
-/

@[expose] public section
noncomputable section
open Finset Dipolar.EdgeIntervals
open Dipolar.Stencil (Data c w weights amounts)
open Dipolar.HermiteWeights (short long H)
open Dipolar.TriangleLift (small step)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (E)
open Dipolar.RunEnergy (U)
open Dipolar.RunSeries (line)
open Dipolar.StaggeredSelection (zetaThree)
open scoped Classical
open Dipolar.StencilBounds (upper lower credit)
open Dipolar.MixedWeights (Admissible mass score)
open Dipolar.MixedMany (Scheme total)
open Dipolar.MixedAxis (reserve)
open Dipolar.StencilBudget (pair many earned tail)
open Dipolar.PlaneKernel (Site)
open Dipolar.MixedStripe (columns)
open Dipolar.RunEnergy (expense)
open Dipolar.ColumnCriterion (Test)
open Dipolar.MixedBudget (Pays)
open Dipolar.ExactPowers (scale)
open Dipolar.HeatRetained (kept)
open Dipolar.TriangleSymbol (Z)
open Dipolar.MiddleSquare (square)
namespace Dipolar.MiddleRange

variable {h k n a b l c : ℕ} {T : ℝ} {z : Table}

theorem short (p : 32 ≤ h) : 71/10 ≤ s h := by
  refine le_trans ?_ (ExchangeTest.monotone.monotone p)
  have q : (7100000:ℤ) ≤ lower 32 Middle32.bounds := by decide +kernel
  have e := (Int.cast_le.mpr q).trans (StencilBounds.bounds Middle32.data).1
  norm_num [unit] at e
  linarith only [e]

set_option maxHeartbeats 1000000 in
theorem thin (p : 32 ≤ h) (j : 2 ≤ k) (w : k < 12) :
    LayerPrice.worst k ≤ s h ∧ 4*s h - 5 < 4*(s h-LayerPrice.worst k)*k := by
  have t := short p
  interval_cases k <;>
    norm_num [LayerPrice.worst,LayerPrice.H,sum_range_succ] <;>
    constructor <;> linarith only [t]

theorem cut (p : 32 ≤ h) (q : h ≤ l) (v : Verified l z 0)
    (u : 40 * upper l z ≤ (c:ℤ)*unit + 59 * unit) :
    E h (s h) < (c:ℝ)/10 := by
  have d := StencilBounds.cutoff (by omega : 3 ≤ h)
  rw [ite_eq_right (by omega : ¬ h ≤ 4)] at d
  have t : (32:ℝ) ≤ h := by exact_mod_cast p
  have i : 1977/100/(h:ℝ)^2 ≤ 24/1000 := by field_simp;nlinarith
  have g : 40*(upper l z:ℝ) ≤ (c:ℝ)*unit+59*unit := by exact_mod_cast u
  have j := (StencilBounds.bounds v).2
  norm_num [unit] at g j
  linarith only [d,i,j,g,ExchangeTest.monotone.monotone q]

theorem amount (d : 0 < b) (r : c*scale ≤ 10*MiddleRates.gain a b n) :
    (c:ℝ)/10 ≤ MiddleRank.gain (a/b) n := by
  have e := MiddleRank.estimate d a n
  have i : (c:ℝ)*scale ≤ 10*(MiddleRates.gain a b n:ℝ) := by exact_mod_cast r
  norm_num [scale] at i e
  linarith only [i,e]

theorem test_of (p : 32 ≤ h) (m : 0 < n) (l : n ≤ 12) (u : 3*n+2 ≤ h)
    (q : 0 < T) (w : ∀ x y, kept T x y ≤ Z h (TriangleLift.split h) x y)
    (b : E h (s h) < MiddleRank.gain T n) : Test h := by
  have d : Pays h (square T n) := fun x y =>
    (MiddleSquare.compare q _ _ _).trans (w x y)
  have z := MiddleRank.scheme (by omega : 20 ≤ h) u m q.le
  rw [← MiddleRank.evaluate T m] at b
  have g (j : ℕ) (s₁ : j = h ∨ j = h+1) :
      RunCatalog.Cut j (s h) (ColumnCriterion.Cutoff h j) := by
    intro D _ q
    rw [ColumnCriterion.Cutoff,ite_eq_right (by omega : h ≠ 2)] at q
    by_contra r
    by_cases k : n ≤ (columns D).card
    · exact b.not_ge ((MixedMany.bound s₁ m k z d).trans q)
    obtain ⟨i,v₁,j,v₂,p₁⟩ := MixedEstimate.occupied r
    have c : 2 ≤ (columns D).card := by
      have t := card_le_card (show {i,j} ⊆ columns D from insert_subset v₁ (singleton_subset_iff.mpr v₂))
      rwa [card_pair p₁] at t
    obtain ⟨x,y⟩ := thin p c (by omega)
    exact ((StencilCutoff.strict (by omega)).trans (y.trans_le
      (LayerPrice.apply_bound (by omega) s₁ x (fun _ z => LayerPrice.basic z c)))).not_ge q
  exact ⟨g _ (.inl rfl),g _ (.inr rfl)⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem test (p : 32 ≤ h) (q : h ≤ 59) : Test h := by
  rcases le_or_gt h 41 with r|r
  · refine test_of p (n:=10) (by decide) (by decide) (by omega) (by norm_num)
      (MiddleWindow.first_range p) ?_
    exact (cut (c:=253) p r Middle41.data (by decide +kernel : 40*upper 41 Middle41.bounds ≤
      (253:ℤ)*unit + 59*unit)).trans_le (amount (a:=49) (b:=2500) (by decide) MiddleRates.first)
  rcases le_or_gt h 44 with u|u
  · refine test_of p (n:=12) (by decide) (by decide) (by omega) (by norm_num)
      (MiddleWindow.first_range p) ?_
    exact (cut (c:=259) p u Middle44.data (by decide +kernel : 40*upper 44 Middle44.bounds ≤
      (259:ℤ)*unit + 59*unit)).trans_le (amount (a:=49) (b:=2500) (by decide) MiddleRates.second)
  refine test_of p (n:=12) (by decide) (by decide) (by omega) (by norm_num)
    (MiddleWindow.next_range (by omega : 45 ≤ h)) ?_
  exact (cut (c:=292) p q Middle59.data (by decide +kernel : 40*upper 59 Middle59.bounds ≤
    (292:ℤ)*unit + 59*unit)).trans_le (by
      simpa only [Nat.cast_one,Nat.cast_ofNat] using
        amount (a:=1) (b:=64) (by decide) MiddleRates.third)

end Dipolar.MiddleRange
