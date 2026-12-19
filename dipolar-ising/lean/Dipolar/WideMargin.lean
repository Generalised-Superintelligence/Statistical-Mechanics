module

public import Dipolar.LengthSpacing
public import Dipolar.HeatRange

/-!
# A common energy window for the two cheapest lengths

We keep the margin in the many-column lower bound and the one-column
separation. The window has constant width, independent of the crossing.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.MixedStripe (columns)
open Dipolar.RunEnergy (U expense)
open Dipolar.RunLength (first E)
open Dipolar.RunnerUp (second gap)
open Dipolar.LengthScale (center)
open Dipolar.RunAnchors (change allowed)
open Dipolar.StripeFrame (chart pull)
open Dipolar.RunFrame (move)
open scoped Classical
namespace Dipolar.WideMargin

variable {h w : ℕ} {D : Finset Site} {J : ℝ} {y : Config}

theorem surplus (p : 200 ≤ h) :
    8 * LayerPrice.H h - 38/10 ≤ HeatScheme.gain (HeatBalance.time 5 h) (h/8) := by
  have r : (h:ℝ) ≤ 8 * (↑(h/8:ℕ):ℝ) + 7 := by exact_mod_cast (by omega : h ≤ 8*(h/8)+7)
  have q : (25:ℝ) ≤ ↑(h/8:ℕ) := by exact_mod_cast (by omega : 25 ≤ h/8)
  linarith only [HeatRange.harmonic (by omega : 67 ≤ h), q,r,
    HeatShell.advance (by omega : 68 ≤ h) (by omega : 11 ≤ h/8) (by omega)]

theorem columns_cut (p : 200 ≤ h) (u : w = h ∨ w = h+1) :
    RunCatalog.Cut w (s h) (E w (s h) + 1/20) := by
  intro A _ e
  by_contra t
  obtain ⟨i,r,j,y,d⟩ := MixedEstimate.occupied t
  have k : 2 ≤ (columns A).card := by
    have l := card_le_card (show {i,j} ⊆ columns A from insert_subset r (singleton_subset_iff.mpr y))
    rwa [card_pair d] at l
  have f := RunSeparation.ceiling (by omega : 3 ≤ w) (s h)
  by_cases b : h/8 ≤ (columns A).card
  · have a := HeatBalance.positive (by norm_num : (0:ℝ) < 5) h
    have n : 0 < h/8 := by omega
    have m := MixedMany.bound u n b
      (HeatScheme.scheme (by omega) (by omega) n a.le) (HeatWindow.pays (by omega) _)
    rw [HeatScheme.evaluate _ n] at m
    linarith only [surplus p,m,e,f,LayerCrossing.upper (by omega : 1 ≤ h)]
  obtain ⟨c,l⟩ := LayerNarrow.comparison k (by omega : 6*(columns A).card ≤ h+1) (by omega)
  have v := LayerPrice.apply_bound (A := A) (by omega) u c (fun _ z => LayerPrice.basic z k)
  linarith only [v,l,e,f]

theorem end_window (p : 200 ≤ h) (u : w = h ∨ w = h+1)
    (g : Agrees D (phase w) y) (z : y ≠ phase w) :
    difference (s h) D (phase w) y ≤ E w (s h)+1/20 ↔
      ∃ i n, allowed w i ∧ 0 < n ∧ y = change (phase w) i n ∧
        U w (s h) n ≤ E w (s h)+1/20 := by
  refine RunCatalog.through ?_ (columns_cut p u) g z
  have v := RunSeparation.large (by omega : 3 ≤ h) u
  refine ⟨by omega,by linarith,by linarith,?_⟩
  intro i k
  have l := InteriorField.margin (by omega : 3 ≤ h) u k
  constructor <;> linarith only [l]

theorem through (p : 201 ≤ w) (b : LinePhase.band false J w)
    (g : Agrees D (phase w) y) (z : y ≠ phase w)
    (t : difference J D (phase w) y ≤ E w J + 1/20) :
    ∃ i n, allowed w i ∧ 0 < n ∧ y = change (phase w) i n := by
  have l : s (w-1) ≤ J := b.2.1.resolve_left (by omega)
  have r : J ≤ s w := b.2.2
  have a (K : ℝ) : E w J - E w K = 4*(J-K) := RunLength.increment ..
  rcases FlipSlope.split D (phase w) y l r 4 with k|k
  · have v : difference (s (w-1)) D (phase w) y ≤ E w (s (w-1)) + 1/20 :=
      by linarith only [a (s (w-1)),t,k]
    obtain ⟨i,n,e,h,d,_⟩ := (end_window (by omega : 200 ≤ w-1) (.inr (by omega)) g z).mp v
    exact ⟨i,n,e,h,d⟩
  have v : difference (s w) D (phase w) y ≤ E w (s w) + 1/20 := by linarith only [a (s w),t,k]
  obtain ⟨i,n,e,h,d,_⟩ := (end_window (by omega : 200 ≤ w) (.inl rfl) g z).mp v
  exact ⟨i,n,e,h,d⟩

end Dipolar.WideMargin
