module

public import Dipolar.ExchangeTwo

/-!
# Straight intervals at the width-two to width-three tie

The direction of the first increment decides the two cases.
In width three the single spin and every interval longer than
the pair are already above the stated cutoff.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
open Dipolar.RunLength (first E lengths)
open Dipolar.FirstBand (s)
namespace Dipolar.EdgeTwo

theorem first_tail : tail 1 = zetaThree - 1 := by norm_num [RunEnergy.tail,cube]

theorem second_tail : tail 2 = zetaThree - 9/8 := by
  norm_num [RunEnergy.tail,sum_range_succ,cube]

theorem width_two : 4*tail 1 < line 2 := by
  rw [first_tail]
  linarith only [CubeBounds.enclosure,HarmonicBounds.two]

theorem width_three : 4*tail 2 < line 3 ∧ line 3 < 4*tail 1 := by
  rw [first_tail,second_tail]
  constructor <;> linarith only [CubeBounds.enclosure,HarmonicBounds.three]

theorem lengths_two : first 2 = 1 ∧ lengths 2 = {1} := by
  have f := RunLength.identify (by decide : 0 < 2) (by decide : 0 < 1) width_two.le (.inl rfl)
  exact ⟨f,by rw [lengths,f,ite_eq_right width_two.ne]⟩

theorem lengths_three : first 3 = 2 ∧ lengths 3 = {2} := by
  have f := RunLength.identify (by decide : 0 < 3) (by decide : 0 < 2)
    width_three.1.le (.inr width_three.2)
  exact ⟨f,by rw [lengths,f,ite_eq_right width_three.1.ne]⟩

theorem exact_two (J : ℝ) : E 2 J = 4*J - 4*zetaThree + line 2 := by
  rw [E,lengths_two.1,RunEnergy.one]

theorem exact_three (J : ℝ) : E 3 J = 2*U 3 J 1 + 4*(1-J) := by
  rw [E,lengths_three.1,RunEnergy.succ 3 J 1,first_tail,RunEnergy.one]; ring

theorem single_two : 5525/1000 < E 2 (s 2) ∧ E 2 (s 2) < 5528/1000 := by
  rw [exact_two]
  constructor <;> linarith only [ExchangeTwo.bounds,CubeBounds.enclosure,HarmonicBounds.two]

theorem single_three : 4611/1000 < U 3 (s 2) 1 ∧ U 3 (s 2) 1 < 4614/1000 := by
  rw [RunEnergy.one]
  constructor <;> linarith only [ExchangeTwo.bounds,CubeBounds.enclosure,HarmonicBounds.three]

theorem pair_three : 4534/1000 < E 3 (s 2) ∧ E 3 (s 2) < 4537/1000 := by
  rw [exact_three,RunEnergy.one]
  constructor <;> linarith only [ExchangeTwo.bounds,CubeBounds.enclosure,HarmonicBounds.three]

theorem narrow {n : ℕ} (p : 0 < n) :
    U 2 (s 2) n ≤ 555/100 ↔ n = 1 := by
  have h : U 2 (s 2) 1 = E 2 (s 2) := by rw [E,lengths_two.1]
  have t : 555/100 < U 2 (s 2) 2 := by
    rw [RunEnergy.succ 2 _ 1,first_tail,h]
    linarith only [CubeBounds.enclosure,HarmonicBounds.two,single_two]
  constructor
  · intro e
    by_contra d
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl|l
    · exact t.not_ge e
    exact t.not_ge ((RunLength.after (by decide : 0 < 2) (by rw [lengths_two.1];decide) l _).le.trans e)
  · rintro rfl; rw [h]; linarith only [single_two]

theorem wide {n : ℕ} (p : 0 < n) :
    U 3 (s 2) n ≤ 455/100 ↔ n = 2 := by
  have h : U 3 (s 2) 2 = E 3 (s 2) := by rw [E,lengths_three.1]
  have t : 455/100 < U 3 (s 2) 3 := by
    rw [RunEnergy.succ 3 _ 2,second_tail,h]
    linarith only [CubeBounds.enclosure,HarmonicBounds.three,pair_three]
  constructor
  · intro e
    by_contra d
    rcases (show n = 1 ∨ n = 3 ∨ 3 < n by omega) with rfl|rfl|l
    · linarith only [single_three,e]
    · exact t.not_ge e
    exact t.not_ge ((RunLength.after (by decide : 0 < 3) (by rw [lengths_three.1];decide) l _).le.trans e)
  · rintro rfl; rw [h]; linarith only [pair_three]

end Dipolar.EdgeTwo
