module

public import Dipolar.BoardLoss
public import Dipolar.FirstPeierls
public import Dipolar.GroundStates

/-!
# Finite-change stability away from the accumulation point

For the square-lattice inverse cube, any finite spin change to any
listed ground-state pattern pays a positive cost per bad translate
of a fixed finite window. The same constant applies to all minimizing
widths, orientations and translates at the given exchange. No
uniformity in the exchange is claimed as it approaches the accumulation
point.
-/

@[expose] public section
noncomputable section
open Dipolar.Stationary Dipolar.PeriodizeChange Dipolar.TiledSquare
open Dipolar.PatternTable Dipolar.LinePhase
open Dipolar.Moments (threshold)
open Dipolar.Board (rotate coord)
open Dipolar.FirstBand (s)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.Peierls

variable {J : ℝ} {h k : ℕ}

theorem rectangular (p : 0 < k) (v : Bool) (y : Board.Phase k) :
    Repeats (Board.sample p v 1 y) := by
  refine ⟨2*k,by positivity,?_⟩
  intro n w
  obtain ⟨r,e⟩ := w
  have d : (n:ℤ)+1 = ↑(2*k:ℕ)*(r:ℤ) := by exact_mod_cast e
  have g (t : ℤ) : rotate p ^ (t%((n:ℤ)+1)) = rotate p ^ t := by
    calc
      _ = rotate p ^ (t%((n:ℤ)+1)) * rotate p ^ (((n:ℤ)+1)*(t/((n:ℤ)+1))) := by
        rw [d,mul_assoc,StripePeriod.repeat_period,mul_one]
      _ = _ := by rw [← zpow_add,Int.emod_add_mul_ediv]
  funext a
  have m (b : Bool) : coord b (wrap n a) = coord b a % ((n:ℤ)+1) := by cases b <;> rfl
  have t (i j : ℤ) : rotate p ^ (1*i + k*j) =
      rotate p ^ i * (rotate p ^ j)^(k:ℤ) := by
    rw [one_mul,zpow_add,mul_comm (k:ℤ),zpow_mul]
  simp only [tile,Function.comp_apply,Board.sample,Board.offset,m,t,g]

theorem checkerboards (w : band true J h) :
    PeriodizeChange.Peierls J (family true J) := by
  have g : ClosedUnderShifts (family true J) := PatternTable.closed true J
  have r : ∀ x, family true J x → Repeats x := by
    rintro _ ⟨k,_,p,v,y,rfl⟩
    exact rectangular p v y
  apply transfer (E:=CheckerBound.reference J h) g _ r
  · rw [← staggered w]
    exact BlockTest.penalty ⟨BoardLoss.cost J h,BoardLoss.cont J h,BoardLoss.nonnegative w,
      fun _ => BoardLoss.rigid w,fun _ _ inv => BoardLoss.estimate inv J h⟩
  · rw [← staggered w]
    exact fun _ _ inv t => CheckerLaw.sufficient inv (Or.inr w) t 0

theorem stripes (l : threshold < J) : PeriodizeChange.Peierls J (family false J) := by
  by_cases a : ∃ h, 1 ≤ h ∧ J = s h
  · obtain ⟨h,w,rfl⟩ := a
    rw [← ordinary (BandCost.chosen w)]
    exact StripePeierls.crossing w
  obtain ⟨k,b⟩ := select (J:=J) (alt:=false) (Or.inl rfl)
  rw [← ordinary b]
  have r : J < s k := lt_of_le_of_ne b.2.2 fun e => a ⟨k,b.1,e⟩
  rcases b.2.1 with t|t
  · subst k
    exact FirstPeierls.first_band l r
  by_cases m : k = 1
  · subst k
    exact FirstPeierls.first_band l r
  have p := b.1
  have w : 1 ≤ k-1 := by omega
  have d : s (k-1) < J := lt_of_le_of_ne t fun e => a ⟨_,w,e.symm⟩
  have u : k-1+1 = k := by omega
  have v := StripePeierls.strict_band w d (by rwa [u])
  rwa [u] at v

theorem all (z : J ≠ threshold) : PeriodizeChange.Peierls J (listed J) := by
  unfold listed
  rcases lt_or_gt_of_ne z with u|u
  · rw [decide_eq_true u]
    obtain ⟨_,w⟩ := select (J:=J) (alt:=true) (Or.inr u)
    exact checkerboards w
  · rw [decide_eq_false u.not_gt]
    exact stripes u

end Dipolar.Peierls
