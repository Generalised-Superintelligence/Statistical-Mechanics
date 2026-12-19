module

public import Thermal.Allocation
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# From local entropy bounds to a single bulk pressure

A pair of finite regions suffices. Sum the allocations for translates
of the first region indexed by the second, then reverse the two roles.
The double sums cancel exactly. Consequently all the pressure intervals
intersect, without taking limits of states or assuming a tiling.
-/

@[expose] public section
noncomputable section
open Finset
namespace Thermal.LocalPressure

variable {I : Type*} [AddCommMonoid I]
variable {L E : Finset I → ℝ}

/-- One allocation suffices for the finitely many translates tested at a time. -/
def simultaneous (L E : Finset I → ℝ) :=
  ∀ D T : Finset I, ∃ a : I → ℝ,
    (∀ j ∈ T, |L D - ∑ i ∈ D, a (i+j)| ≤ E D) ∧
    (∀ i ∈ D, |L T - ∑ j ∈ T, a (j+i)| ≤ E T)

theorem comparison (fit : simultaneous L E) (D T : Finset I) :
    (T.card:ℝ) * (L D - E D) ≤ D.card * (L T + E T) := by
  obtain ⟨a,h,k⟩ := fit D T
  have u := sum_le_sum (s := T) (f := fun _ => L D - E D)
    (g := fun j => ∑ i ∈ D, a (i+j)) fun j hj => sub_le_comm.mp (abs_le.mp (h j hj)).2
  have v := sum_le_sum (s := D) (f := fun i => ∑ j ∈ T, a (j+i))
    (g := fun _ => L T + E T) fun i hi => by linarith only [(abs_le.mp (k i hi)).1]
  simp only [sum_const,nsmul_eq_mul] at u v
  rw [sum_comm] at u
  exact u.trans ((le_of_eq (sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => by rw [add_comm i j])).trans v)

def lows (L E : Finset I → ℝ) : Set ℝ :=
  {x | ∃ D : Finset I, D.Nonempty ∧ x = (L D - E D) / D.card}

theorem above (fit : simultaneous L E) {T : Finset I} (h : T.Nonempty) :
    (L T + E T) / T.card ∈ upperBounds (lows L E) := by
  rintro x ⟨D,d,rfl⟩
  have t : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr h
  have u : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr d
  rw [div_le_div_iff₀ u t]
  linarith only [comparison fit D T]

theorem bulk (fit : simultaneous L E) :
    ∃ p : ℝ, ∀ D : Finset I, |L D - D.card * p| ≤ E D := by
  let U : Finset I := {0}
  have h : U.Nonempty := singleton_nonempty _
  have b : BddAbove (lows L E) := ⟨_,above fit h⟩
  refine ⟨sSup (lows L E),fun D => ?_⟩
  by_cases d : D.Nonempty
  · have f : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr d
    have g : (L D - E D) / D.card ∈ lows L E := ⟨D,d,rfl⟩
    have l := (div_le_iff₀ f).mp (le_csSup b g)
    have r := (le_div_iff₀ f).mp (csSup_le ⟨_,g⟩ (above fit d))
    exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩
  · obtain ⟨a,u,_⟩ := fit D U
    have r := u 0 (mem_singleton_self _)
    simpa [not_nonempty_iff_eq_empty.mp d] using r

end Thermal.LocalPressure
