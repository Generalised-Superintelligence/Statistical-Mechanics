module

public import Dipolar.CriticalField
public import Dipolar.PatternTable

/-!
# The ground-state table for the inverse-cube square lattice

The same stationary infimum occurs in the open-sample bound, the
periodic attainment statement and the classification of laws. The
orbit weights refer to distinct translates, including at a tie.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Dipolar.Stationary Dipolar.OpenHamiltonian
open Dipolar.LinePhase Dipolar.LineRigidity Dipolar.Moments Dipolar.PatternTable
open Dipolar.FirstBand (s)
open Dipolar.CriticalField (minimum)
open Dipolar.OrbitMixtures (Mixture)
open Dipolar.PlaneEnergy (energy)
open Dipolar.PlaneKernel (Site)

namespace Dipolar.GroundStates

def c (h : ℕ) := crossing (D true) h

theorem staircase :
    c 0 = 0 ∧ StrictMono c ∧ Tendsto c atTop (𝓝 threshold) ∧ threshold < s 1 ∧
    StrictMono s ∧ Tendsto s atTop atTop :=
  ⟨start true,crossing_order true,staggered_limit,FirstBand.above,
    crossing_order false,ordinary_limit⟩

theorem rows (J : ℝ) :
    {x | listed J x}.Finite ∧ ZeroField.Classifies J (minimum J 0) (listed J) := by
  unfold listed
  rcases lt_or_ge J threshold with u|u
  · rw [decide_eq_true u]
    obtain ⟨h,w⟩ := select (J:=J) (alt:=true) (Or.inr u)
    have b : LineGain.choice J h := Or.inr w
    have t := StrongField.sharp b (lt_trans (by norm_num)
      (StrongField.uniform u.le (by norm_num : |(0:ℝ)| ≤ 3/5) h))
    have e : minimum J 0 = CheckerBound.reference J h :=
      CriticalField.attained (fun μ p i => (t.2.2.2 μ p i).1) (CheckerMinimum.attained b 0)
    refine ⟨PatternTable.finite w,?_⟩
    rw [← staggered w,e]
    exact t
  · rw [decide_eq_false u.not_gt]
    obtain ⟨h,w⟩ := ZeroField.stripes u
    refine ⟨PatternTable.finite w.1,?_⟩
    rw [← ordinary w.1,CriticalField.stripe_inf w]
    exact w.2

theorem accumulation :
    listed threshold = shapes false 1 := by
  rw [listed,decide_eq_false (lt_irrefl _)]
  have w := FirstBand.lower_band FirstBand.above.le
  funext x
  apply propext
  constructor
  · rintro ⟨k,b,g⟩
    rcases (interval w b.1).mpr b with e|⟨e,_⟩|⟨_,e⟩
    · exact e ▸ g
    · have := b.1
      omega
    · exact (FirstBand.above.ne e).elim
  · exact fun g => ⟨1,w,g⟩

theorem neel {J : ℝ} (l : J ≤ 0) : listed J = shapes true 1 := by
  have t := l.trans_lt threshold_pos
  rw [listed,decide_eq_true t]
  have p : 0 < c 1 := staircase.1.symm.trans_lt (staircase.2.1 (by decide))
  have w : band true J 1 := ⟨by decide,Or.inl rfl,l.trans p.le⟩
  funext x
  apply propext
  constructor
  · rintro ⟨k,b,g⟩
    rcases (interval w b.1).mpr b with e|⟨e,_⟩|⟨_,e⟩
    · exact e ▸ g
    · have := b.1
      omega
    · exact ((l.trans_lt p).ne e).elim
  · exact fun g => ⟨1,w,g⟩

theorem laws (J : ℝ) (μ : Measure Config) [p : IsProbabilityMeasure μ] :
    (Invariant μ ∧ energy μ J 0 = minimum J 0) ↔ Mixture (listed J) μ := by
  obtain ⟨f,_,_,_,t⟩ := rows J
  rw [OrbitMixtures.equivalence f (PatternTable.closed _ J)]
  exact and_congr_right fun i => (t μ p i).2

theorem theorem_one :
    (c 0 = 0 ∧ StrictMono c ∧ Tendsto c atTop (𝓝 threshold) ∧ threshold < s 1 ∧
      StrictMono s ∧ Tendsto s atTop atTop) ∧
    (∀ J : ℝ,
      (∀ X : ℕ → Config, minimum J 0 ≤ liminf (fun n => density n (X n) J 0) atTop) ∧
      (∃ x, listed J x) ∧
      (∀ x, listed J x → ∀ a : ℕ → Site,
        Tendsto (fun n => density n (shift (a n) x) J 0) atTop (𝓝 (minimum J 0))) ∧
      (∀ μ : Measure Config, IsProbabilityMeasure μ →
        (Invariant μ ∧ energy μ J 0 = minimum J 0 ↔ Mixture (listed J) μ))) ∧
    listed threshold = shapes false 1 ∧
    (∀ J : ℝ, J ≤ 0 → listed J = shapes true 1) := by
  refine ⟨staircase,?_,accumulation,fun _ => neel⟩
  intro J
  obtain ⟨_,a,b,t,_⟩ := rows J
  exact ⟨a,b,t,fun μ _ => laws J μ⟩

end Dipolar.GroundStates
