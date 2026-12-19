module

public import Dipolar.Plateau

/-!
# The first ordinary stripe crossing, including open boundaries

The lower bound holds for arbitrary square samples. All selected
periodic phases attain the limit for every sequence of origins. The
classification is of stationary laws and includes all mixtures of
the two orientations and both widths at the crossing.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.Stationary Dipolar.FirstBand Dipolar.OpenHamiltonian Dipolar.BoundaryError
open Dipolar.StripeLaw Dipolar.StripeEnergy Dipolar.StripeGeometry
open Dipolar.PlaneKernel (Site)
open Dipolar.PlaneEnergy (energy)

namespace Dipolar.StripeTheorem

variable {J B : ℝ} {h : ℕ}

def Sharp (J B : ℝ) (h : ℕ) : Prop :=
  LinePhase.band false J h ∧
  (∀ X : ℕ → Config, reference J h ≤ liminf (fun n => density n (X n) J B) atTop) ∧
  (∃ x, optimal J h x) ∧
  (∀ x, optimal J h x → ∀ a : ℕ → Site,
    Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 (reference J h))) ∧
  (∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    reference J h ≤ energy μ J B ∧
    (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x))

theorem of_stationary (w : LinePhase.band false J h)
    (q : ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      reference J h ≤ energy μ J B ∧
      (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x)) :
    Sharp J B h := by
  have l : LowerBound J B (reference J h) := fun μ p i => (q μ p i).1
  refine ⟨w,arbitrary l,StripeMinimum.exists_pattern w,?_,q⟩
  intro x u a
  obtain ⟨μ,p,i,e,r⟩ := StripeMinimum.atom w u B
  exact AtomicMinimum.convergence i l e r a

theorem first_crossing (a : Moments.threshold ≤ J) (z : J ≤ s 1 + 34/100)
    (b : |B| ≤ Plateau.ceiling J) : Sharp J B (index J) :=
  of_stationary (choice z) (fun _ _ inv => Plateau.full inv a z b)

theorem first_uniform (a : Moments.threshold ≤ J) (z : J ≤ s 1 + 34/100)
    (b : |B| ≤ 23/10000) : Sharp J B (index J) :=
  first_crossing a z (b.trans (Plateau.guaranteed _))

def width (k : ℕ) (x : Config) := ∃ p : 0 < k, ∃ v y, x = sample p v y

theorem explicit {x : Config} (z : J ≤ s 1 + 34/100) :
    optimal J (index J) x ↔
      (J ≤ s 1 ∧ width 1 x) ∨ (s 1 ≤ J ∧ width 2 x) := by
  have l : J < s 2 := by linarith only [FirstBand.gap,z]
  constructor
  · rintro ⟨k,p,t,v,y,rfl⟩
    have a : (J ≤ s 1 ∧ k = 1) ∨ (s 1 ≤ J ∧ k = 2) := by
      unfold index at t
      split at t
      · rename_i b
        rcases t with d|⟨h,_⟩|⟨h,e⟩
        · exact Or.inl ⟨b,d⟩
        · omega
        · exact Or.inr ⟨e.ge,by omega⟩
      · rename_i b
        rcases t with d|⟨h,e⟩|⟨_,e⟩
        · exact Or.inr ⟨(lt_of_not_ge b).le,d⟩
        · have f : k = 1 := by omega
          subst k
          exact (b e.le).elim
        · exact (l.ne e).elim
    rcases a with ⟨b,rfl⟩|⟨b,rfl⟩
    · exact Or.inl ⟨b,p,v,y,rfl⟩
    · exact Or.inr ⟨b,p,v,y,rfl⟩
  · rintro (⟨b,p,v,y,rfl⟩|⟨b,p,v,y,rfl⟩)
    · rw [index,ite_eq_left b]
      exact ⟨1,p,Or.inl rfl,v,y,rfl⟩
    · rw [index]
      split
      · rename_i a
        exact ⟨2,p,Or.inr (Or.inr ⟨rfl,le_antisymm a b⟩),v,y,rfl⟩
      · exact ⟨2,p,Or.inl rfl,v,y,rfl⟩

theorem at_crossing (b : |B| ≤ 23/10000) :
    ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      EdgeInterpolation.base ≤ energy μ (s 1) B ∧
      (energy μ (s 1) B = EdgeInterpolation.base ↔
        ∀ᵐ x ∂μ, width 1 x ∨ width 2 x) := by
  have z : s 1 ≤ s 1 + 34/100 := by linarith
  intro μ p inv
  have u := (first_uniform FirstBand.above.le z b).2.2.2.2 μ p inv
  simpa only [FirstBand.minimum,sub_self,max_self,sub_zero,explicit z,le_rfl,true_and] using u

end Dipolar.StripeTheorem
