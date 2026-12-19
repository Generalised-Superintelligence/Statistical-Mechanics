module

public import Dipolar.AtomicMinimum

/-!
# The checkerboard branch of the planar dipolar Ising model

The finite-volume statement concerns open boundaries. Its lower bound
applies to an arbitrary sequence of finite samples. Optimal periodic
patterns attain it, with convergence along any sequence of translated
squares. The equality classification concerns invariant laws. It does
not assert uniqueness for individual configurations of minimum density.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.OpenHamiltonian Dipolar.BoundaryError Dipolar.PlaneEnergy
open Dipolar.Board Dipolar.CheckerMinimum Dipolar.CheckerBound Dipolar.CheckerLaw
open Dipolar.LineGain Dipolar.AtomicMinimum

namespace Dipolar.CheckerTheorem

variable {J B : ℝ} {h : ℕ}

theorem atom {x : Config} (w : choice J h) (u : optimal J h x) (B : ℝ) :
    ∃ μ : Measure Config, IsProbabilityMeasure μ ∧ Invariant μ ∧
      energy μ J B = reference J h ∧ 0 < μ.real {x} := by
  obtain ⟨v,r⟩ := u
  rcases (BoardOrbit.explicit J h v x).mp r with ⟨rfl,y,rfl⟩|⟨hp,k,p,t,y,rfl⟩
  · have high := (w.resolve_right (fun a => (Nat.lt_irrefl 0) a.1)).2
    let q : 0 < (1:ℕ) := by decide
    exact ⟨_,probability q v 0,stationary q v 0,limiting high v B,orbit_atom q v 0 y⟩
  · exact ⟨_,probability p v 1,stationary p v 1,tied p w hp t v B,orbit_atom p v 1 y⟩

theorem exists_pattern (w : choice J h) : ∃ x, optimal J h x := by
  rcases w with ⟨rfl,_⟩|b
  · let q : 0 < (1:ℕ) := by decide
    exact ⟨sample q false 0 (UniformRun.first q,false),false,patterned _ _ _ _,
      Or.inl ⟨rfl,Board.constant _ _ _⟩⟩
  · exact ⟨sample b.1 false 1 (UniformRun.first b.1,false),false,patterned _ _ _ _,
      Or.inr ⟨b.1,_,b.1,_,Or.inl rfl,Board.orbit _ _ _⟩⟩

theorem stationary_lower (w : choice J h) (pos : 0 < margin J B h) :
    LowerBound J B (reference J h) :=
  fun _ _ inv => (classification inv w pos).1

theorem convergence_of_pattern (w : choice J h) (pos : 0 < margin J B h)
    {x : Config} (u : optimal J h x) (a : ℕ → Site) :
    Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 (reference J h)) := by
  obtain ⟨μ,hμ,inv,e,q⟩ := atom w u B
  exact convergence inv (stationary_lower w pos) e q a

theorem near_minimum (w : choice J h) (pos : 0 < margin J B h)
    (X : ℕ → Config) (lim : Tendsto (fun n => density n (X n) J B) atTop (𝓝 (reference J h))) :
    Tendsto (fun n => SpectralGap.cost (pair (TiledSquare.law n (X n)))) atTop (𝓝 0) := by
  have r : Tendsto (fun n => (density n (X n) J B + error J n - reference J h) / margin J B h)
      atTop (𝓝 0) := by
    simpa only [add_zero,sub_self,zero_div] using
      ((lim.add (tends_to_zero J)).sub_const (reference J h)).div_const (margin J B h)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) r
  · exact (mul_nonneg (by norm_num) (abs_nonneg _)).trans
      (Corners.field (TiledSquare.invariant n (X n)))
  · rw [le_div_iff₀ pos]
    linarith only [lower (TiledSquare.invariant n (X n)) w B,
      (abs_sub_le_iff.mp (BoundaryError.uniform J B n (X n))).1]

/-- A sharp bound for all configurations and a classification for all
stationary laws, at a specified minimizing width. Width zero denotes
the limiting stripe. -/
theorem sharp (w : choice J h) (pos : 0 < margin J B h) :
    (∀ X : ℕ → Config, reference J h ≤ liminf (fun n => density n (X n) J B) atTop) ∧
    (∃ x, optimal J h x) ∧
    (∀ x, optimal J h x → ∀ a : ℕ → Site,
      Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 (reference J h))) ∧
    (∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      reference J h ≤ energy μ J B ∧
      (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x)) :=
  ⟨arbitrary (stationary_lower w pos),exists_pattern w,
    fun _ u => convergence_of_pattern w pos u,fun _ _ inv => classification inv w pos⟩

theorem checkerboards (low : J ≤ Moments.threshold) (field : |B| ≤ 101/11520) :
    ∃ h : ℕ, choice J h ∧
      (∀ X : ℕ → Config, reference J h ≤ liminf (fun n => density n (X n) J B) atTop) ∧
      (∃ x, optimal J h x) ∧
      (∀ x, optimal J h x → ∀ a : ℕ → Site,
        Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 (reference J h))) ∧
      (∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
        reference J h ≤ energy μ J B ∧
        (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x)) := by
  obtain ⟨h,w⟩ := exists_choice J
  exact ⟨h,w,sharp w (margin_pos low field h)⟩

end Dipolar.CheckerTheorem
