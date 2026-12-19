module

public import Dipolar.OrbitWidth

/-!
# Characterization of the stationary laws attaining the checkerboard bound

A sample chooses one axis. The transverse direction alternates at
every step. Along the chosen direction the line is constant at the
accumulation point, or a translate of a single optimal equal-run
sequence below it. A law may mix orientations and tied widths.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Function
open Dipolar.Stationary Dipolar.AxialSum Dipolar.PlaneEnergy Dipolar.SpectralGap
open Dipolar.LineGain Dipolar.CheckerBound Dipolar.CheckerGeometry

namespace Dipolar.CheckerLaw

def pattern (J : ℝ) (h : ℕ) (v : Bool) (x : Config) :=
  profile v x ∧ ((h = 0 ∧ LineLaw.frozen (shift (along v 1)) bit x) ∨
    (0 < h ∧ LineLaw.supported (shift (along v 1)) bit (LinePhase.tie true J h) x))

def optimal (J : ℝ) (h : ℕ) (x : Config) := ∃ v, pattern J h v x

variable {J B : ℝ} {h : ℕ} {v : Bool} {x : Config}

theorem pointwise (w : choice J h) :
    pattern J h v x ↔ profile v x ∧ regular v x ∧ localValue J v x = value J h := by
  have a := width_minimum w
  constructor
  · rintro ⟨u,⟨z,f⟩|⟨hp,k,p,y,t,o⟩⟩
    · exact ⟨u,Or.inl f,congrArg (value J) ((OrbitWidth.constant f).trans z.symm)⟩
    · refine ⟨u,Or.inr ⟨k,p,y,trivial,o⟩,?_⟩
      have e : length v x = k := OrbitWidth.periodic o
      rw [localValue,e]
      exact (a k).2.mpr (Or.inr ⟨hp,p,t⟩)
  · rintro ⟨u,f|⟨k,p,y,_,o⟩,e⟩
    · have z : length v x = 0 := OrbitWidth.constant f
      rw [localValue,z] at e
      have r := (a 0).2.mp e
      exact ⟨u,Or.inl ⟨(r.resolve_right (fun s => (Nat.lt_irrefl 0) s.2.1)).1,f⟩⟩
    · have z : length v x = k := OrbitWidth.periodic o
      rw [localValue,z] at e
      have r := ((a k).2.mp e).resolve_left (fun s => p.ne' s.2)
      exact ⟨u,Or.inr ⟨r.1,k,p,y,r.2.2,o⟩⟩

theorem complementary (u : profile v x) (J : ℝ) :
    regular (!v) x ∧ localValue J (!v) x = first J :=
  ⟨Or.inr ⟨1,by decide,_,trivial,OrbitWidth.alternating_phase u⟩,
    by rw [localValue,cross_length u,unit]⟩

theorem local_iff (w : choice J h) :
    optimal J h x ↔ flat x ∧ regular false x ∧ regular true x ∧
      localValue J false x + localValue J true x = first J + value J h := by
  constructor
  · rintro ⟨v,p⟩
    obtain ⟨u,r,e⟩ := (pointwise w).mp p
    obtain ⟨s,d⟩ := complementary u J
    refine ⟨flat_of_profile u,?_⟩
    cases v
    · exact ⟨r,s,by rw [e,show localValue J true x = first J from d,add_comm]⟩
    · exact ⟨s,r,by rw [e,show localValue J false x = first J from d]⟩
  · rintro ⟨z,r,s,e⟩
    rcases CheckerGeometry.split z with u|u
    · have d : localValue J true x = first J := (complementary u J).2
      exact ⟨false,(pointwise w).mpr ⟨u,r,by linarith only [d,e]⟩⟩
    · have d : localValue J false x = first J := (complementary u J).2
      exact ⟨true,(pointwise w).mpr ⟨u,s,by linarith only [d,e]⟩⟩

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem necessary (inv : Invariant μ) (w : choice J h) (pos : 0 < margin J B h)
    (eq : energy μ J B = reference J h) : ∀ᵐ x ∂μ, optimal J h x := by
  obtain ⟨u,r,s,d⟩ := equality inv w pos eq
  filter_upwards [u,r,s,d] with x a b c e
  exact (local_iff w).mpr ⟨a,b,c,e⟩

theorem sufficient (inv : Invariant μ) (w : choice J h)
    (u : ∀ᵐ x ∂μ, optimal J h x) (B : ℝ) : energy μ J B = reference J h := by
  have p := u.mono fun _ hx => (local_iff w).mp hx
  have z := p.mono fun _ a => a.1
  have d := no_residual z
  have n := (neutral inv z).2
  have a := (line_defect inv J false).2.mpr (p.mono fun _ h => h.2.1)
  have b := (line_defect inv J true).2.mpr (p.mono fun _ h => h.2.2.1)
  have e : (∫ x, localValue J false x + localValue J true x ∂μ) =
      ∫ _x, first J + value J h ∂μ :=
    integral_congr_ae (p.mono fun _ h => h.2.2.2)
  rw [integral_add (LineGain.integrable μ J false) (LineGain.integrable μ J true),
    integral_const,probReal_univ,one_smul] at e
  rw [physical inv,d,n]
  unfold reference gain
  unfold defect at a b
  linarith only [e,a,b]

theorem classification (inv : Invariant μ) (w : choice J h) (pos : 0 < margin J B h) :
    reference J h ≤ energy μ J B ∧
      (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x) := by
  have nn : 0 ≤ cost (pair μ) :=
    (mul_nonneg (by norm_num) (abs_nonneg _)).trans (Corners.field inv)
  exact ⟨(le_add_of_nonneg_right (mul_nonneg pos.le nn)).trans (lower inv w B),
    necessary inv w pos,fun a => sufficient inv w a B⟩

end Dipolar.CheckerLaw
