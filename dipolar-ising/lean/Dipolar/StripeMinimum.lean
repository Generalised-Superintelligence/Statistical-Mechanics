module

public import Dipolar.StripeEnergy

/-!
# Classification within the axial class and periodic attainment

The axial class includes arbitrary stationary mixtures in which the
chosen direction may depend on the sample. No conditional ergodic
decomposition is needed. Each admissible phase has positive mass in
an explicitly constructed invariant probability measure.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Function
open Dipolar.Stationary Dipolar.StripeEnergy Dipolar.StripeLaw Dipolar.StripeGeometry
open Dipolar.AxialSum (along)
open Dipolar.PlaneEnergy (energy)
open Dipolar.Board (rotate Phase coord)
open Dipolar.PlaneKernel (Site)

namespace Dipolar.StripeMinimum

variable {μ : Measure Config} [IsProbabilityMeasure μ] {J B : ℝ} {h k : ℕ}

theorem cost_int (μ : Measure Config) [IsProbabilityMeasure μ] (J : ℝ) (v : Bool) :
    Integrable (localValue J v) μ :=
  (SiteEnergy.integrable false J (LineGain.meas_length v)).const_mul _

theorem line (inv : Invariant μ) (J : ℝ) (v : Bool) :
    (∫ x, localValue J v x ∂μ) ≤ lineEnergy μ J v ∧
    ((∫ x, localValue J v x ∂μ) = lineEnergy μ J v ↔ ∀ᵐ x ∂μ, CheckerBound.regular v x) :=
  SiteEnergy.line_lemma false J (inv (along v 1)) bit_meas

theorem axial (inv : Invariant μ) (w : LinePhase.band false J h) (z : ∀ᵐ x ∂μ, flat x) :
    reference J h ≤ energy μ J 0 ∧
    (energy μ J 0 = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x) := by
  obtain ⟨a,r⟩ := line inv J false
  obtain ⟨b,s⟩ := line inv J true
  let f := fun x => localValue J false x + localValue J true x - value J h
  have i : Integrable (fun x => localValue J false x + localValue J true x) μ :=
    (cost_int μ J false).add (cost_int μ J true)
  have int : Integrable f μ := i.sub (integrable_const _)
  have p : 0 ≤ᵐ[μ] f := z.mono fun _ hx => sub_nonneg.mpr (local_bound w hx)
  have n : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae p
  have e : (∫ x, f x ∂μ) =
      (∫ x, localValue J false x ∂μ) + (∫ x, localValue J true x ∂μ) - value J h := by
    unfold f
    rw [integral_sub i (integrable_const _),integral_add (cost_int μ J false) (cost_int μ J true)]
    simp
  have q : (∫ x, f x ∂μ) = 0 ↔ ∀ᵐ x ∂μ, localValue J false x + localValue J true x =
      value J h := by
    rw [integral_eq_zero_iff_of_nonneg_ae p int]
    simp [Filter.EventuallyEq,f,sub_eq_zero]
  have g := physical inv J 0
  rw [no_residual z,zero_mul,sub_zero,add_zero] at g
  unfold reference
  refine ⟨by linarith only [g,n,a,b,e],?_,?_⟩
  · intro eq
    have t := q.mp (by linarith only [g,a,b,eq,e,n])
    have m := r.mp (by linarith only [g,a,b,eq,e,n])
    have l := s.mp (by linarith only [g,a,b,eq,e,n])
    filter_upwards [z,m,l,t] with x i j k o
    exact (local_iff w).mpr ⟨i,j,k,o⟩
  · intro u
    have v := u.mono fun _ hx => (local_iff w).mp hx
    have m := r.mpr (v.mono fun _ hx => hx.2.1)
    have l := s.mpr (v.mono fun _ hx => hx.2.2.1)
    have t := q.mpr (v.mono fun _ hx => hx.2.2.2)
    linarith only [g,m,l,t,e]

theorem sufficient (inv : Invariant μ) (w : LinePhase.band false J h)
    (u : ∀ᵐ x ∂μ, optimal J h x) (B : ℝ) : energy μ J B = reference J h := by
  have e := (axial inv w (u.mono fun _ hx => ((local_iff w).mp hx).1)).2.mpr u
  simpa only [energy,neutral inv u,mul_zero,sub_zero] using e

def orbitLaw (p : 0 < k) (v : Bool) := (UniformRun.law k).map (sample p v)

variable (p : 0 < k)

theorem probability (v : Bool) : IsProbabilityMeasure (orbitLaw p v) := by
  let _ := UniformRun.probability p
  exact ⟨by rw [orbitLaw,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem stationary (v : Bool) : Invariant (orbitLaw p v) := by
  intro a
  let R := rotate p ^ coord v a
  have e : (shift a) ∘ (sample p v) = sample p v ∘ R :=
    funext (StripeGeometry.translate p v a)
  refine ⟨(shift a).measurable,?_⟩
  unfold orbitLaw
  rw [Measure.map_map (shift a).measurable (measurable_of_countable _),e,
    ← Measure.map_map (measurable_of_countable _) (CheckerMinimum.permutes R).measurable,
    (CheckerMinimum.permutes R).map_eq]

theorem support (v : Bool) :
    ∀ᵐ x ∂orbitLaw p v, ∃ y, sample p v y = x := by
  have e := (Set.finite_range (sample p v)).measurableSet
  exact (ae_map_iff (measurable_of_countable _).aemeasurable e).mpr
    (Eventually.of_forall fun y => mem_range_self y)

theorem orbit_atom (v : Bool) (y : Phase k) :
    0 < (orbitLaw p v).real {sample p v y} := by
  let _ := probability p v
  rw [measureReal_def]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  rw [orbitLaw,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  refine lt_of_lt_of_le ?_ (measure_mono
    (show {y} ⊆ sample p v ⁻¹' {sample p v y} from singleton_subset_iff.mpr rfl))
  rw [UniformRun.law,smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

theorem tied (w : LinePhase.band false J h) (t : LinePhase.tie false J h k)
    (v : Bool) (B : ℝ) : energy (orbitLaw p v) J B = reference J h := by
  let _ := probability p v
  apply sufficient (stationary p v) w _ B
  filter_upwards [support p v] with x hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨k,p,t,v,y,rfl⟩

theorem atom {x : Config} (w : LinePhase.band false J h) (u : optimal J h x) (B : ℝ) :
    ∃ ν : Measure Config, IsProbabilityMeasure ν ∧ Invariant ν ∧
      energy ν J B = reference J h ∧ 0 < ν.real {x} := by
  obtain ⟨k,t,r,v,y,rfl⟩ := u
  exact ⟨_,probability t v,stationary t v,tied t w r v B,orbit_atom t v y⟩

theorem exists_pattern (w : LinePhase.band false J h) : ∃ x, optimal J h x :=
  ⟨sample w.1 false (UniformRun.first w.1,false),h,w.1,Or.inl rfl,false,_,rfl⟩

end Dipolar.StripeMinimum
