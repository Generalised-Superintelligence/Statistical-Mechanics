module
public import Lattice.LevelIntegralCore
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelIntegral

variable {d : Type*} [Fintype d]

local instance productHaar : (volume : Measure (E d × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (E d)) (volume : Measure ℝ)

local instance horizontalAction : AddAction (d → ℤ) (E d × ℝ) :=
  AddAction.compHom _ horizontal

local instance horizontalMeasurable : MeasurableConstVAdd (d → ℤ) (E d × ℝ) where
  measurable_const_vadd _ := measurable_const.add measurable_id

def bandMeasure (f : E d → ℝ) (ε : ℝ) : Measure (E d × ℝ) :=
  volume.restrict (band f ε)

theorem band_translation_invariant {f : E d → ℝ} (hf : Continuous f)
    (hper : Periodic f) (ε : ℝ) : VAddInvariantMeasure (d → ℤ) (E d × ℝ) (bandMeasure f ε) := by
  refine ⟨?_⟩
  intro m S hS
  change bandMeasure f ε ((fun p => horizontal m + p) ⁻¹' S) = bandMeasure f ε S
  have hmeas : Measurable (fun p : E d × ℝ => horizontal m + p) :=
    measurable_const.add measurable_id
  have hb := band_measurable f hf ε
  have hpre : (fun p => horizontal m + p) ⁻¹' band f ε = band f ε :=
    Set.ext fun p => band_shift hper p m
  unfold bandMeasure
  rw [Measure.restrict_apply (hS.preimage hmeas), Measure.restrict_apply hS]
  calc
    volume ((fun p => horizontal m + p) ⁻¹' S ∩ band f ε) =
        volume ((fun p => horizontal m + p) ⁻¹' (S ∩ band f ε)) := by
          rw [Set.preimage_inter, hpre]
    _ = volume (S ∩ band f ε) :=
      (measurePreserving_add_left volume (horizontal m)).measure_preimage
        (hS.inter hb).nullMeasurableSet

theorem domain_of_unique {f : E d → ℝ} {ε : ℝ} (hf : Continuous f) (hper : Periodic f)
    {S : Set (E d × ℝ)} (hS : MeasurableSet S) (hsubset : S ⊆ band f ε)
    (hu : ∀ p ∈ band f ε, ∃! m : d → ℤ, horizontal m + p ∈ S) :
    IsAddFundamentalDomain (d → ℤ) S (bandMeasure f ε) := by
  refine ⟨hS.nullMeasurableSet, ?_, ?_⟩
  · have hb : ∀ᵐ p ∂bandMeasure f ε, p ∈ band f ε :=
      ae_restrict_mem (band_measurable f hf ε)
    exact hb.mono fun p hp => (hu p hp).exists
  · intro a b hab
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    intro x hx hy
    rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hx hy
    have hxb : x ∈ band f ε := by
      have hh : horizontal (-a) + x ∈ band f ε := hsubset hx
      exact (band_shift hper x (-a)).mp hh
    exact hab (neg_injective ((hu x hxb).unique hx hy))

theorem cell_finite (f : E d → ℝ) (ε : ℝ) :
    volume (cellBand f ε) < ⊤ := by
  have h : cellBand f ε ⊆ (Icc (0 : E d) 1) ×ˢ (Icc (-ε) ε) := by
    intro p hp
    constructor
    · constructor
      · intro i
        exact (hp.1 i (mem_univ i)).1
      · intro i
        exact (hp.1 i (mem_univ i)).2.le
    · exact ⟨(neg_lt_of_abs_lt hp.2.2).le, (lt_of_abs_lt hp.2.2).le⟩
  exact (measure_mono h).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)

theorem periodic_integral {f : E d → ℝ} {ε : ℝ} (hf : Continuous f)
    (hper : Periodic f) {S : Set (E d × ℝ)} (hS : MeasurableSet S)
    (hs : S ⊆ band f ε)
    (hu : ∀ p ∈ band f ε, ∃! m : d → ℤ, horizontal m + p ∈ S)
    (F : E d → ℝ) (hF : Measurable F) (perF : Periodic F)
    (rangeF : ∀ x, F x ∈ Icc 0 1) :
    IntegrableOn (fun p : E d × ℝ => F p.1) S ∧
      (∫ p in S, F p.1) = ∫ p in cellBand f ε, F p.1 := by
  let _ : VAddInvariantMeasure (d → ℤ) (E d × ℝ) (bandMeasure f ε) :=
    band_translation_invariant hf hper ε
  have hUsubset : cellBand f ε ⊆ band f ε := fun p hp => hp.2
  have hUdom := domain_of_unique hf hper (cell_measurable f hf ε) hUsubset
    (fun p hp => cell_unique hper hp)
  have hSdom := domain_of_unique hf hper hS hs hu
  let F' : E d × ℝ → ℝ := fun p => F p.1
  have hperiod : ∀ (m : d → ℤ) (p : E d × ℝ), F' (m +ᵥ p) = F' p := by
    intro m p
    change F (latticeCast m + p.1) = F p.1
    rw [add_comm, perF]
  have hU : IntegrableOn F' (cellBand f ε) := by
    apply IntegrableOn.of_bound (cell_finite f ε) (hF.comp measurable_fst).aestronglyMeasurable 1
    exact Eventually.of_forall (fun p => by
      change |F p.1| ≤ 1
      rw [abs_of_nonneg (rangeF p.1).1]
      exact (rangeF p.1).2)
  have hUr : IntegrableOn F' (cellBand f ε) (bandMeasure f ε) := hU.restrict
  have hSr := (hSdom.integrableOn_iff hUdom hperiod).mpr hUr
  have hEq := hSdom.setIntegral_eq hUdom hperiod
  have hrestrS : (bandMeasure f ε).restrict S = volume.restrict S :=
    Measure.restrict_restrict_of_subset hs
  have hrestrU : (bandMeasure f ε).restrict (cellBand f ε) = volume.restrict (cellBand f ε) :=
    Measure.restrict_restrict_of_subset hUsubset
  rw [IntegrableOn, hrestrS] at hSr
  rw [hrestrS, hrestrU] at hEq
  exact ⟨hSr, hEq⟩

end Lattice.LevelIntegral
