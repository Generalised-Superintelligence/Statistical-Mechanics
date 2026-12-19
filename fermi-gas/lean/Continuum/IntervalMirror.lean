module

public import Continuum.IntervalTransport

/-!
# Reflection symmetry of interval samples

Frequency modulation transports translated spatial windows. Reflection of
a band centered at zero preserves that band, while reflection of half-open
spatial intervals changes only their endpoint convention.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical Pointwise
open Continuum.Band (Window Dom kernel move)
open Continuum.IntervalShells (segment)
open Continuum.IntervalTransport (sample scaling transport)
open Continuum.ScaledMixed (scale)
open Continuum.RoundWindow (reference)
open Continuum.ResolventPath (res)

namespace Continuum.IntervalMirror

theorem kernel_congr {D X Γ : Window ℝ}
    (h : D.region =ᵐ[(volume : Measure ℝ)] X.region) :
    kernel Γ D = kernel Γ X := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  change ⟪kernel Γ D f,f⟫_ℂ = ⟪kernel Γ X f,f⟫_ℂ
  rw [Band.diagonal,Band.diagonal,setIntegral_congr_set h]

theorem sample_congr {D D' X X' Γ : Window ℝ} (z : ℝ)
    (hD : D.region =ᵐ[(volume : Measure ℝ)] D'.region)
    (hX : X.region =ᵐ[(volume : Measure ℝ)] X'.region) :
    sample D X Γ z = sample D' X' Γ z := by
  have h : SignedDuality.weightOf X Γ = SignedDuality.weightOf X' Γ := by
    apply TraceWeight.unique (SignedDuality.represents X Γ)
    rw [kernel_congr hX]
    exact SignedDuality.represents X' Γ
  simp only [sample, h, kernel_congr hD]

/-- Modulation on the fixed frequency window, viewed as an isometry
equivalence. Its inverse is the opposite modulation. -/
def modulation (Γ : Window ℝ) (a : ℝ) : Dom Γ ≃ₗᵢ[ℂ] Dom Γ :=
  LinearIsometryEquiv.ofSurjective
    ⟨(ShiftedBand.mode Γ a).toLinearMap, PhaseModulation.isometry a⟩
    (fun f => ⟨ShiftedBand.mode Γ (-a) f, by
      change ShiftedBand.mode Γ a (ShiftedBand.mode Γ (-a) f) = f
      exact ShiftedBand.inverse Γ a f⟩)

private theorem modulation_intertwine (Γ D : Window ℝ) (a : ℝ) (x : Dom Γ) :
    modulation Γ a (kernel Γ (move D a) x) =
      kernel Γ D (modulation Γ a x) := by
  change ShiftedBand.mode Γ a (kernel Γ (move D a) x) =
    kernel Γ D (ShiftedBand.mode Γ a x)
  rw [← ShiftedBand.conjugate Γ D a]
  simp only [comp_apply]
  exact (ShiftedBand.unit Γ a).2 _

/-- Simultaneous translation of both spatial windows preserves the sample. -/
theorem translation {z : ℝ} (hz : -1 < z) (D X Γ : Window ℝ) (a : ℝ) :
    sample D X Γ z = sample (move D a) (move X a) Γ z := by
  symm
  refine transport (modulation Γ a) (SignedDuality.represents _ Γ)
    (SignedDuality.represents X Γ) (modulation_intertwine Γ X a) ?_
    (PencilBound.invertible (SignedDuality.effect _ _) hz)
    (PencilBound.invertible (SignedDuality.effect D Γ) hz)
  intro x
  rw [smul_apply,smul_apply,← modulation_intertwine Γ D a]
  exact map_smul_of_tower (ShiftedBand.mode Γ a) z _

theorem reference_reflect : scale (reference ℝ) (-1) = reference ℝ := by
  apply IntervalTransport.ext
  ext x
  change (∃ y ∈ Metric.ball (0 : ℝ) 1, (-1:ℝ)*y = x) ↔ x ∈ Metric.ball (0 : ℝ) 1
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [Metric.mem_ball,Real.dist_eq] using hy
  · intro hx
    refine ⟨-x,?_,by ring⟩
    simpa [Metric.mem_ball,Real.dist_eq] using hx

/-- After reflection and translation, the half-open convention changes
only on a null set. -/
theorem segment_mirror_ae (a b c : ℝ) :
    (move (scale (segment a b) (-1)) c).region =ᵐ[(volume : Measure ℝ)]
      (segment (c-b) (c-a)).region := by
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ c-b by simp [ae_iff],
    show ∀ᵐ x : ℝ ∂volume, x ≠ c-a by simp [ae_iff]] with x hb ha
  change (∃ y ∈ Ico a b, (-1:ℝ)*y = x-c) ↔ x ∈ Ico (c-b) (c-a)
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨by linarith [hy.2], lt_of_le_of_ne (by linarith [hy.1]) ha⟩
  · intro hx
    refine ⟨c-x,⟨by linarith [hx.2],?_⟩,by ring⟩
    exact lt_of_le_of_ne (by linarith [hx.1]) (by
      intro h
      exact hb (by linarith))

/-- Reflection around c/2 sends both intervals to their reflected intervals. -/
theorem mirror {z : ℝ} (hz : -1 < z) (a b x y c : ℝ) :
    sample (segment a b) (segment x y) (reference ℝ) z =
      sample (segment (c-b) (c-a)) (segment (c-y) (c-x)) (reference ℝ) z := by
  have h := scaling hz (show (-1:ℝ) ≠ 0 by norm_num) (segment a b) (segment x y) (reference ℝ)
  rw [reference_reflect] at h
  refine h.trans ((translation hz _ _ _ c).trans ?_)
  exact sample_congr z (segment_mirror_ae a b c) (segment_mirror_ae x y c)

/-- Reflection about the center of the full interval preserves it and
exchanges its two half-windows. This also applies to the exterior pair. -/
theorem full_mirror {r z : ℝ} (hz : -1 < z) (x y : ℝ) :
    sample (segment 0 (2*r)) (segment x y) (reference ℝ) z =
      sample (segment 0 (2*r)) (segment (2*r-y) (2*r-x)) (reference ℝ) z := by
  simpa only [sub_self,sub_zero] using mirror hz 0 (2*r) x y (2*r)

theorem halves {r z : ℝ} (hz : -1 < z) :
    sample (segment 0 (2*r)) (segment 0 r) (reference ℝ) z =
      sample (segment 0 (2*r)) (segment r (2*r)) (reference ℝ) z := by
  simpa only [sub_zero,show 2*r-r = r by ring] using full_mirror (r := r) hz 0 r

theorem exterior {r z : ℝ} (hz : -1 < z) (s : ℝ) :
    sample (segment 0 (2*r)) (segment (-s) 0) (reference ℝ) z =
      sample (segment 0 (2*r)) (segment (2*r) (2*r+s)) (reference ℝ) z := by
  simpa only [sub_zero,sub_neg_eq_add] using full_mirror (r := r) hz (-s) 0

#print axioms mirror
#print axioms halves
#print axioms exterior

end Continuum.IntervalMirror
