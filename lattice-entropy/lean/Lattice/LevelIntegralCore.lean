module
public import Lattice.LevelBand
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.FundamentalDomain
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelIntegral

variable {d : Type*} [Fintype d]

def cellBand (f : E d → ℝ) (ε : ℝ) : Set (E d × ℝ) :=
  {p | p.1 ∈ unitCell ∧ p ∈ band f ε}

def horizontal : (d → ℤ) →+ (E d × ℝ) where
  toFun m := (latticeCast m, 0)
  map_zero' := by simp
  map_add' a b := by simp

theorem cell_measurable (f : E d → ℝ) (hf : Continuous f) (ε : ℝ) :
    MeasurableSet (cellBand f ε) := by
  have hu : MeasurableSet (unitCell : Set (E d)) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico
  have hb : MeasurableSet (band f ε) :=
    (isOpen_lt (hf.comp continuous_fst).abs continuous_const).measurableSet.inter
      (isOpen_lt continuous_snd.abs continuous_const).measurableSet
  exact (hu.preimage measurable_fst).inter hb

theorem band_measurable (f : E d → ℝ) (hf : Continuous f) (ε : ℝ) :
    MeasurableSet (band f ε) :=
  (isOpen_lt (hf.comp continuous_fst).abs continuous_const).measurableSet.inter
    (isOpen_lt continuous_snd.abs continuous_const).measurableSet

omit [Fintype d] in
theorem band_shift {f : E d → ℝ} {ε : ℝ} (hf : Periodic f)
    (p : E d × ℝ) (m : d → ℤ) :
    horizontal m + p ∈ band f ε ↔ p ∈ band f ε := by
  change (|f (latticeCast m + p.1)| < ε ∧ |0 + p.2| < ε) ↔ _
  rw [add_comm (latticeCast m), hf, zero_add]
  rfl

omit [Fintype d] in
theorem unitCell_unique (x : E d) :
    ∃! m : d → ℤ, latticeCast m + x ∈ unitCell := by
  refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
  · intro i _
    change ((↑(-⌊x i⌋) : ℝ) + x i) ∈ Ico 0 1
    rw [Int.cast_neg, neg_add_eq_sub]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),
      sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one _)⟩
  · intro m hm
    funext i
    have hv := hm i (mem_univ i)
    change ((↑(m i) : ℝ) + x i) ∈ Ico 0 1 at hv
    have hh := Int.floor_eq_zero_iff.mpr hv
    rw [add_comm, Int.floor_add_intCast] at hh
    exact eq_neg_of_add_eq_zero_right hh

omit [Fintype d] in
theorem cell_unique {f : E d → ℝ} {ε : ℝ} (hf : Periodic f)
    {p : E d × ℝ} (hp : p ∈ band f ε) :
    ∃! m : d → ℤ, horizontal m + p ∈ cellBand f ε := by
  obtain ⟨m, hm, hunique⟩ := unitCell_unique p.1
  refine ⟨m, ⟨hm, (band_shift hf p m).mpr hp⟩, ?_⟩
  intro k hk
  exact hunique k hk.1

theorem swap_band {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}
    (h : Swap f ε H) {p : E d × ℝ} (hp : p ∈ band f ε) :
    H p ∈ band f ε := by
  have hp' : p ∈ band f (2*ε) := ⟨hp.1.trans (by linarith [h.positive]),
    hp.2.trans (by linarith [h.positive])⟩
  change |f (H p).1| < ε ∧ |(H p).2| < ε
  rw [h.first p hp', h.second p hp']
  exact ⟨hp.2,hp.1⟩

theorem narrow_band {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}
    (h : Swap f ε H) : band f ε ⊆ band f (2*ε) := by
  intro p hp
  exact ⟨hp.1.trans (by linarith [h.positive]), hp.2.trans (by linarith [h.positive])⟩

theorem image_mem_iff {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}
    (h : Swap f ε H) {p : E d × ℝ} (hp : p ∈ band f ε) :
    p ∈ H '' cellBand f ε ↔ H p ∈ cellBand f ε := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [h.involutive q (narrow_band h hq.2)]
  · intro hp'
    exact ⟨H p,hp',h.involutive p (narrow_band h hp)⟩

theorem image_unique {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}
    (h : Swap f ε H) {p : E d × ℝ} (hp : p ∈ band f ε) :
    ∃! m : d → ℤ, horizontal m + p ∈ H '' cellBand f ε := by
  have heq : ∀ m : d → ℤ, horizontal m + p ∈ H '' cellBand f ε ↔
      horizontal m + H p ∈ cellBand f ε := by
    intro m
    rw [image_mem_iff h ((band_shift h.periodic p m).mpr hp)]
    rw [add_comm (horizontal m)]
    change H (p + (latticeCast m, 0)) ∈ _ ↔ _
    rw [h.equivariant p (narrow_band h hp) m]
    rw [show (latticeCast m, (0 : ℝ)) = horizontal m from rfl, add_comm (H p)]
  simp_rw [heq]
  exact cell_unique h.periodic (swap_band h hp)

theorem cell_derivative {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}
    (h : Swap f ε H) :
    ∀ p ∈ cellBand f ε, HasFDerivWithinAt H (fderiv ℝ H p) (cellBand f ε) p := by
  intro p hp
  exact ((h.smooth p (narrow_band h hp.2)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt

theorem cell_injective {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}
    (h : Swap f ε H) : InjOn H (cellBand f ε) := by
  intro p hp q hq eq
  rw [← h.involutive p (narrow_band h hp.2), ← h.involutive q (narrow_band h hq.2), eq]

end Lattice.LevelIntegral
