module

public import Lattice.ColdFrameWave
public import Lattice.ActiveTube

/-!
# Averaging a sampled frame by the fundamental-domain identity
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace Pointwise Classical
open Lattice.Crystal Lattice.ConvexSample
namespace Lattice.ColdFrame

variable {d : Type*} [Fintype d]

local instance latticeAddAction : AddAction (d → ℤ) (d → ℝ) :=
  AddAction.compHom _ latticeCast

local instance latticeMeasurableTranslation : MeasurableConstVAdd (d → ℤ) (d → ℝ) where
  measurable_const_vadd _ := measurable_const.add measurable_id

local instance latticeTranslationInvariant :
    VAddInvariantMeasure (d → ℤ) (d → ℝ) (volume : Measure (d → ℝ)) where
  measure_preimage_vadd n _ hS :=
    (measurePreserving_add_left volume (latticeCast n)).measure_preimage hS.nullMeasurableSet

private theorem unitCell_domain :
    IsAddFundamentalDomain (d → ℤ) (unitCell : Set (d → ℝ)) := by
  apply IsAddFundamentalDomain.mk'
  · exact (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet
  · intro x
    refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
    · intro i _
      change ((↑(-⌊x i⌋) : ℝ) + x i) ∈ Set.Ico 0 1
      rw [Int.cast_neg, neg_add_eq_sub]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one _)⟩
    · intro m hm
      funext i
      have hv := hm i (Set.mem_univ i)
      change ((↑(m i) : ℝ) + x i) ∈ Set.Ico 0 1 at hv
      have hf := Int.floor_eq_zero_iff.mpr hv
      rw [add_comm, Int.floor_add_intCast] at hf
      exact eq_neg_of_add_eq_zero_right hf

private theorem cell_meas : MeasurableSet (unitCell : Set (d → ℝ)) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

variable {D : Set (d → ℝ)}

/-- The weighted fundamental-domain identity for the actual sampled sets. -/
theorem sampled_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (bnd : Bornology.IsBounded D) (L : ℝ) (m : MeasurableSet (L • D))
    (f : (d → ℝ) → F) (hf : IntegrableOn f (L • D)) :
    (∫ θ in unitCell, ∑ i : sites bnd L θ, f (latticeCast i.val + θ)) =
      ∫ x in L • D, f x := by
  obtain ⟨S,hS⟩ := ActiveTube.candidate_set (L • D) (bnd.smul₀ L)
  let g := (L • D).indicator f
  have hi : Integrable g := (integrable_indicator_iff m).mpr hf
  have hj (i : d → ℤ) : IntegrableOn (fun θ => g (latticeCast i + θ)) unitCell :=
    (((measurePreserving_add_left volume (latticeCast i)).integrable_comp
      hi.aestronglyMeasurable).mpr hi).integrableOn
  have support (θ : d → ℝ) (hθ : θ ∈ unitCell) (i : d → ℤ) (hn : i ∉ S) :
      g (latticeCast i + θ) = 0 := by
    apply indicator_of_notMem
    exact fun h => hn (hS i θ ((ActiveTube.unit_bound θ hθ).trans (by norm_num)) h)
  have onCell (θ : d → ℝ) (hθ : θ ∈ unitCell) :
      (∑ i : sites bnd L θ, f (latticeCast i.val + θ)) =
      ∑ i ∈ S, g (latticeCast i + θ) := by
    rw [Finset.sum_coe_sort (sites bnd L θ) (fun i => f (latticeCast i + θ))]
    have e : sites bnd L θ = S.filter (fun i => latticeCast i + θ ∈ L • D) := by
      ext i
      rw [sampled bnd L θ hθ i,Finset.mem_filter]
      exact ⟨fun p => ⟨hS i θ ((ActiveTube.unit_bound θ hθ).trans (by norm_num)) p,p⟩,And.right⟩
    rw [e,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [setIntegral_congr_fun cell_meas onCell,integral_finsetSum S (fun i _ => hj i),
    ← integral_indicator m]
  have avg := (unitCell_domain (d := d)).integral_eq_tsum'' g hi
  rw [avg]
  symm
  apply tsum_eq_sum
  intro i hn
  exact (setIntegral_congr_fun cell_meas (fun θ hθ => support θ hθ i hn)).trans (by simp)

variable (W : Continuum.Band.Window (E d))

def weak (f g : Continuum.Band.Dom W) (x : d → ℝ) : ℂ :=
  ⟪f,wave W x⟫_ℂ * ⟪wave W x,g⟫_ℂ

theorem weak_measurable (f g : Continuum.Band.Dom W) : Measurable (weak W f g) := by
  unfold weak
  have h : (fun x => ⟪f,wave W x⟫_ℂ) = fun x => conj ⟪wave W x,f⟫_ℂ := by
    funext x; exact (inner_conj_symm _ _).symm
  have left : Measurable (fun x : d → ℝ => ⟪f,wave W x⟫_ℂ) := by
    rw [h]
    exact (Complex.continuous_conj.measurable.comp (pair_measurable W f))
  exact left.mul (pair_measurable W g)

theorem weak_norm (f g : Continuum.Band.Dom W) (x : d → ℝ) :
    ‖weak W f g x‖ ≤ ‖f‖ * ‖g‖ * volume.real W.region := by
  rw [weak,norm_mul,← wave_norm_sq W x,pow_two]
  calc
    _ ≤ (‖f‖ * ‖wave W x‖) * (‖wave W x‖ * ‖g‖) :=
      mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem weak_integrable (S : Set (d → ℝ)) (bd : Bornology.IsBounded S)
    (f g : Continuum.Band.Dom W) : IntegrableOn (weak W f g) S := by
  let : IsFiniteMeasure ((volume : Measure (d → ℝ)).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bd.measure_lt_top⟩
  exact (integrable_const (μ := volume.restrict S) (‖f‖ * ‖g‖ * volume.real W.region)).mono'
    (weak_measurable W f g).aestronglyMeasurable
    (ae_of_all _ fun x => weak_norm W f g x)

/-- Weak average of finite frames, before the spatial change of units. -/
theorem frame_average (bnd : Bornology.IsBounded D) (L : ℝ) (m : MeasurableSet (L • D))
    (f g : Continuum.Band.Dom W) :
    (∫ θ in unitCell, ⟪f,R W (sites bnd L θ) θ g⟫_ℂ) =
      ∫ x in L • D, weak W f g x := by
  have eq : (fun θ => ⟪f,R W (sites bnd L θ) θ g⟫_ℂ) =
      (fun θ => ∑ i : sites bnd L θ, weak W f g (latticeCast i.val+θ)) := by
    funext θ
    exact weak_frame W (sites bnd L θ) θ f g
  rw [eq]
  exact sampled_average bnd L m (weak W f g) (weak_integrable W _ (bnd.smul₀ L) f g)

end Lattice.ColdFrame
#print axioms Lattice.ColdFrame.frame_average
