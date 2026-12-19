module

public import Continuum.WindowSlice

/-!
# Integrability of translated entropy measurements
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped Classical Pointwise ENNReal NNReal
open Continuum.Band (Window move)
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin tube)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Rectangles (cell box)
open Continuum.WindowSlice (slice crop cut)
namespace Continuum.SliceContinuity

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

theorem translate (D Γ X : Window E) (z : E) (t : ℝ) (p : 0 < α) :
    value α (crop D X z t) Γ = value α (slice D (scale X t) z 1) Γ := by
  have k : crop D X z t = move (slice D (scale X t) z 1) z := by
    apply Rectangles.ext
    intro x
    change x ∈ D.region ∧ x-z ∈ (scale X t).region ↔ x-z ∈ (slice _ _ _ _).region
    rw [WindowSlice.slice_mem,one_smul,add_sub_cancel,and_comm]
  rw [k,TraceExcess.move p]

theorem change (h : Variation D A) (X : Window E) (z y : E) :
    volume.real (symmDiff (slice D X z 1).region (slice D X y 1).region) ≤ A*‖y-z‖ := by
  let T := TubeVariation.changeSet D.region (y-z)
  have k : volume ((fun x => x+z) ⁻¹' T) = volume T := measure_preimage_add_right _ _ _
  have u : volume T ≠ ∞ := by
    have b : volume ((fun x => x+(y-z)) ⁻¹' D.region) = volume D.region :=
      measure_preimage_add_right _ _ _
    exact ne_of_lt ((measure_mono symmDiff_subset_union).trans_lt
      (measure_union_le _ _ |>.trans_lt (by
        rw [b]
        exact ENNReal.add_lt_top.mpr ⟨Band.finite D,Band.finite D⟩)))
  have q := h (y-z)
  rw [TubeVariation.identity] at q
  calc
    _ ≤ volume.real ((fun x => x+z) ⁻¹' T) := by
      apply measureReal_mono _ (k.trans_ne u)
      intro x
      simp only [mem_symmDiff,WindowSlice.slice_mem,one_smul,mem_preimage,T,TubeVariation.changeSet,
        show z+x+(y-z) = y+x by rw [add_comm z x,add_assoc,add_sub_cancel,add_comm],add_comm x z]
      tauto
    _ = volume.real T := congrArg ENNReal.toReal k
    _ ≤ _ := q

theorem continuous (h : Variation D A) (p : 0 < α) (X Γ : Window E) (t : ℝ) :
    Continuous (fun z => value α (crop D X z t) Γ) := by
  simp_rw [translate D Γ X _ t p]
  let W := scale X t
  obtain ⟨s,e,K,_,b⟩ := TraceModulus.holder W Γ p
  have l : scale Γ 1 = Γ := by cases Γ; simp [scale]
  apply continuous_iff_continuousAt.mpr
  intro z
  have i : Continuous (fun y => K * (A*‖z-y‖)^s) :=
    continuous_const.mul ((Real.continuous_rpow_const e.1.le).comp
      (continuous_const.mul (continuous_const.sub continuous_id).norm))
  have u := i.tendsto z
  rw [sub_self,norm_zero,mul_zero,Real.zero_rpow e.1.ne',mul_zero] at u
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => dist_nonneg) ?_
  intro y
  have v := b (X := slice D W y 1) (Y := slice D W z 1) inter_subset_left
    inter_subset_left (r := 1) le_rfl (change h W y z)
  rw [l,one_pow,one_pow,mul_one] at v
  dsimp only
  rw [Real.dist_eq]
  exact v

theorem support (D X Γ : Window E) (p : 0 < α) (t : ℝ) :
    Function.support (fun z => value α (crop D X z t) Γ) ⊆ D.region - (scale X t).region := by
  intro z k
  by_contra w
  apply k
  apply TraceExcess.void p
  exact eq_empty_iff_forall_notMem.mpr (fun x j => w ⟨x,j.1,x-z,j.2,by abel⟩)

theorem integrable (h : Variation D A) (p : 0 < α) (X Γ : Window E) (t : ℝ) :
    Integrable (fun z => value α (crop D X z t) Γ) :=
  (continuous h p X Γ t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (D.bounded.sub (scale X t).bounded).isCompact_closure
      ((support D X Γ p t).trans subset_closure))

end Continuum.SliceContinuity
