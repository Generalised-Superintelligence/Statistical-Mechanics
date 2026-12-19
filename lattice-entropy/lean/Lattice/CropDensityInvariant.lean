module

public import Lattice.CropDensityEntropy

/-!
# Translation invariance and empty-set normalization of the traces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol
open Lattice.Symbol Lattice.Crystal
open Continuum.Renyi (entropy)
namespace Lattice.CropDensity

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {α : ℝ}

theorem variance_invariant (ha : Occupation a) : CropBox.Invariant (Surface.excess a) := by
  intro A m
  rw [← SiteTrace.excess_variance ha,← SiteTrace.excess_variance ha,SiteTrace.excess_translate]

theorem variance_empty (ha : Occupation a) : Surface.excess a ∅ = 0 := by
  rw [← SiteTrace.excess_variance ha,SiteTrace.excess_empty]

theorem entropy_invariant (ha : Occupation a) :
    CropBox.Invariant (SiteTrace.excess ha (entropy α)) :=
  SiteTrace.excess_translate ha _

theorem entropy_empty (ha : Occupation a) : SiteTrace.excess ha (entropy α) ∅ = 0 :=
  SiteTrace.excess_empty _ _

theorem entropyM_invariant (ha : Occupation a) (hα : 0 < α) :
    CropBox.Invariant (OuterTrace.entropyM ha hα) := by
  intro A m
  let U := InsertionLimit.exhaust (d → ℤ)
  let V := fun n => (U n).image (fun x => x+m)
  have hU : OuterTrace.Exhausts U := fun i => InsertionLimit.exhaust_eventually i
  have hV : OuterTrace.Exhausts V := by
    intro i
    filter_upwards [hU (i-m)] with n hn
    exact Finset.mem_image.mpr ⟨i-m,hn,sub_add_cancel _ _⟩
  have eq (n : ℕ) : V n \ A.image (fun x => x+m) = (U n \ A).image (fun x => x+m) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,fun h => ?_⟩,rfl⟩
      exact hn (Finset.mem_image.mpr ⟨x,h,rfl⟩)
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hu,ha⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x,hu,rfl⟩,fun h => ?_⟩
      obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp h
      exact ha (add_right_cancel hz' ▸ hz)
  have t := OuterTrace.entropyM_tendsto ha hα hV (A.image (fun x => x+m))
  refine tendsto_nhds_unique t ((OuterTrace.entropyM_tendsto ha hα hU A).congr' ?_)
  apply Eventually.of_forall
  intro n
  change (SiteTrace.trace ha (entropy α) A + SiteTrace.trace ha (entropy α) (U n \ A) -
    SiteTrace.trace ha (entropy α) (U n))/2 =
    (SiteTrace.trace ha (entropy α) (A.image (fun x => x+m)) +
      SiteTrace.trace ha (entropy α) (V n \ A.image (fun x => x+m)) -
        SiteTrace.trace ha (entropy α) (V n))/2
  rw [eq,SiteTrace.trace_translate,SiteTrace.trace_translate]
  have hv : SiteTrace.trace ha (entropy α) (V n) = SiteTrace.trace ha (entropy α) (U n) :=
    SiteTrace.trace_translate ha _ _ _
  rw [hv]

theorem entropyM_empty (ha : Occupation a) (hα : 0 < α) : OuterTrace.entropyM ha hα ∅ = 0 :=
  OuterTrace.entropyM_empty ha hα

end Lattice.CropDensity
