module

public import Lattice.LayerLive

/-!
# Translation invariance along every tied lattice direction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.LocalRule (view)
open Lattice.RootBits Lattice.RootMix Lattice.RootMark Lattice.RootLayer
open Lattice.RootNormal (height)
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.Crystal Lattice.ConvexSample
open Lattice.RootNormal Lattice.RootPlane Lattice.RootSide
open Lattice.RootIdentity (Split)
open Lattice.LayerMove (move)
open Lattice.RootProfile (Ordered)
open Lattice.RootIntegral (sigma)
namespace Lattice.LayerStationary

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}

variable (f : RootNormal.Field D)

def tie (h : d → ℤ) : Set (Layer d) := {z | height (f.normal z.1) h = 0}

theorem tie_meas (h : d → ℤ) : MeasurableSet (tie f h) :=
  measurableSet_eq_fun (height_meas (f.measurable.comp measurable_fst) h) measurable_const

omit [Fintype d] in
theorem split_move {φ : (d → ℤ) →+ ℝ} {P : Pattern d} {h : d → ℤ}
    (t : φ h = 0) (s : Split φ (bits P)) : Split φ (bits (fun i => P (h+i))) := by
  obtain ⟨⟨i,ei,yi⟩,j,ej,nj⟩ := LayerLive.both s
  by_cases k : h ∈ bits P
  · refine ⟨j-h,by simp [ej,t],?_⟩
    simpa [bit] using (show ¬ (j ∈ bits P ↔ h ∈ bits P) from fun u => nj (u.mpr k))
  · refine ⟨i-h,by simp [ei,t],?_⟩
    simpa [bit] using (show ¬ (i ∈ bits P ↔ h ∈ bits P) from fun u => k (u.mp yi))

theorem shifted {h : d → ℤ} {z : Layer d} (t : z ∈ tie f h) (v : z ∈ valid f) :
    move h z ∈ valid f := by
  refine ⟨v.1,?_,split_move t v.2.2⟩
  intro i j lt y
  have e : height (f.normal z.1) i < height (f.normal z.1) j := lt
  exact v.2.1 (h+i) (h+j) (by simp only [map_add,add_lt_add_iff_left]; exact e) y

theorem unchanged (h : d → ℤ) :
    move h ⁻¹' (tie f h ∩ valid f) = tie f h ∩ valid f := by
  ext z
  constructor
  · rintro ⟨t,y⟩
    have tn : move h z ∈ tie f (-h) := by
      change height (f.normal z.1) (-h) = 0
      rw [map_neg,show height (f.normal z.1) h = 0 from t,neg_zero]
    have eq : move (-h) (move h z) = z := by simp [move]
    exact ⟨t,eq ▸ shifted f tn y⟩
  · rintro ⟨t,y⟩
    exact ⟨t,shifted f t y⟩

theorem retain (l : Limit a p ν C) {i h : d → ℤ}
    (u : ∀ z ∈ tie f h, height (f.normal z.1) i = 0) :
    (((ν : Measure (State X d)).restrict (LayerMove.live i)).map (proj p)).restrict
      (tie f h ∩ valid f) = (sigma ν p f).restrict (tie f h) := by
  have mp := proj_meas l.iso.continuous.measurable
  have ms := (tie_meas f h).inter (valid_meas f)
  rw [sigma,Measure.restrict_restrict (tie_meas f h),
    Measure.restrict_map mp ms,Measure.restrict_map mp ms,
    Measure.restrict_restrict (mp ms)]
  apply congrArg (Measure.map (proj p))
  apply Measure.restrict_congr_set
  filter_upwards [LayerLive.all_tied l f] with z hz
  change (proj p z ∈ tie f h ∩ valid f ∧ z ∈ LayerMove.live i) ↔ proj p z ∈ tie f h ∩ valid f
  exact ⟨And.left,fun b => ⟨b,hz b.2.2.2 i (u _ b.1)⟩⟩

def Invariant (σ : Measure (Layer d)) :=
  ∀ h, (σ.restrict (tie f h)).map (move h) = σ.restrict (tie f h)

theorem stationary (l : Limit a p ν C) : Invariant f (sigma ν p f) := by
  intro h
  have r := retain f l (h := h) (i := h) (fun _ t => t)
  have s := retain f l (h := h) (i := -h) (fun z t => by
    rw [map_neg,show height (f.normal z.1) h = 0 from t,neg_zero])
  rw [LayerMove.transport l h,Measure.restrict_map (LayerMove.move_cont h).measurable
    ((tie_meas f h).inter (valid_meas f)),unchanged,r] at s
  exact s

#print axioms stationary

end Lattice.LayerStationary
