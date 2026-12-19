module

public import Lattice.LayerStationary
public import Lattice.TangentStep

/-!
# The intensity of an occupied site followed by a hole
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
open Lattice.LayerStationary
open Lattice.OrderCost (lower key)
open Lattice.TangentStep (rule)
namespace Lattice.LayerPair

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {σ : Measure (Layer d)} {f : RootNormal.Field D}

def absent (h : d → ℤ) : Set (Layer d) :=
  {z | 0 ∈ bits z.2 ∧ h ∉ bits z.2}

omit [Fintype d] in
theorem meas (h : d → ℤ) : MeasurableSet (absent h) :=
  (occupied 0).inter (occupied h).compl

def rate (f : RootNormal.Field D) (σ : Measure (Layer d)) (h : d → ℤ) :=
  (σ.restrict (tie f h)).real (absent h)

variable [IsFiniteMeasure σ]

/-- Count occupied roots and subtract the pairs of occupied sites.
Both endpoint marginals are the same on the tied set. -/
theorem symmetric (s : Invariant f σ) (h : d → ℤ) :
    rate f σ (-h) = rate f σ h := by
  have eq : tie f (-h) = tie f h := by ext; simp [tie]
  rw [rate,rate,eq]
  let μ := σ.restrict (tie f h)
  let E (i : d → ℤ) := {z : Layer d | i ∈ bits z.2}
  have rot (S : Set (Layer d)) (m : MeasurableSet S) : μ.real (move h ⁻¹' S) = μ.real S := by
    unfold Measure.real
    rw [← Measure.map_apply (LayerMove.move_cont h).measurable m]
    exact congrArg ENNReal.toReal (congrArg (fun v : Measure (Layer d) => v S) (s h))
  have x : move h ⁻¹' absent (-h) = E h \ (E h ∩ E 0) := by
    ext z
    simp [absent,move,E]
  have y : absent h = E 0 \ (E h ∩ E 0) := by
    ext z
    simp [absent,E]
  have z : move h ⁻¹' E 0 = E h := by ext; simp [move,E]
  have t := rot (E 0) (occupied 0)
  rw [z] at t
  have j : MeasurableSet (E h ∩ E 0) := (occupied h).inter (occupied 0)
  change μ.real (absent (-h)) = μ.real (absent h)
  rw [← rot _ (meas (-h)),x,y,measureReal_sdiff inter_subset_left j,
    measureReal_sdiff inter_subset_right j,t]

variable [LinearOrder d] {h : d → ℤ}

theorem evaluate (nz : h ≠ 0) (z : Layer d) (o : z ∈ valid f) :
    RootLayer.cost f (rule nz) z = (tie f h).indicator
      ((absent (if h ∈ lower (0 : (d → ℤ) →+ ℝ) then h else -h)).indicator
        (fun _ => (1:ℝ))) z := by
  let φ := height (f.normal z.1)
  by_cases t : φ h = 0
  · rw [indicator_of_mem (show z ∈ tie f h from t)]
    have tied : h ∈ lower φ ↔ h ∈ lower (0 : (d → ℤ) →+ ℝ) := by
      simp only [lower,key,mem_ofPred_eq,Prod.Lex.toLex_lt_toLex,map_zero,t]
      simp
    change RootIdentity.increment (rule nz) φ (bits z.2) = _
    rw [RootIdentity.increment,TangentStep.vacant]
    change (if 0 ∈ bits z.2 then TangentStep.change h (lower φ ∩ bits z.2) - 0 else 0) = _
    by_cases b : h ∈ lower (0 : (d → ℤ) →+ ℝ)
    · by_cases a : h ∈ bits z.2 <;> simp [-bit,TangentStep.change,TangentStep.opposite nz,
        tied,b,a,indicator,absent]
    · by_cases j : -h ∈ bits z.2 <;> simp [-bit,TangentStep.change,TangentStep.opposite nz,
        tied,b,j,indicator,absent]
  · rw [indicator_of_notMem (show z ∉ tie f h from t)]
    exact TangentStep.vanishes nz t o.2.1

theorem integrate (s : Invariant f σ) (o : ∀ᵐ z ∂σ, z ∈ valid f) (nz : h ≠ 0) :
    (∫ z, RootLayer.cost f (rule nz) z ∂σ) = rate f σ h := by
  have t := integral_congr_ae (μ := σ) (o.mono (evaluate nz))
  rw [integral_indicator (tie_meas f h),integral_indicator (meas _),setIntegral_const,
    smul_eq_mul,mul_one] at t
  rw [t]
  split
  · rfl
  · have eq : tie f (-h) = tie f h := by ext; simp [tie]
    simpa only [rate,eq] using symmetric s h

omit [LinearOrder d] in
theorem bound (f : RootNormal.Field D) (σ : Measure (Layer d)) [IsFiniteMeasure σ]
    (h : d → ℤ) : rate f σ h ∈ Icc (0:ℝ) (σ.real univ) := by
  rw [rate,measureReal_restrict_apply (meas h)]
  exact ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩

omit [LinearOrder d] in
theorem zero (f : RootNormal.Field D) (σ : Measure (Layer d)) : rate f σ 0 = 0 := by
  simp [rate,absent]

#print axioms integrate

end Lattice.LayerPair
