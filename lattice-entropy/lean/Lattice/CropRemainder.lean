module

public import Lattice.CropDensity
public import Lattice.WarmFixed
public import Continuum.TraceExcess

/-!
# The two entropy remainders after subtraction of the variance term
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol
open Lattice.Symbol Lattice.Crystal
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.WidthOperator
open Continuum.GraphWindow (Patch)
open Continuum.GraphWeights (Partition)
open Lattice.Atoms (region)
namespace Lattice.CropRemainder

variable {d : Type*} [Fintype d] {e : UnitAddTorus d → ℝ}
  {μ α T : ℝ} {D : Set (d → ℝ)} {S : Finset (Patch (region D))}

def q (me : Measurable e) (μ α T : ℝ) (A : Finset (d → ℤ)) : ℝ :=
  SiteTrace.excess (Cooling.valid me μ T) (entropy α) A -
    weight α * Surface.excess (Cooling.occupation e μ T) A

def m (me : Measurable e) (μ : ℝ) {α : ℝ} (hα : 0 < α) (T : ℝ)
    (A : Finset (d → ℤ)) : ℝ :=
  OuterTrace.entropyM (Cooling.valid me μ T) hα A -
    weight α * Surface.excess (Cooling.occupation e μ T) A

def coefficient (e : UnitAddTorus d → ℝ) (μ α T : ℝ) (A : Partition S) : ℝ :=
  WarmBoundary.B (Cooling.occupation e μ T) (entropy α) A -
    weight α * WarmBoundary.B (Cooling.occupation e μ T) LayerTransfer.variance A

theorem subextensive_sub_mul {q₁ q₂ : Finset (d → ℤ) → ℝ}
    (h₁ : CropBox.Subextensive q₁) (h₂ : CropBox.Subextensive q₂) (c : ℝ) :
    CropBox.Subextensive (fun A => q₁ A-c*q₂ A) := by
  intro w hw
  simpa only [sub_div,mul_div_assoc,mul_zero,sub_zero] using (h₁ w hw).sub ((h₂ w hw).const_mul c)

theorem invariant_sub_mul {q₁ q₂ : Finset (d → ℤ) → ℝ}
    (h₁ : CropBox.Invariant q₁) (h₂ : CropBox.Invariant q₂) (c : ℝ) :
    CropBox.Invariant (fun A => q₁ A-c*q₂ A) := by
  intro A t
  simp only
  rw [h₁,h₂]

theorem q_invariant (me : Measurable e) (μ α T : ℝ) :
    CropBox.Invariant (q me μ α T) :=
  invariant_sub_mul (CropDensity.entropy_invariant (Cooling.valid me μ T))
    (CropDensity.variance_invariant (Cooling.valid me μ T)) (weight α)

theorem m_invariant (me : Measurable e) (μ T : ℝ) (hα : 0 < α) :
    CropBox.Invariant (m me μ hα T) :=
  invariant_sub_mul (CropDensity.entropyM_invariant (Cooling.valid me μ T) hα)
    (CropDensity.variance_invariant (Cooling.valid me μ T)) (weight α)

theorem q_empty (me : Measurable e) (μ α T : ℝ) : q me μ α T ∅ = 0 := by
  rw [q,CropDensity.entropy_empty,CropDensity.variance_empty (Cooling.valid me μ T),mul_zero,sub_zero]

theorem m_empty (me : Measurable e) (μ T : ℝ) (hα : 0 < α) : m me μ hα T ∅ = 0 := by
  rw [m,CropDensity.entropyM_empty,CropDensity.variance_empty (Cooling.valid me μ T),mul_zero,sub_zero]

theorem q_subextensive (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (ht : 0 < T) :
    CropBox.Subextensive (q me μ α T) := by
  obtain ⟨_,_,u,v,hu,hv,hr⟩ := WarmSmooth.thermal_data (μ := μ) he ht
  exact subextensive_sub_mul (CropDensity.entropy_subextensive (Cooling.valid me μ T) hα hu hv hr)
    (CropDensity.variance_subextensive (Cooling.valid me μ T)) (weight α)

theorem m_subextensive (me : Measurable e) (he : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (hα : 0 < α) (ht : 0 < T) :
    CropBox.Subextensive (m me μ hα T) := by
  obtain ⟨_,_,u,v,hu,hv,hr⟩ := WarmSmooth.thermal_data (μ := μ) he ht
  exact subextensive_sub_mul (CropDensity.entropyM_subextensive (Cooling.valid me μ T) hα hu hv hr)
    (CropDensity.variance_subextensive (Cooling.valid me μ T)) (weight α)

end Lattice.CropRemainder
