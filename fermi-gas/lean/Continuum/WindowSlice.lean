module

public import Continuum.BoxTube

/-!
# Position masks in coordinates relative to a moving window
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
namespace Continuum.WindowSlice

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {U : Set E} {a z : E}

def cut (X : Window E) (h : MeasurableSet U) : Window E :=
  ⟨X.region ∩ U,X.measurable.inter h,X.bounded.subset inter_subset_left⟩

def slice (D X : Window E) (z : E) (t : ℝ) : Window E :=
  cut X (D.measurable.preimage (show Measurable (fun x => z+t • x) by fun_prop))

def crop (D X : Window E) (z : E) (t : ℝ) : Window E :=
  cut D (move (scale X t) z).measurable

omit [FiniteDimensional ℝ E] in
theorem slice_mem (x : E) :
    x ∈ (slice D X z t).region ↔ x ∈ X.region ∧ z+t • x ∈ D.region := Iff.rfl

theorem crop_mem (x : E) (p : 0 < t) :
    x ∈ (crop D X z t).region ↔ x ∈ D.region ∧ t⁻¹ • (x-z) ∈ X.region := by
  change x ∈ D.region ∧ x-z ∈ t • X.region ↔ _
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']

theorem translate (D X : Window E) (z a : E) (p : 0 < t) :
    crop D (move X a) z t = crop D X (z+t • a) t := by
  apply Rectangles.ext
  intro x
  rw [crop_mem x p,crop_mem x p]
  change x ∈ D.region ∧ t⁻¹ • (x-z)-a ∈ X.region ↔ _
  rw [← sub_sub,smul_sub t⁻¹ (x-z),inv_smul_smul₀ p.ne']

theorem zoom (D X : Window E) (z : E) (p : 0 < t) :
    crop D X z t = move (scale (slice D X z t) t) z := by
  apply Rectangles.ext
  intro x
  rw [crop_mem x p]
  change _ ↔ x-z ∈ t • (slice D X z t).region
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne',slice_mem,smul_inv_smul₀ p.ne',add_sub_cancel,and_comm]

theorem energy (D Γ X : Window E) (z : E) (p : 0 < t) (h : 0 < α) :
    value α (crop D X z t) (scale Γ r) =
      value α (slice D X z t) (scale Γ (r*t)) := by
  have e : scale (scale Γ r) t = scale Γ (r*t) := by
    apply Rectangles.ext
    intro x
    change x ∈ t • r • Γ.region ↔ x ∈ (r*t) • Γ.region
    rw [smul_smul,mul_comm]
  rw [zoom D X z p,TraceExcess.move h,ScalarChange.dilation p.ne' h,e]

theorem scaled (D X : Window E) (z : E) (t r : ℝ) :
    crop D (scale X r) z t = crop D X z (t*r) := by
  apply Rectangles.ext
  intro x
  change x ∈ D.region ∧ x-z ∈ t • r • X.region ↔ x ∈ D.region ∧ x-z ∈ (t*r) • X.region
  rw [smul_smul]

theorem constant (s : ∀ x ∈ X.region, z+t • x ∈ D.region ↔ z ∈ D.region)
    (Γ : Window E) (h : 0 < α) :
    value α (slice D X z t) Γ = D.region.indicator (fun _ => value α X Γ) z := by
  by_cases i : z ∈ D.region
  · have k : slice D X z t = X := Rectangles.ext (fun x =>
      ⟨fun j => j.1,fun j => ⟨j,(s x j).mpr i⟩⟩)
    rw [k,indicator_of_mem i]
  have k : (slice D X z t).region = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x j => i ((s x j.1).mp j.2))
  rw [indicator_of_notMem i,TraceExcess.void h k]

end Continuum.WindowSlice
