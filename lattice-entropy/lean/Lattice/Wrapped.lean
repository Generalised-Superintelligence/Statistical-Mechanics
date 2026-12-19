module

public import Lattice.Angular

/-!
# A Fermi sea in one period cell

Only small translations need to fit inside the cell. At larger
displacements we use periodicity and the finite mass bound.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular
namespace Lattice.Wrapped

variable {d : Type*} [Fintype d] {S : Set (UnitAddTorus d)} {Γ : Set (d → ℝ)} {b : d → ℝ}

theorem loss_eq (m : MeasurableSet S) (x : EuclideanSpace ℝ d) :
    deficit (spectrum (filled S)) x = loss volume S (rotate x) := by
  have j : Integrable (fun t => filled S t * filled S (t + rotate x)) :=
    (sea m).integral.mul_bdd (c := 1) (valid (sea m) (rotate x)).meas.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg ((sea m).bounds _).1]; exact ((sea m).bounds _).2)
  have k : MeasurableSet (leave S (rotate x)) := m.diff (m.preimage (by fun_prop))
  rw [deficit_formula (sea m),← integral_sub (sea m).square j,loss,
    ← mul_one (volume.real _),← smul_eq_mul,← integral_indicator_const (1:ℝ) k]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    by_cases z : t ∈ S <;> by_cases k : t+rotate x ∈ S <;>
      simp [filled,leave,indicator,z,k,add_comm (rotate x) t]

def cell (b : d → ℝ) := {x : d → ℝ | ∀ i, x i ∈ Ioc (b i) (b i + 1)}

def lift (b : d → ℝ) (t : UnitAddTorus d) : d → ℝ := (measurableEquivPiIoc b t).1

def block (b : d → ℝ) (Γ : Set (d → ℝ)) := lift b ⁻¹' Γ

omit [Fintype d] in
theorem measurable (b : d → ℝ) (m : MeasurableSet Γ) : MeasurableSet (block b Γ) :=
  m.preimage (measurable_subtype_coe.comp (measurableEquivPiIoc b).measurable)

omit [Fintype d] in
theorem inverse {x : d → ℝ} (p : x ∈ cell b) : lift b (wrap x) = x :=
  congrArg Subtype.val ((measurableEquivPiIoc b).apply_symm_apply ⟨x,p⟩)

theorem volume_cell (b : d → ℝ) (m : MeasurableSet S) :
    volume.real S = volume.real (cell b ∩ (wrap ⁻¹' S)) := by
  rw [← mul_one (volume.real S),← smul_eq_mul,← integral_indicator_const (1 : ℝ) m,
    integral_preimage _ b]
  have h : Measurable (wrap (d := d)) := Measurable.of_eval fun i =>
    AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  change (∫ x in cell b, (wrap ⁻¹' S).indicator (fun _ => (1 : ℝ)) x) = _
  rw [integral_indicator_const _ (m.preimage h),smul_eq_mul,mul_one,Measure.real,
    Measure.restrict_apply (m.preimage h),inter_comm]
  rfl

theorem local_loss (m : MeasurableSet Γ) (sub : Γ ⊆ cell b) (v : d → ℝ)
    (inside : ∀ x ∈ Γ, v+x ∈ cell b) :
    loss volume (block b Γ) (wrap v) = loss volume Γ v := by
  have j := measurable b m
  have eq : cell b ∩ (wrap ⁻¹' leave (block b Γ) (wrap v)) = leave Γ v := by
    ext x
    change (x ∈ cell b ∧ lift b (wrap x) ∈ Γ ∧ lift b (wrap v + wrap x) ∉ Γ) ↔ _
    rw [← Angular.add]
    constructor
    · rintro ⟨p,q,l⟩
      rw [inverse p] at q
      rw [inverse (inside _ q)] at l
      exact ⟨q,l⟩
    rintro ⟨q,l⟩
    rw [inverse (sub q),inverse (inside _ q)]
    exact ⟨sub q,q,l⟩
  unfold loss
  have k : MeasurableSet (leave (block b Γ) (wrap v)) := j.diff (j.preimage (by fun_prop))
  rw [volume_cell b k,eq]

end Lattice.Wrapped
