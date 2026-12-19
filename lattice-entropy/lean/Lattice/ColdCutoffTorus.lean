module

public import Lattice.ColdCutoffDecay
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Reading the shifted coefficients on the torus

The cutoff is supported inside the open cell. Thus its full Euclidean
Fourier integral equals the Fourier coefficient of its lifted torus
function. The index is negated to agree with the negative Fourier basis.
-/

@[expose] public section
noncomputable section
open Set Topology MeasureTheory UnitAddTorus
open scoped Classical BigOperators
namespace Lattice.ColdCutoff

variable {d : Type*} [Fintype d]

omit [Fintype d] in
theorem openCell_subset (b : d → ℝ) : openCell b ⊆ Wrapped.cell b := by
  intro x hx i
  exact ⟨(hx i (mem_univ i)).1,(hx i (mem_univ i)).2.le⟩

theorem cutoff_outside_cell (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {x : d → ℝ} (hx : x ∉ Wrapped.cell b) : cutoff b p x = 0 := by
  by_contra! h
  exact hx (openCell_subset b (box_inside b p (support_inside b p h)))

def lifted (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d)
    (k : UnitAddTorus d) : ℂ :=
  (cutoff b p (Wrapped.lift b k) : ℂ)*phase t (WithLp.toLp 2 (Wrapped.lift b k))

theorem character (h : d → ℤ) (x : d → ℝ) :
    mFourier h (Angular.wrap x) = phase (-Atoms.vec h) (WithLp.toLp 2 x) := by
  rw [mFourier,ContinuousMap.coe_mk]
  simp only [Angular.wrap,fourier_coe_apply]
  rw [← Complex.exp_sum]
  unfold phase
  congr 1
  rw [PiLp.inner_apply]
  simp only [Atoms.vec,WithLp.ofLp_neg,Pi.neg_apply,Real.inner_apply,
    Crystal.latticeCast,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_neg,Finset.sum_neg_distrib,
    mul_neg,neg_mul,neg_neg]
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cell_measurable (b : d → ℝ) : MeasurableSet (Wrapped.cell b) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

theorem integral_euclidean (f : (d → ℝ) → ℂ) :
    (∫ x : Eucl d, f x.ofLp) = ∫ x, f x := by
  exact (PiLp.volume_preserving_ofLp d).integral_comp
    ((WithLp.linearEquiv 2 ℝ (d → ℝ)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding) f

/-- The Fourier coefficient uses the negative index, as in the lattice
Fourier basis. -/
theorem torus_coefficient (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d) (h : d → ℤ) :
    mFourierCoeff (lifted b p t) (-h) = coefficient b p t h := by
  let f := fun x : d → ℝ => (cutoff b p x : ℂ) *
    phase t (WithLp.toLp 2 x) * phase (-Atoms.vec h) (WithLp.toLp 2 x)
  have e : coefficient b p t h = ∫ x, f x := by
    rw [coefficient_integral]
    exact integral_euclidean f
  rw [e,mFourierCoeff_eq_integral _ _ b,neg_neg]
  change (∫ x in Wrapped.cell b, mFourier h (Angular.wrap x) • lifted b p t (Angular.wrap x)) =
    ∫ x, f x
  have I : (∫ x in Wrapped.cell b, mFourier h (Angular.wrap x) • lifted b p t (Angular.wrap x)) =
      ∫ x in Wrapped.cell b, f x := by
    apply setIntegral_congr_fun (cell_measurable b)
    intro x hx
    change mFourier h (Angular.wrap x) • lifted b p t (Angular.wrap x) = f x
    rw [character,lifted,Wrapped.inverse hx]
    simp only [f,smul_eq_mul]
    ring
  rw [I,← integral_indicator (cell_measurable b)]
  congr 1
  funext x
  by_cases hx : x ∈ Wrapped.cell b
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    simp [f,cutoff_outside_cell b p hx]

#print axioms torus_coefficient

end Lattice.ColdCutoff
