module

public import Lattice.ColdSpectral
public import Lattice.ColdSpectralRank
public import Lattice.ColdAverage
public import Lattice.ColdRefineGrid

@[expose] public section

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open ContinuousLinearMap InnerProductSpace Set MeasureTheory
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.LatticeFourier (Torus basis)
open Continuum.RankBound (Cost)

namespace Lattice.ColdSpectral

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A rank expansion with a finite power cost is a summable
trace-class expansion. -/
theorem traceClass_of_cost {A : H →L[ℂ] H} {q M : ℝ} (h : Cost A q M) : TraceClass A := by
  obtain ⟨ι,w,x,y,p,_,_⟩ := h
  have hs : Summable (fun i => ‖(w i:ℂ)‖) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.pos _)] using p.finite
  exact traceClass_of_rank hs p.left p.right p.expansion

variable {d : Type*} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}

theorem sample_traceClass (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (L : ℝ) (θ : d → ℝ) :
    TraceClass (ColdSurface.sample b p bnd L θ) := by
  unfold ColdSurface.sample
  rw [← ColdRefine.frame_eq]
  exact traceClass_finite_frame _

theorem mean_traceClass (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (op : IsOpen D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (L : ℝ) (hL : 1 ≤ L) :
    TraceClass (ColdAverage.mean b p bnd L) := by
  obtain ⟨M,hM,H⟩ := ColdAverage.uniform b p bnd op smooth
    (q := 1) zero_lt_one le_rfl
  have hzero : (0 : d → ℝ) ∈ unitCell := by
    intro i _
    exact ⟨le_rfl,zero_lt_one⟩
  have hA := sample_traceClass b p bnd L 0
  have hB := traceClass_of_cost (H L hL 0 hzero)
  have t := traceClass_sub hA hB
  rwa [sub_sub_cancel] at t

theorem refined_traceClass (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (θ : d → ℝ) (hθ : θ ∈ unitCell) :
    TraceClass (ColdRefine.refined b p bnd L N θ) := by
  rw [← ColdRefine.refined_frame b p bnd L hN θ hθ]
  exact traceClass_finite_frame _

#print axioms sample_traceClass
#print axioms mean_traceClass
#print axioms refined_traceClass

end Lattice.ColdSpectral
