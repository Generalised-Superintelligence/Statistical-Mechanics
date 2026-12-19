module

public import Lattice.ColdRefineMeanIntegral
public import Lattice.ColdTelescope

/-!
# Uniform finite-basis testing of a mean rank expansion

A coordinate projection makes the finite partial diagonal the full
trace of a two-sided rank expansion. Its operator norm is at most one,
so the bound is independent of the partial sum.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier (Torus basis)
open Lattice.ColdTelescope (Operator tr Finite word)
namespace Lattice.ColdRefine

universe u
variable {d : Type u} [Fintype d]

def partialDiag (Q : Finset (d → ℤ)) (U V : Operator (Torus d)) :
    Operator (Torus d) →L[ℂ] ℂ :=
  ∑ j ∈ Q, innerSL ℂ (basis d j) ∘L U ∘L
    ContinuousLinearMap.apply ℂ (Torus d) (V (basis d j))

theorem partial_apply (Q : Finset (d → ℤ)) (U V D : Operator (Torus d)) :
    partialDiag Q U V D = ∑ j ∈ Q, ⟪basis d j,(U*D*V) (basis d j)⟫_ℂ := by
  simp only [partialDiag,sum_apply,comp_apply,innerSL_apply_apply,apply_apply,mul_apply_eq_comp]

theorem partial_rank_bound {I : Type*} {x y : I → d → ℤ} {c : I → ℂ}
    {D : Operator (Torus d)} (hc : Summable fun i => ‖c i‖)
    (hs : HasSum (fun i => c i • rankOne ℂ (basis d (x i)) (basis d (y i))) D)
    (Q : Finset (d → ℤ)) {U V : Operator (Torus d)} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖partialDiag Q U V D‖ ≤ ∑' i, ‖c i‖ := by
  have hx : ∀ i, ‖basis d (x i)‖ ≤ 1 := fun i => ((basis d).orthonormal.norm_eq_one _).le
  have hy : ∀ i, ‖basis d (y i)‖ ≤ 1 := fun i => ((basis d).orthonormal.norm_eq_one _).le
  let P := ColdProjection.proj Q
  have hP : ‖P‖ ≤ 1 := ColdProjection.proj_bound Q
  have h := ColdTelescope.rank_sandwich (basis d) hc hx hy hs (P*U) V
  have e := h.tsum_eq
  simp only [mul_apply_eq_comp, P, ColdProjection.proj_inner] at e
  have eq : (∑' j : d → ℤ,
      if j ∈ Q then ⟪basis d j,U (D (V (basis d j)))⟫_ℂ else 0) =
        partialDiag Q U V D := by
    rw [partial_apply,tsum_eq_sum (s := Q) (fun j hj => ite_eq_right hj)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [ite_eq_left hj,mul_apply_eq_comp]
  rw [eq] at e
  have b := ColdTelescope.rank_context_tsum_bound hc hx hy (V*(P*U))
    (ColdTelescope.mul_contract hV (ColdTelescope.mul_contract hP hU))
  rw [e]
  simpa only [mul_apply_eq_comp] using b

/-- Any mean of an integrable operator family inherits every finite
diagonal test bound valid for all pairwise differences of the family. -/
theorem partial_mean_bound (F : (d → ℝ) → Operator (Torus d))
    (hF : IntegrableOn F unitCell volume) {K : ℝ}
    (h : ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      ∃ (I : Type u) (x y : I → d → ℤ) (c : I → ℂ),
        Summable (fun i => ‖c i‖) ∧ (∑' i, ‖c i‖) ≤ K ∧
        HasSum (fun i => c i • rankOne ℂ (basis d (x i)) (basis d (y i))) (F θ-F φ))
    (θ : d → ℝ) (hθ : θ ∈ unitCell)
    (Q : Finset (d → ℤ)) {U V : Operator (Torus d)} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖partialDiag Q U V (F θ - ∫ φ in unitCell, F φ)‖ ≤ K := by
  let := ColdAverage.cell_finite (d:=d)
  let T := partialDiag Q U V
  have hg : IntegrableOn (fun φ => F θ-F φ) unitCell volume := (integrable_const _).sub hF
  have mean : (∫ φ in unitCell, F θ-F φ) = F θ - ∫ φ in unitCell, F φ := by
    rw [integral_sub (integrable_const _) hF,setIntegral_const,Measure.real,unitCell_volume,
      ENNReal.toReal_one,one_smul]
  change ‖T (F θ - ∫ φ in unitCell, F φ)‖ ≤ K
  rw [← mean,← T.integral_comp_comm hg]
  have hn := norm_integral_le_of_norm_le_const (μ := volume.restrict unitCell) (C := K)
    (f := fun φ => T (F θ-F φ)) ?_
  · simpa [Measure.real,unitCell_volume] using hn
  · filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with φ hφ
    obtain ⟨I,x,y,c,hc,hK,hs⟩ := h θ hθ φ hφ
    exact (partial_rank_bound hc hs Q hU hV).trans hK

end Lattice.ColdRefine
#print axioms Lattice.ColdRefine.partial_mean_bound
