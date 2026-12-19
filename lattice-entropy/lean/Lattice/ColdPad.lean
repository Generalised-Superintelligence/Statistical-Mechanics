module

public import Lattice.ColdDecay
public import Lattice.ColdMatrix

/-!
# A padded lattice projection on a common frequency space
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
open Lattice.ColdRank
open Lattice.LatticeFourier (Torus basis)
open Lattice.Symbol
open UnitAddTorus
open Lattice.ColdCutoff (cutoff phase lifted)
open Lattice.ColdDecay (c)
open Continuum.Multipliers (Acts)
namespace Lattice.ColdPad

variable {d : Type*} [Fintype d] {r : ℝ}
variable (b : d → ℝ) (p : 0 < r)

/-- A smooth padding, modulated by the sampling shift. -/
def amp (t : d → ℝ) := lifted b p (WithLp.toLp 2 t)

omit [Fintype d] in
theorem lift_measurable (b : d → ℝ) : Measurable (Wrapped.lift b) :=
  measurable_subtype_coe.comp (measurableEquivPiIoc b).measurable

theorem amp_measurable (t : d → ℝ) : Measurable (amp b p t) := by
  have m := (ColdCutoff.cutoff_smooth b p).continuous.measurable.comp (lift_measurable b)
  have j : Continuous (fun x : d → ℝ => phase (WithLp.toLp 2 t) (WithLp.toLp 2 x)) := by
    unfold phase
    fun_prop
  exact m.complex_ofReal.mul (j.measurable.comp (lift_measurable b))

theorem amp_norm (t : d → ℝ) (k : UnitAddTorus d) :
    ‖amp b p t k‖ = cutoff b p (Wrapped.lift b k) := by
  unfold amp lifted phase
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ColdCutoff.cutoff_range b p _).1]

theorem amp_le (t : d → ℝ) (k : UnitAddTorus d) : ‖amp b p t k‖ ≤ 1 :=
  (amp_norm b p t k).trans_le (ColdCutoff.cutoff_range b p _).2

def modulation (t : d → ℝ) : Torus d →L[ℂ] Torus d :=
  (Continuum.Multipliers.exists_map volume (amp_measurable b p t) (amp_le b p t)).choose

theorem applies (t : d → ℝ) : Acts (modulation b p t) (amp b p t) :=
  (Continuum.Multipliers.exists_map volume (amp_measurable b p t) (amp_le b p t)).choose_spec

theorem norm_bound (t : d → ℝ) : ‖modulation b p t‖ ≤ 1 :=
  Continuum.Multipliers.bound (applies b p t) zero_le_one (ae_of_all _ (amp_le b p t))

def row (t : d → ℝ) (m : d → ℤ) := modulation b p t (basis d m)

def frame (A : Finset (d → ℤ)) (t : d → ℝ) : Torus d →L[ℂ] Torus d :=
  ∑ i ∈ A, rankOne ℂ (row b p t i) (row b p t i)

theorem row_ae (t : d → ℝ) (j : d → ℤ) :
    row b p t j =ᵐ[volume] fun k => amp b p t k * mFourier (-j) k := by
  unfold row
  rw [LatticeFourier.basis_apply]
  filter_upwards [applies b p t (mFourierLp 2 (-j)),coeFn_mFourierLp 2 (-j)] with k u v
  rw [u,v]

theorem fourier (t : d → ℝ) (i j : d → ℤ) :
    ⟪basis d i,row b p t j⟫_ℂ = c b p t (i-j) := by
  rw [LatticeFourier.basis_apply,L2.inner_def,ColdDecay.c,← ColdCutoff.torus_coefficient]
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 (-i),row_ae b p t j] with k a m
  rw [a,m,RCLike.inner_apply,smul_eq_mul,← mFourier_neg,neg_neg,neg_neg,
    sub_eq_add_neg,mFourier_add]
  unfold amp
  ring

theorem diagonal (t u : d → ℝ) :
    modulation b p t ∘L (modulation b p t).adjoint =
      modulation b p u ∘L (modulation b p u).adjoint := by
  have E (v : d → ℝ) : Acts (modulation b p v ∘L (modulation b p v).adjoint)
      (fun k => ((cutoff b p (Wrapped.lift b k))^2 : ℝ)) := by
    have a := applies b p v
    apply Continuum.Multipliers.congr
      (Continuum.Multipliers.product a
        (Continuum.Multipliers.adj a (amp_measurable b p v) (amp_le b p v)))
    refine ae_of_all _ fun k => ?_
    simp only [Pi.mul_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,amp_norm]
  exact Continuum.Multipliers.unique (E t) (E u)

theorem full_sum (t : d → ℝ) (i j : d → ℤ) :
    HasSum (fun m => c b p t (i-m) * conj (c b p t (j-m)))
      ⟪basis d i,modulation b p 0 ((modulation b p 0).adjoint (basis d j))⟫_ℂ := by
  rw [← comp_apply,← diagonal b p t 0,comp_apply,← adjoint_inner_left]
  refine ((basis d).hasSum_inner_mul_inner _ _).congr_fun fun m => ?_
  rw [adjoint_inner_left,adjoint_inner_right,← fourier,← fourier,inner_conj_symm]
  rfl

#print axioms full_sum

end Lattice.ColdPad
