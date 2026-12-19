module

public import Lattice.FlowRelativeMatrix
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! A quantitative modulus for changing the occupation symbol. -/

@[expose] public section
noncomputable section
open Set Matrix MeasureTheory UnitAddTorus
open scoped Classical ComplexOrder MatrixOrder
open Lattice.Crystal Lattice.Symbol
open Continuum.Renyi
namespace Lattice.FlowRelative

variable {d : Type*} [Fintype d] {a b : UnitAddTorus d → ℝ}

def distance (a b : UnitAddTorus d → ℝ) : ℝ := ∫ t, |a t-b t|

theorem distance_nonneg (a b : UnitAddTorus d → ℝ) : 0 ≤ distance a b :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem coeff_bound (ha : Occupation a) (hb : Occupation b) (h : d → ℤ) :
    ‖coeff a h-coeff b h‖ ≤ distance a b := by
  unfold coeff mFourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_sub (Gram.integrable_entry ha h) (Gram.integrable_entry hb h)]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((Gram.integrable_entry ha h).sub (Gram.integrable_entry hb h)).norm
    (ha.integral.sub hb.integral).abs
  intro t
  change ‖mFourier (-h) t * (a t:ℂ) - mFourier (-h) t * (b t:ℂ)‖ ≤ |a t-b t|
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (Gram.bounded _ _)

theorem trace_bound_of_control {α q K : ℝ} (hα : 0 < α) (hq : q ∈ Ioo (0:ℝ) 1)
    (control : Continuum.EntropyBudget.Controlled α q K)
    (ha : Occupation a) (hb : Occupation b) (E : Finset (d → ℤ)) :
    |SiteTrace.trace ha (entropy α) E - SiteTrace.trace hb (entropy α) E| ≤
      K*((E.card:ℝ)*((E.card:ℝ)*distance a b)^q) := by
  classical
  let A := compression (coeff a) E
  let B := compression (coeff b) E
  have H := matrix_bound hα hq control A B
    (Gram.positive ha E).isHermitian (Gram.positive hb E).isHermitian
    (SiteTrace.eigenvalue_mem ha E) (SiteTrace.eigenvalue_mem hb E)
    (distance_nonneg a b) (fun i j => coeff_bound ha hb (j.1-i.1))
  simpa only [SiteTrace.trace,Fintype.card_coe] using H

theorem trace_bound {α : ℝ} (hα : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ C > 0, ∀ {d : Type*} [Fintype d]
      {a b : UnitAddTorus d → ℝ} (ha : Occupation a) (hb : Occupation b)
      (E : Finset (d → ℤ)),
      |SiteTrace.trace ha (entropy α) E-SiteTrace.trace hb (entropy α) E| ≤
        C*((E.card:ℝ)*((E.card:ℝ)*distance a b)^q) := by
  obtain ⟨q,hq,K,hK,control⟩ := Continuum.EntropyBudget.control hα
  refine ⟨q,hq,K+1,by positivity,?_⟩
  intro d hd a b ha hb E
  exact (trace_bound_of_control hα hq control ha hb E).trans
    (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (distance_nonneg a b)) _)))

def scalarMat (x : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => x

theorem scalarMat_hermitian (x : ℝ) : (scalarMat x).IsHermitian := by
  ext i j
  simp [scalarMat]

theorem scalarMat_eigen (x : ℝ) (i : Fin 1) :
    (scalarMat_hermitian x).eigenvalues i = x := by
  have H := (scalarMat_hermitian x).trace_eq_sum_eigenvalues
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [Matrix.trace,Fin.sum_univ_one,Matrix.diag,scalarMat] at H
  exact Complex.ofReal_inj.mp H.symm

theorem scalar_bound_of_control {α q K : ℝ} (hα : 0 < α) (hq : q ∈ Ioo (0:ℝ) 1)
    (control : Continuum.EntropyBudget.Controlled α q K)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |entropy α x-entropy α y| ≤ K*|x-y|^q := by
  have H := matrix_bound hα hq control (scalarMat x) (scalarMat y)
    (scalarMat_hermitian x) (scalarMat_hermitian y)
    (fun i => by rw [scalarMat_eigen]; exact hx) (fun i => by rw [scalarMat_eigen]; exact hy)
    (abs_nonneg (x-y)) (fun i j => by
      simp only [scalarMat,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; rfl)
  simpa only [scalarMat_eigen,Fin.sum_univ_one,Fintype.card_fin,Nat.cast_one,one_mul] using H

theorem entropy_integrable {α : ℝ} (hα : 0 < α) (ha : Occupation a) :
    Integrable (fun t => entropy α (a t)) := by
  obtain ⟨q,C,hq,hC,H⟩ := Continuum.Renyi.admissible hα
  have hm : Measurable (fun t => entropy α (a t)) := by
    unfold entropy
    split
    · exact (ha.meas.mul ha.meas.log).neg.sub
        ((measurable_const.sub ha.meas).mul (measurable_const.sub ha.meas).log)
    · exact ((ha.meas.pow_const _).add ((measurable_const.sub ha.meas).pow_const _)).log.div_const _
  refine (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (H _ (ha.bounds t)).1]
  exact (H _ (ha.bounds t)).2.trans
    (mul_le_of_le_one_right hC (Real.rpow_le_one (ha.bounds t).1 (ha.bounds t).2 hq.le))

omit [Fintype d] in
theorem abs_diff_le_one (ha : Occupation a) (hb : Occupation b) (t : UnitAddTorus d) :
    |a t-b t| ≤ 1 := abs_le.mpr ⟨by linarith [(ha.bounds t).1,(hb.bounds t).2],
      by linarith [(ha.bounds t).2,(hb.bounds t).1]⟩

theorem bulk_bound_of_control {α q K : ℝ} (hα : 0 < α) (hq : q ∈ Ioo (0:ℝ) 1)
    (hK : 0 ≤ K) (control : Continuum.EntropyBudget.Controlled α q K)
    (ha : Occupation a) (hb : Occupation b) :
    |(∫ t, entropy α (a t))-(∫ t, entropy α (b t))| ≤ K*(distance a b)^q := by
  have hfi := (ha.integral.sub hb.integral).abs
  have hm : Measurable (fun t => |a t-b t|^q) :=
    (continuous_abs.measurable.comp (ha.meas.sub hb.meas)).pow_const q
  have hgi : Integrable (fun t => |a t-b t|^q) := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (abs_diff_le_one ha hb t) hq.1.le
  have hj := (Real.concaveOn_rpow hq.1.le hq.2.le).le_map_integral
    (Real.continuous_rpow_const hq.1.le).continuousOn isClosed_Ici
    (ae_of_all _ fun t => show |a t-b t| ∈ Ici (0:ℝ) from abs_nonneg _) hfi hgi
  rw [← integral_sub (entropy_integrable hα ha) (entropy_integrable hα hb)]
  calc
    _ ≤ ∫ t, |entropy α (a t)-entropy α (b t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, K*|a t-b t|^q := integral_mono
      ((entropy_integrable hα ha).sub (entropy_integrable hα hb)).abs (hgi.const_mul K)
      (fun t => scalar_bound_of_control hα hq control (ha.bounds t) (hb.bounds t))
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hj hK

theorem excess_bound {α : ℝ} (hα : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ C > 0, ∀ {d : Type*} [Fintype d]
      {a b : UnitAddTorus d → ℝ} (ha : Occupation a) (hb : Occupation b)
      (E : Finset (d → ℤ)),
      |SiteTrace.excess ha (entropy α) E-SiteTrace.excess hb (entropy α) E| ≤
        C*(1+(E.card:ℝ))^2*(distance a b)^q := by
  obtain ⟨q,hq,K,hK,control⟩ := Continuum.EntropyBudget.control hα
  refine ⟨q,hq,K+1,by positivity,?_⟩
  intro d hd a b ha hb E
  have ht := trace_bound_of_control hα hq control ha hb E
  have hb' := bulk_bound_of_control hα hq hK control ha hb
  let n : ℝ := E.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hD := distance_nonneg a b
  have hnq : n^q ≤ 1+n := by
    by_cases h : n ≤ 1
    · exact (Real.rpow_le_one hn h hq.1.le).trans (by linarith)
    · calc
        _ ≤ n^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hq.2.le
        _ = n := Real.rpow_one _
        _ ≤ 1+n := by linarith
  change |SiteTrace.trace ha (entropy α) E-n*(∫ t, entropy α (a t))-
    (SiteTrace.trace hb (entropy α) E-n*(∫ t, entropy α (b t)))| ≤ _
  rw [show (SiteTrace.trace ha (entropy α) E-n*(∫ t, entropy α (a t))-
      (SiteTrace.trace hb (entropy α) E-n*(∫ t, entropy α (b t)))) =
    (SiteTrace.trace ha (entropy α) E-SiteTrace.trace hb (entropy α) E) -
      n*((∫ t, entropy α (a t))-(∫ t, entropy α (b t))) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg hn]
  calc
    _ ≤ K*(n*(n*distance a b)^q)+n*(K*(distance a b)^q) :=
      add_le_add ht (mul_le_mul_of_nonneg_left hb' hn)
    _ = K*(n*n^q+n)*(distance a b)^q := by rw [Real.mul_rpow hn hD]; ring
    _ ≤ K*(1+n)^2*(distance a b)^q := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD _)
      apply mul_le_mul_of_nonneg_left _ hK
      nlinarith only [mul_le_mul_of_nonneg_left hnq hn]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD _)
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

#print axioms trace_bound
#print axioms excess_bound

end Lattice.FlowRelative
