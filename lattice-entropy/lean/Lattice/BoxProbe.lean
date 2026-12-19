module

public import Lattice.Wrapped
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# A single cubical Fermi sea with no missing Fourier coefficients
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus Real
open scoped Classical Lattice.Symbol
open Lattice.Symbol (coeff filled)
open Lattice.Wrapped (block cell)
open Lattice.Angular (wrap)
namespace Lattice.BoxProbe

variable {d : Type*} [Fintype d] {a : ℝ}

def box (d : Type*) (a : ℝ) := univ.pi fun _ : d => Ioc 0 a

def sea (d : Type*) (a : ℝ) : Set (UnitAddTorus d) := block 0 (box d a)

def phase (n : ℤ) : ℂ := 2 * (π:ℂ) * Complex.I * n

def arc (a : ℝ) (n : ℤ) := ∫ x in Ioc (0:ℝ) a, Complex.exp (phase n * x)

theorem measurable (d : Type*) [Countable d] (a : ℝ) : MeasurableSet (sea d a) :=
  Wrapped.measurable 0 (.pi Set.countable_univ fun _ _ => measurableSet_Ioc)

theorem arc_ne (p : 0 < a) (r : Irrational a) (n : ℤ) : arc a n ≠ 0 := by
  rw [arc,← intervalIntegral.integral_of_le p.le]
  by_cases k : n = 0
  · simp [k,phase,p.ne']
  have core : 2 * (π:ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have c : phase n ≠ 0 := mul_ne_zero core (by exact_mod_cast k)
  rw [integral_exp_mul_complex c,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  apply div_ne_zero _ c
  apply sub_ne_zero.mpr
  rw [Ne,Complex.exp_eq_one_iff]
  rintro ⟨m,e⟩
  apply (r.intCast_mul k).ne_int m
  have t : (n:ℂ) * a = m := by
    apply mul_left_cancel₀ core
    rw [← mul_assoc,← phase,e,mul_comm]
  exact_mod_cast t

theorem coefficient (a : ℝ) (u : a ≤ 1) (h : d → ℤ) :
    coeff (filled (sea d a)) h = ∏ i, arc a (-h i) := by
  have inside : box d a ⊆ cell 0 := fun _ t i =>
    ⟨(t i (mem_univ _)).1,by simpa using ((t i (mem_univ _)).2.trans u)⟩
  have mc : MeasurableSet (cell (0 : d → ℝ)) :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have mb : MeasurableSet (box d a) :=
    .pi Set.countable_univ fun _ _ => measurableSet_Ioc
  let F (x : d → ℝ) := ∏ i, Complex.exp (phase (-h i) * x i)
  rw [coeff,mFourierCoeff_eq_integral _ _ 0]
  change (∫ x in cell 0, mFourier (-h) (wrap x) • (filled (sea d a) (wrap x) : ℂ)) = _
  have eq : (∫ x in cell 0, mFourier (-h) (wrap x) • (filled (sea d a) (wrap x) : ℂ)) =
      ∫ x in cell 0, (box d a).indicator F x := by
    apply setIntegral_congr_fun mc
    intro x hx
    have e : wrap x ∈ sea d a ↔ x ∈ box d a := by
      change Wrapped.lift 0 (wrap x) ∈ box d a ↔ _
      rw [Wrapped.inverse hx]
    by_cases y : x ∈ box d a
    · simp only [filled,indicator_of_mem (e.mpr y),Complex.ofReal_one,smul_eq_mul,mul_one,
        indicator_of_mem y,mFourier,ContinuousMap.coe_mk,wrap,Pi.neg_apply,fourier_coe_apply,
        Complex.ofReal_one,div_one,F,phase]
    · simp [filled,indicator_of_notMem (mt e.mp y),indicator_of_notMem y]
  rw [eq,setIntegral_indicator mb,inter_eq_right.mpr inside,box,volume_pi,Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp (phase (-h i) * x))

theorem full (p : 0 < a) (u : a ≤ 1) (r : Irrational a) (h : d → ℤ) :
    coeff (filled (sea d a)) h ≠ 0 := by
  rw [coefficient a u]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => arc_ne p r _

/-- A fixed side length in turns, independent of the dimension and cut. -/
def side : ℝ := Real.sqrt 2 - 1

theorem specified (h : d → ℤ) : coeff (filled (sea d side)) h ≠ 0 := by
  have a : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have b : Real.sqrt 2 ≤ 2 := by norm_num
  exact full (by unfold side; linarith) (by unfold side; linarith)
    (by simpa [side] using irrational_sqrt_two.sub_intCast 1) h

#print axioms specified

end Lattice.BoxProbe
