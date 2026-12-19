module

public import Lattice.PulseKernel

/-!
# A uniform weighted derivative bound in the logarithmic spectral coordinate
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.WarmU (blend U integrand)
open Lattice.FlowLogistic (p)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.LogisticLaw (density)
open Continuum.RenyiMean (interior)
open Lattice.Pulse (spike decay)
open Lattice.PulseHolder (Bound)
open Lattice.PulseContinuity (sigmoid_unit)
open Continuum.ChordEntropy (slope density_bound density_derivative slope_derivative
  slope_bound_other)
namespace Lattice.PulseSlope

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}

def rate (α : ℝ) := min α 1

def grad (α u : ℝ) : ℝ := deriv (entropy α) (sigmoid u)

theorem mass_pos (x : ℝ) : 0 < density x := mul_pos (sigmoid_pos x) (sub_pos.mpr (sigmoid_lt_one x))

theorem equal (α x : ℝ) : grad α x = slope α x / density x :=
  (eq_div_iff (mass_pos x).ne').mpr (InsertionTest.derivative_coordinate α x)

theorem mass (x : ℝ) : density x ≤ decay 1 x := by
  simpa [decay,abs_of_pos (mass_pos x)] using density_bound x

theorem monotone {q r : ℝ} (h : r ≤ q) (s : ℝ) : decay q s ≤ decay r s :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (abs_nonneg _))

theorem scaled_mass (hα : 0 < α) (s : ℝ) : density (α*s) ≤ decay (rate α) s := by
  refine (mass _).trans (le_trans ?_ (monotone (min_le_left α 1) s))
  rw [decay,decay,abs_mul,abs_of_pos hα]
  exact le_of_eq (by congr 1;ring)

def price (α : ℝ) := 1+|α/(1-α)| * (α+3)

theorem price_pos (hα : 0 < α) : 0 < price α := by unfold price;positivity

theorem variation (hα : 0 < α) (s : ℝ) :
    |α*(α*density (α*s)-density s)/(1-α)| ≤
      |α/(1-α)| * ((α+1)*decay (rate α) s) := by
  rw [show α*(α*density (α*s)-density s)/(1-α) =
    (α/(1-α))*(α*density (α*s)-density s) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub ..).trans ?_
  rw [abs_of_pos (mul_pos hα (mass_pos _)),abs_of_pos (mass_pos _),add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (scaled_mass hα s) hα.le)
    ((mass s).trans (monotone (min_le_right α 1) s))

theorem weighted (hα : 0 < α) (s : ℝ) :
    ∃ w, HasDerivAt (grad α) w s ∧ |w| * density s ≤ price α * decay (rate α) s := by
  by_cases h : α = 1
  · subst α
    have e : grad 1 = fun u => -u := by
      funext u
      rw [equal,Continuum.ChordEntropy.slope,ite_eq_left rfl,mul_div_cancel_right₀ _ (mass_pos u).ne']
    refine ⟨-1,by rw [e];exact (hasDerivAt_id' s).neg,?_⟩
    simpa [rate,price] using mass s
  let r := 1-2*sigmoid s
  let v := α*(α*density (α*s)-density s)/(1-α)
  have d := mass_pos s
  have m : |r| ≤ 1 := by
    unfold r
    exact abs_le.mpr ⟨by linarith [sigmoid_le_one s],by linarith [sigmoid_nonneg s]⟩
  have e : grad α = slope α / density := funext (equal α)
  refine ⟨(v-slope α s*r)/density s,?_,?_⟩
  · rw [e]
    have j := (slope_derivative h s).div (density_derivative s) d.ne'
    convert j using 1
    dsimp only [r,v]
    field_simp
  · rw [abs_div,abs_of_pos d,div_mul_cancel₀ _ d.ne']
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have u := (mul_le_of_le_one_right (abs_nonneg _) m).trans (slope_bound_other h s)
    refine (add_le_add (variation hα s) u).trans ?_
    change _ ≤ price α * exp (-(min α 1)*|s|)
    unfold price decay rate
    linarith [exp_pos (-(min α 1)*|s|)]

#print axioms weighted

end Lattice.PulseSlope
