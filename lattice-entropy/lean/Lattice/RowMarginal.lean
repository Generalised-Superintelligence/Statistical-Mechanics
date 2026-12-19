module

public import Lattice.RowRate
public import Lattice.ColdMeanFourier

/-!
# The mass of the horizontal Fourier modes is a variance of section lengths
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Pointwise
open Lattice.Symbol Lattice.Angular
open Lattice.BadAlternation (Z X)
open Lattice.BadUniversal (Sea)
open Lattice.RowRate (horizontal)
open Lattice.Sampling (weight)
namespace Lattice.RowMarginal

abbrev Torus := UnitAddTorus (Fin 2)

def vertical (y : Torus) : Torus := ![0,y 1]

def mean (a : Torus → ℝ) (t : Torus) := ∫ y : Torus, a (t + vertical y)

def mass (E : Sea) := volume.real E

def spread (E : Sea) := ∫ t : Torus, (mean (filled E) t - mass E)^2

variable {E : Sea} {a : Torus → ℝ}

theorem measurable_vertical : Measurable vertical := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_const
  exact measurable_pi_apply 1

theorem average (u : Occupation a) : Occupation (mean a) := by
  have m : Measurable (fun z : Torus × Torus => a (z.1 + vertical z.2)) :=
    u.meas.comp (measurable_fst.add (measurable_vertical.comp measurable_snd))
  refine ⟨m.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro t
  refine ⟨integral_nonneg fun _ => (u.bounds _).1,?_⟩
  exact (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (C:=1)
    (f:=fun y : Torus => a (t+vertical y)) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (u.bounds _).1]; exact (u.bounds _).2)).trans (by simp))

theorem character (h : Z) :
    (∫ y : Torus, mFourier h (vertical y)) = if h 1 = 0 then 1 else 0 := by
  let k : Z := ![0,h 1]
  have eq (y : Torus) : mFourier h (vertical y) = mFourier k y := by
    simp [mFourier,Fin.prod_univ_two,k,vertical]
  have z : -k = 0 ↔ h 1 = 0 := by
    rw [neg_eq_zero]
    exact ⟨fun e => congrFun e 1,fun t => by funext i; fin_cases i <;> simp [k,t]⟩
  simp_rw [eq]
  have r := ColdMean.coeff_one (-k)
  simpa only [coeff,mFourierCoeff,neg_neg,Complex.ofReal_one,smul_eq_mul,mul_one,z] using r

theorem spectrum (u : Occupation a) (h : Z) :
    coeff (mean a) h = if h 1 = 0 then coeff a h else 0 := by
  let F (t y : Torus) := mFourier (-h) t * (a (t + vertical y):ℂ)
  have m : Measurable (Function.uncurry F) :=
    ((mFourier (-h)).continuous.measurable.comp measurable_fst).mul
      (u.meas.comp (measurable_fst.add (measurable_vertical.comp measurable_snd))).complex_ofReal
  have i : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖mFourier (-h) z.1 * (a (z.1 + vertical z.2):ℂ)‖ ≤ 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (u.bounds _).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (u.bounds _).2).trans
      (ColdMean.fourier_norm_point _ _)
  have eq (y : Torus) : (∫ t, F t y) = mFourier h (vertical y) * coeff a h := by
    simpa only [F,coeff,mFourierCoeff,move,smul_eq_mul] using Angular.translate a h (vertical y)
  calc
    _ = ∫ t, ∫ y, F t y := by
      simp only [F,coeff,mFourierCoeff,mean,integral_const_mul,integral_complex_ofReal,smul_eq_mul]
    _ = ∫ y, ∫ t, F t y := integral_integral_swap i
    _ = _ := by simp_rw [eq,integral_mul_const,character]; split <;> simp

theorem zero_coeff (m : MeasurableSet E) : coeff (filled E) 0 = ↑(mass E) := by
  simp only [coeff,mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
  rw [integral_complex_ofReal,filled,integral_indicator_const 1 m,smul_eq_mul,mul_one]
  rfl

theorem average_eq (m : MeasurableSet E) : (∫ t, mean (filled E) t) = mass E := by
  rw [← Symbol.diagonal,spectrum (sea m),ite_eq_left (by rfl),zero_coeff m,Complex.ofReal_re]

theorem center (m : MeasurableSet E) :
    spread E = (∫ t, mean (filled E) t ^ 2) - mass E ^ 2 := by
  let q := mean (filled E)
  have r := average (sea m)
  have s : Integrable (fun t => (2*mass E) * q t) := r.integral.const_mul _
  have a : (∫ t, q t) = mass E := average_eq m
  have b (t : Torus) : (q t - mass E)^2 = q t ^ 2 - (2*mass E)*q t + mass E ^ 2 := by ring
  change (∫ t, (q t - mass E)^2) = (∫ t, q t ^ 2) - mass E ^ 2
  simp_rw [b]
  have integ : Integrable (fun t => q t ^ 2 - (2*mass E)*q t) := r.square.sub s
  have j : Integrable (fun t => q t ^ 2) := r.square
  rw [integral_add integ (integrable_const _),integral_sub j s,
    integral_const_mul,a]
  simp
  ring

def terms (E : Sea) (h : Z) :=
  if horizontal h then weight (coeff (filled E)) h else 0

theorem parseval_line (m : MeasurableSet E) : HasSum (terms E) (spread E) := by
  have u := parseval (average (sea m))
  have v := hasSum_ite_eq (0 : Z) (mass E ^ 2)
  rw [center m]
  apply (u.sub v).congr_fun
  intro h
  simp only [terms,weight,spectrum (sea m)]
  by_cases z : h = 0
  · subst h
    simp [horizontal,zero_coeff m,Complex.normSq_apply,pow_two]
  by_cases b : h 1 = 0
  · have a : h 0 ≠ 0 := fun e => z (by funext i; fin_cases i <;> simp [e,b])
    simp [horizontal,z,a,b]
  simp [horizontal,b,z]

theorem nonneg (E : Sea) : 0 ≤ spread E := integral_nonneg fun _ => sq_nonneg _

theorem lower (E : Sea) (m : MeasurableSet E) (h : Z) (a : horizontal h) :
    weight (coeff (filled E)) h ≤ spread E := by
  have t := parseval_line m
  have b (k : Z) : 0 ≤ terms E k := by
    unfold terms
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have g := t.summable.le_tsum h (fun k _ => b k)
  rw [t.tsum_eq,terms,ite_eq_left a] at g
  exact g

#print axioms parseval_line

end Lattice.RowMarginal
