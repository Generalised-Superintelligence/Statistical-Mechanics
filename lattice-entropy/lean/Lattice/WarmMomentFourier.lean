module

public import Lattice.WarmMomentPeriodic

/-!
# Finite differences isolate individual Fourier modes
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol Lattice.Angular RealInnerProductSpace
open Lattice.Symbol
namespace Lattice.WarmMoment

variable {d : Type*} [Fintype d]

theorem character_bound (h : d → ℤ) (t : UnitAddTorus d) :
    ‖mFourier h t‖ ≤ 1 := by
  exact ((mFourier h).norm_coe_le_norm t).trans_eq mFourier_norm

theorem coefficient_integrand {f : UnitAddTorus d → ℝ} (hf : Integrable f) (h : d → ℤ) :
    Integrable (fun t => mFourier (-h) t * (f t : ℂ)) :=
  hf.ofReal.bdd_mul (mFourier (-h)).continuous.aestronglyMeasurable
    (ae_of_all _ (character_bound (-h)))

theorem increment_integrable {f : UnitAddTorus d → ℝ} (hf : Integrable f) (v : UnitAddTorus d) :
    Integrable (increment f v) := by
  exact (hf.comp_add_right v).sub hf

theorem coeff_increment {f : UnitAddTorus d → ℝ} (hf : Integrable f)
    (v : UnitAddTorus d) (h : d → ℤ) :
    coeff (increment f v) h = (mFourier h v - 1)*coeff f h := by
  have m := Angular.translate f h v
  have i := coefficient_integrand (hf.comp_add_right v) h
  have j := coefficient_integrand hf h
  have eq : coeff (increment f v) h = coeff (Angular.move f v) h - coeff f h := by
    simp only [coeff,mFourierCoeff,increment,Angular.move,Complex.ofReal_sub,smul_eq_mul,mul_sub]
    exact integral_sub i j
  rw [eq,m]
  ring

theorem coeff_differences {f : UnitAddTorus d → ℝ} (hf : Integrable f)
    (v : UnitAddTorus d) (h : d → ℤ) (n : ℕ) :
    coeff (differences v n f) h = (mFourier h v - 1)^n*coeff f h := by
  induction n generalizing f with
  | zero => simp [differences]
  | succ n ih =>
    rw [differences,ih (increment_integrable hf v),coeff_increment hf,pow_succ]
    ring

theorem norm_coeff_le {f : UnitAddTorus d → ℝ} {C : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ C) (h : d → ℤ) : ‖coeff f h‖ ≤ C := by
  have j := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
    (f := fun t => mFourier (-h) t * (f t : ℂ)) (C := C)
  have b := j (ae_of_all _ fun t => by
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul (character_bound (-h) t) (hf t) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul C))
  simpa [coeff,mFourierCoeff,smul_eq_mul,Measure.real] using b

theorem norm_ge_one {h : d → ℤ} (hh : h ≠ 0) : 1 ≤ ‖Atoms.vec h‖ := by
  have ne : ∃ i, h i ≠ 0 := by
    by_contra! ha
    exact hh (funext ha)
  obtain ⟨i,hi⟩ := ne
  apply le_trans _ (ColdCutoff.coordinate_norm h i)
  have j : (1:ℤ) ≤ |h i| := by
    rcases le_or_gt 0 (h i) with hp | hn
    · rw [abs_of_nonneg hp]; omega
    · rw [abs_of_neg hn]; omega
  exact_mod_cast j

theorem vector_ne_zero {h : d → ℤ} (hh : h ≠ 0) : Atoms.vec h ≠ 0 := by
  intro e
  have p := norm_ge_one hh
  rw [e,norm_zero] at p
  norm_num at p

def halfWave (h : d → ℤ) : E d :=
  (1/(2*‖Atoms.vec h‖^2)) • Atoms.vec h

theorem halfWave_norm {h : d → ℤ} (hh : h ≠ 0) :
    ‖halfWave h‖ = 1/(2*‖Atoms.vec h‖) := by
  have p := norm_pos_iff.mpr (vector_ne_zero hh)
  rw [halfWave,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  field_simp

theorem halfWave_char {h : d → ℤ} (hh : h ≠ 0) :
    mFourier h (torus (halfWave h)) = -1 := by
  unfold torus
  rw [ColdCutoff.character,ColdCutoff.phase,WithLp.toLp_ofLp,halfWave,real_inner_smul_left,
    inner_neg_right,real_inner_self_eq_norm_sq]
  have p := norm_pos_iff.mpr (vector_ne_zero hh)
  have e : -2*Real.pi*(1/(2*‖Atoms.vec h‖^2)*(-‖Atoms.vec h‖^2)) = Real.pi := by
    field_simp
  rw [e,Complex.exp_pi_mul_I]

end Lattice.WarmMoment
