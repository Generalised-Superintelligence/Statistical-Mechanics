module

public import Dipolar.PlaneKernel
public import Lattice.Gram

/-!
# Characters of the square lattice

We use the same Haar normalization as the finite fermion compressions.
The real part of the Fourier character at a displacement gives the
corresponding real correlation.
-/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus Real
open scoped ComplexConjugate Lattice.Symbol
open Dipolar.PlaneKernel

namespace Dipolar.Torus

abbrev Space := UnitAddTorus Bool

def frequency (a : Site) (b : Bool) : ℤ := if b then a.2 else a.1
def wave (a : Site) := mFourier (frequency a)
def mode (a : Site) (t : Space) := (wave a t).re

theorem wave_zero (t : Space) : wave 0 t = 1 := by
  rw [wave,show frequency 0 = 0 by ext b; simp [frequency],mFourier_zero]
  rfl

theorem mode_zero (t : Space) : mode 0 t = 1 := by rw [mode,wave_zero,Complex.one_re]

theorem wave_add (a b : Site) (t : Space) : wave (a+b) t = wave a t * wave b t := by
  simp only [wave,show frequency (a+b) = frequency a + frequency b by
    ext j; cases j <;> simp [frequency],mFourier_add]

theorem wave_neg (a : Site) (t : Space) : wave (-a) t = conj (wave a t) := by
  rw [wave,show frequency (-a) = -frequency a by ext j; cases j <;> simp [frequency],mFourier_neg]
  rfl

theorem real_difference (a b : Site) (t : Space) :
    mode (a-b) t = (wave a t).re * (wave b t).re + (wave a t).im * (wave b t).im := by
  rw [mode,sub_eq_add_neg,wave_add,wave_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem product (a b : Site) (t : Space) :
    mode a t * mode b t = (mode (a+b) t + mode (a-b) t) / 2 := by
  rw [real_difference,mode,mode,mode,wave_add,Complex.mul_re]
  ring

theorem continuous (a : Site) : Continuous (mode a) := Complex.continuous_re.comp (wave a).continuous

theorem bounded (a : Site) (t : Space) : ‖mode a t‖ ≤ 1 := by
  rw [mode,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (wave a t)).trans (Lattice.Gram.bounded _ _)

theorem integrable (a : Site) {ν : Measure Space} [IsFiniteMeasure ν] : Integrable (mode a) ν :=
  (continuous a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orthogonal (a : Site) : (∫ t, mode a t) = if a=0 then 1 else 0 := by
  have e := Lattice.Gram.unit (frequency a) 0
  have iff : frequency a = 0 ↔ a = 0 := by
    constructor
    · intro h
      exact Prod.ext (congrFun h false) (congrFun h true)
    · rintro rfl; ext b; simp [frequency]
  simp only [zero_sub,neg_neg,iff] at e
  have i : Integrable (fun t => wave a t) :=
    (wave a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ t, RCLike.re (wave a t)) = _
  rw [integral_re i]
  unfold wave
  rw [e]
  split <;> simp

theorem orthogonal_product (a b : Site) :
    (∫ t, mode a t * mode b t) =
      ((if b = -a then 1 else 0) + (if b = a then 1 else 0)) / 2 := by
  simp_rw [product]
  rw [integral_div,integral_add (integrable _) (integrable _),orthogonal,orthogonal]
  simp only [show a+b = 0 ↔ b = -a by rw [add_comm,add_eq_zero_iff_eq_neg],
    show a-b = 0 ↔ b = a by rw [sub_eq_zero,eq_comm]]

theorem angles (t : Space) : ∃ x y : ℝ, ∀ i j : ℤ, mode (i,j) t = cos (i*x+j*y) := by
  obtain ⟨x,hx⟩ : ∃ x : ℝ, (x : UnitAddCircle) = t false :=
    QuotientAddGroup.mk_surjective _
  obtain ⟨y,hy⟩ : ∃ y : ℝ, (y : UnitAddCircle) = t true :=
    QuotientAddGroup.mk_surjective _
  refine ⟨2*π*x,2*π*y,fun i j => ?_⟩
  simp only [mode,wave,mFourier,ContinuousMap.coe_mk,Fintype.prod_bool,frequency,
    ite_true,Bool.false_eq_true,ite_false,← hx,← hy]
  change (Periodization.character j y * Periodization.character i x).re = _
  rw [Periodization.character_eq,Periodization.character_eq,← Complex.exp_add,
    ← add_mul,← Complex.ofReal_add,Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

end Dipolar.Torus
