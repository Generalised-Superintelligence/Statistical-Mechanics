module

public import Lattice.CropBox
public import Lattice.ShiftTraceMean

/-! Finite width differences preserve pointwise and integral estimates,
with a factor of two per differenced coordinate. -/

@[expose] public section
noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped Classical Pointwise
open Continuum.WidthOperator
open Continuum
namespace Lattice.CropTransfer

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {x : ι → ℝ}

theorem slope_valid (v : Valid x) (i : ι) :
    Valid (update x i 2) ∧ Valid (update x i 1) :=
  ⟨WidthOperator.change v i (by constructor <;> norm_num),
   WidthOperator.change v i (by constructor <;> norm_num)⟩

theorem delta_bound (l : List ι) (F : (ι → ℝ) → ℝ) {M : ℝ}
    (h : ∀ w, Valid w → |F w| ≤ M) (v : Valid x) :
    |delta l 1 F x| ≤ 2^l.length*M := by
  induction l generalizing F M with
  | nil => simpa [delta] using h x v
  | cons i l ih =>
    have hs (w : ι → ℝ) (hw : Valid w) : |WidthOperator.slope i 1 F w| ≤ 2*M := by
      obtain ⟨h2,h1⟩ := slope_valid hw i
      rw [WidthOperator.slope,mul_one,div_one,two_mul]
      exact (abs_sub _ _).trans (add_le_add (h _ h2) (h _ h1))
    rw [delta,List.length_cons,pow_succ]
    exact (ih (WidthOperator.slope i 1 F) hs).trans_eq (by ring)

theorem slope_integrable (F : Ω → (ι → ℝ) → ℝ)
    (hF : ∀ w, Integrable (fun θ => F θ w) μ) (i : ι) (w : ι → ℝ) :
    Integrable (fun θ => WidthOperator.slope i 1 (F θ) w) μ := by
  simp only [WidthOperator.slope,mul_one,div_one]
  exact (hF (update w i 2)).sub (hF (update w i 1))

theorem delta_integrable (l : List ι) (F : Ω → (ι → ℝ) → ℝ)
    (hF : ∀ w, Integrable (fun θ => F θ w) μ) (x : ι → ℝ) :
    Integrable (fun θ => delta l 1 (F θ) x) μ := by
  induction l generalizing F with
  | nil => exact hF x
  | cons i l ih =>
    exact ih (fun θ => WidthOperator.slope i 1 (F θ)) (fun w => slope_integrable F hF i w)

theorem integral_delta (l : List ι) (F : Ω → (ι → ℝ) → ℝ)
    (hF : ∀ w, Integrable (fun θ => F θ w) μ) (x : ι → ℝ) :
    (∫ θ, delta l 1 (F θ) x ∂μ) = delta l 1 (fun w => ∫ θ, F θ w ∂μ) x := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    have eq : (fun w => ∫ θ, WidthOperator.slope i 1 (F θ) w ∂μ) =
        WidthOperator.slope i 1 (fun w => ∫ θ, F θ w ∂μ) := by
      funext w
      simp only [WidthOperator.slope,mul_one,div_one]
      exact integral_sub (hF _) (hF _)
    rw [delta,show (∫ θ, delta (i::l) 1 (F θ) x ∂μ) =
      (∫ θ, delta l 1 (WidthOperator.slope i 1 (F θ)) x ∂μ) from rfl]
    rw [ih (fun θ => WidthOperator.slope i 1 (F θ)) (fun w => slope_integrable F hF i w),eq]

theorem delta_l1 (l : List ι) (F : Ω → (ι → ℝ) → ℝ) {M : ℝ}
    (hF : ∀ w, Integrable (fun θ => F θ w) μ)
    (h : ∀ w, Valid w → (∫ θ, |F θ w| ∂μ) ≤ M) (v : Valid x) :
    (∫ θ, |delta l 1 (F θ) x| ∂μ) ≤ 2^l.length*M := by
  induction l generalizing F M with
  | nil => simpa [delta] using h x v
  | cons i l ih =>
    have hs (w : ι → ℝ) (hw : Valid w) :
        (∫ θ, |WidthOperator.slope i 1 (F θ) w| ∂μ) ≤ 2*M := by
      obtain ⟨h2,h1⟩ := slope_valid hw i
      have hInt₂ := (hF (update w i 2)).abs
      have hInt₁ := (hF (update w i 1)).abs
      have hsum : Integrable (fun θ : Ω => |F θ (update w i 2)|+|F θ (update w i 1)|) μ :=
        hInt₂.add hInt₁
      have cmp : (fun θ : Ω => |WidthOperator.slope i 1 (F θ) w|) ≤
          (fun θ : Ω => |F θ (update w i 2)|+|F θ (update w i 1)|) := by
        intro θ
        simpa only [WidthOperator.slope,mul_one,div_one] using
          abs_sub (F θ (update w i 2)) (F θ (update w i 1))
      have hm : (∫ θ, |WidthOperator.slope i 1 (F θ) w| ∂μ) ≤
          ∫ θ, |F θ (update w i 2)|+|F θ (update w i 1)| ∂μ :=
        integral_mono (slope_integrable F hF i w).abs hsum cmp
      rw [integral_add hInt₂ hInt₁] at hm
      linarith [h _ h2,h _ h1]
    have hh := ih (fun θ => WidthOperator.slope i 1 (F θ)) (fun w => slope_integrable F hF i w) hs
    change (∫ θ, |delta l 1 (WidthOperator.slope i 1 (F θ)) x| ∂μ) ≤ _
    rw [List.length_cons,pow_succ]
    exact hh.trans_eq (by ring)

variable [Fintype ι]

theorem all_bound (F : (ι → ℝ) → ℝ) {M : ℝ} (h : ∀ w, Valid w → |F w| ≤ M) :
    |applyAll F| ≤ (2:ℝ)^Fintype.card ι*M := by
  simpa only [applyAll,Finset.length_toList,Finset.card_univ] using
    delta_bound Finset.univ.toList F h zero

theorem all_integrable (F : Ω → (ι → ℝ) → ℝ)
    (hF : ∀ w, Integrable (fun θ => F θ w) μ) :
    Integrable (fun θ => applyAll (F θ)) μ :=
  delta_integrable Finset.univ.toList F hF 0

theorem integral_all (F : Ω → (ι → ℝ) → ℝ)
    (hF : ∀ w, Integrable (fun θ => F θ w) μ) :
    (∫ θ, applyAll (F θ) ∂μ) = applyAll (fun w => ∫ θ, F θ w ∂μ) :=
  integral_delta Finset.univ.toList F hF 0

theorem all_l1 (F : Ω → (ι → ℝ) → ℝ) {M : ℝ}
    (hF : ∀ w, Integrable (fun θ => F θ w) μ)
    (h : ∀ w, Valid w → (∫ θ, |F θ w| ∂μ) ≤ M) :
    (∫ θ, |applyAll (F θ)| ∂μ) ≤ (2:ℝ)^Fintype.card ι*M := by
  simpa only [applyAll,Finset.length_toList,Finset.card_univ] using
    delta_l1 Finset.univ.toList F hF h zero

theorem all_sub (F G : (ι → ℝ) → ℝ) :
    applyAll (F-G) = applyAll F-applyAll G :=
  WidthOperator.sub _ _ _ _ _

theorem all_factor (F : (ι → ℝ) → ℝ) (c : ℝ) :
    applyAll (fun w => c*F w) = c*applyAll F :=
  WidthOperator.factor _ _ _ _ _

#print axioms all_l1
#print axioms integral_all

end Lattice.CropTransfer
