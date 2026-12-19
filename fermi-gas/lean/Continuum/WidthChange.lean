module

public import Continuum.WidthOperator

/-!
# Controlling simultaneous dilation by separated second differences
-/

@[expose] public section
noncomputable section
open Filter Topology Set Function
open scoped Classical Pointwise
open Continuum.WidthOperator (Valid slope delta applyAll change)
namespace Continuum.WidthChange

variable {ι : Type*} {F G : (ι → ℝ) → ℝ} {x : ι → ℝ} {M r : ℝ}


def second (F : (ι → ℝ) → ℝ) (w : ι → ℝ) (i : ι) (a : ℝ) :=
  (F (update w i (a+2)) + F (update w i a)) -
  (F (update w i (a+1)) + F (update w i (a+1)))

def Curvature (F : (ι → ℝ) → ℝ) (M : ℝ) :=
  0 ≤ M ∧ ∀ w, Valid w → ∀ i : ι, ∀ a : ℝ, 1 ≤ a → a ≤ 2 → |second F w i a| ≤ M

theorem same (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) (a : ℝ) :
    second (slope i 1 F) x i a = 0 := by
  simp [second,slope,update_idem]

theorem different (F : (ι → ℝ) → ℝ) (x : ι → ℝ) {i j : ι} (p : i ≠ j) (a : ℝ) :
    second (slope i 1 F) x j a =
      second F (update x i 2) j a - second F (update x i 1) j a := by
  simp only [second,slope,mul_one,div_one,update_comm p.symm]
  ring

theorem inherit_bound (h : Curvature F M) (i : ι) : Curvature (slope i 1 F) (2*M) := by
  refine ⟨mul_nonneg (by norm_num) h.1,?_⟩
  intro x k j a u v
  by_cases p : i = j
  · subst j
    rw [same,abs_zero]
    exact mul_nonneg (by norm_num) h.1
  rw [different F x p a,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (h.2 _ (change k _ (by constructor <;> norm_num)) _ _ u v)
    (h.2 _ (change k _ (by constructor <;> norm_num)) _ _ u v))

theorem bound (l : List ι) (h : ∀ w, Valid w → |F w| ≤ M) (k : Valid x) :
    |delta l 2 F x| ≤ M := by
  induction l generalizing F with
  | nil => exact h x k
  | cons i l ih =>
    apply ih (F := slope i 2 F)
    intro w v
    have a := h _ (change v i (t := 2*2) (by constructor <;> norm_num))
    have b := h _ (change v i (t := 2) (by constructor <;> norm_num))
    rw [slope,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [mul_two M]
    exact (abs_sub _ _).trans (add_le_add a b)

theorem increment (h : Curvature F M) (k : Valid x) (i : ι) :
    |(slope i 2 F - slope i 1 F) x| ≤ 2*M := by
  have a := h.2 x k i 1 le_rfl (by norm_num)
  have b := h.2 x k i 2 (by norm_num) le_rfl
  have c : (slope i 2 F - slope i 1 F) x = second F x i 2/2 + second F x i 1 := by
    norm_num [slope,second]
    ring
  rw [c]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [h.1]

theorem comparison (h : Curvature F M) (l : List ι) (k : Valid x) :
    |delta l 2 F x - delta l 1 F x| ≤ 4^l.length * M := by
  induction l generalizing M F with
  | nil => simpa [delta] using h.1
  | cons i l ih =>
    have q := bound l (F := slope i 2 F - slope i 1 F) (fun _ v => increment h v i) k
    rw [WidthOperator.sub] at q
    rw [delta,delta,List.length_cons,pow_succ]
    refine (abs_sub_le _ (delta l 2 (slope i 1 F) x) _).trans
      ((add_le_add q (ih (inherit_bound h i))).trans ?_)
    have z := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
      (n := l.length)) h.1
    linarith

theorem simultaneous [Fintype ι] (h : Curvature F M) :
    |applyAll (fun w => F ((2:ℝ) • w)) / 2^Fintype.card ι - applyAll F| ≤
      4^Fintype.card ι * M := by
  have q := comparison h Finset.univ.toList WidthOperator.zero
  rw [Finset.length_toList,Finset.card_univ] at q
  rw [applyAll,WidthOperator.dilate _ _ _ _ (by norm_num),smul_zero,Finset.length_toList,
    Finset.card_univ,mul_div_cancel_left₀ _ (by positivity)]
  exact q

end Continuum.WidthChange
