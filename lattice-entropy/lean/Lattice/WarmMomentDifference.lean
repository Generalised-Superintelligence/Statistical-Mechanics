module

public import Lattice.ColdCutoffEnvelope
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth finite-difference estimates

The order-n increment in a fixed direction is bounded by the
n-th derivative bound times the n-th power of the increment length.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ContDiff
namespace Lattice.WarmMoment

def increment {G F : Type*} [Add G] [Sub F] (f : G → F) (v : G) : G → F :=
  fun x => f (x+v) - f x

def differences {G F : Type*} [Add G] [Sub F] (v : G) : ℕ → (G → F) → G → F
  | 0, f => f
  | n+1, f => differences v n (increment f v)

theorem differences_comp {G H F : Type*} [Add G] [Add H] [Sub F]
    (g : G → H) (hg : ∀ x y, g (x+y) = g x+g y) (v : G) (n : ℕ) (f : H → F) :
    differences v n (f ∘ g) = differences (g v) n f ∘ g := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [differences]
    have e : increment (f ∘ g) v = increment f (g v) ∘ g := by
      funext x
      simp only [increment,Function.comp_apply,hg]
    rw [e,ih]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem increment_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (increment f v) := by
  exact (hf.comp (contDiff_id.add contDiff_const)).sub hf

theorem norm_differences (n : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E)
    {C : ℝ} (hc : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (x : E) :
    ‖differences v n f x‖ ≤ C*‖v‖^n := by
  induction n generalizing f C with
  | zero =>
    simpa only [differences,pow_zero,mul_one,norm_iteratedFDeriv_zero] using hc x
  | succ n ih =>
    have derivBound (z : E) : ‖iteratedFDeriv ℝ n (increment f v) z‖ ≤ C*‖v‖ := by
      unfold increment
      have hfn : ContDiff ℝ n f := hf.of_le (by simp)
      have htr : ContDiff ℝ n (fun y => f (y+v)) :=
        hfn.comp (contDiff_id.add contDiff_const)
      rw [fun_iteratedFDeriv_sub_apply htr.contDiffAt hfn.contDiffAt]
      rw [iteratedFDeriv_comp_add_right]
      have hdiff (z : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z :=
        hf.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)
      have hn (z : E) : ‖fderiv ℝ (iteratedFDeriv ℝ n f) z‖ ≤ C := by
        rw [norm_fderiv_iteratedFDeriv]
        exact hc z
      have e := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hdiff z) (fun z _ => hn z) (mem_univ z) (mem_univ (z+v))
      simpa only [add_sub_cancel_left] using e
    calc
      ‖differences v (n+1) f x‖ = ‖differences v n (increment f v) x‖ := rfl
      _ ≤ (C*‖v‖)*‖v‖^n := ih (increment_smooth hf v) derivBound
      _ = C*‖v‖^(n+1) := by rw [pow_succ]; ring

end Lattice.WarmMoment
