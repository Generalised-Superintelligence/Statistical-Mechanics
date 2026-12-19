module

public import Lattice.WarmCheb

@[expose] public section

namespace Lattice.WarmCheb

open Polynomial Polynomial.Chebyshev Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniform convergence on the real spectrum transfers the scalar Chebyshev
expansion to the operator. Continuity of the scalar function on the needed
spectral image follows from the pointwise expansion and absolute summability. -/
theorem series {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {ρ : ℝ}
    (hρ : ρ ≤ 1) (hn : ‖A‖ ≤ ρ) (c : ℕ → ℝ) (f : ℝ → ℝ)
    (hc : Summable fun n => |c n|)
    (hs : ∀ x, |x| ≤ ρ →
      HasSum (fun n : ℕ => c n * (T ℝ (n : ℤ)).eval x) (f ((1 + x) / 2))) :
    HasSum (fun n : ℕ => c n • Polynomial.aeval A (T ℝ (n : ℤ)))
      (cfc f ((2 : ℝ)⁻¹ • (1 + A))) := by
  let : CompactSpace (spectrum ℝ A) := isCompact_iff_compactSpace.mp (spectrum.isCompact A)
  have spec_bound (x : spectrum ℝ A) : |(x : ℝ)| ≤ ρ := by
    simpa only [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le A x.2 ha).trans hn
  let F (n : ℕ) : C(spectrum ℝ A, ℝ) :=
    ⟨fun x => (T ℝ (n : ℤ)).eval x, (T ℝ (n : ℤ)).continuous.comp continuous_subtype_val⟩
  let term : ℕ → C(spectrum ℝ A, ℝ) := fun n => c n • F n
  have hterm (n : ℕ) : ‖term n‖ ≤ |c n| := by
    rw [ContinuousMap.norm_le _ (abs_nonneg _)]
    intro x
    change |c n * (T ℝ (n : ℤ)).eval (x : ℝ)| ≤ |c n|
    rw [abs_mul]
    calc
      _ ≤ |c n| * 1 := mul_le_mul_of_nonneg_left
        (abs_eval_T_real_le_one n ((spec_bound x).trans hρ)) (abs_nonneg _)
      _ = _ := mul_one _
  have ht : Summable term := hc.of_norm_bounded hterm
  let g : C(spectrum ℝ A, ℝ) := ∑' n, term n
  have hg : HasSum term g := ht.hasSum
  have hpoint (x : spectrum ℝ A) : g x = f ((1 + (x : ℝ)) / 2) := by
    have h := hg.mapL (ContinuousMap.evalCLM ℝ x)
    exact h.unique (hs (x : ℝ) (spec_bound x))
  have hcont : ContinuousOn (fun x : ℝ => f ((1 + x) / 2)) (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr hpoint
  have hmaps : MapsTo (fun y : ℝ => 2 * y - 1)
      ((fun x : ℝ => (1 + x) / 2) '' spectrum ℝ A) (spectrum ℝ A) := by
    rintro y ⟨x, hx, rfl⟩
    convert hx using 1
    ring
  have hcf : ContinuousOn f ((fun x : ℝ => (1 + x) / 2) '' spectrum ℝ A) := by
    refine (hcont.comp (by fun_prop) hmaps).congr ?_
    intro y _
    change f y = f ((1 + (2*y - 1)) / 2)
    congr 1
    ring
  let q : Polynomial ℝ := C (2⁻¹) * (1 + X)
  have hq (x : ℝ) : q.eval x = (1 + x) / 2 := by
    simp [q, div_eq_inv_mul]
  have opq : Polynomial.aeval A q = ((2 : ℝ)⁻¹) • (1 + A) := by
    simp [q, Algebra.smul_def]
  have hcomp : cfc (fun x : ℝ => f ((1 + x) / 2)) A =
      cfc f ((2 : ℝ)⁻¹ • (1 + A)) := by
    have hqcf : ContinuousOn f ((fun x => q.eval x) '' spectrum ℝ A) := by
      simpa only [hq] using hcf
    simpa only [hq, opq] using cfc_comp_polynomial q f A hqcf ha
  have hmap := hg.map (cfcHom ha : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))
    (cfcHom_continuous ha)
  have hF (n : ℕ) : (cfcHom ha) (F n) = Polynomial.aeval A (T ℝ (n : ℤ)) := by
    rw [← cfc_polynomial _ _ ha, cfc_apply _ A ha]
    rfl
  have hterms (n : ℕ) : (cfcHom ha) (term n) =
      c n • Polynomial.aeval A (T ℝ (n : ℤ)) := by
    rw [show term n = c n • F n from rfl, map_smul, hF]
  have htarget : (cfcHom ha) g = cfc f ((2 : ℝ)⁻¹ • (1 + A)) := by
    rw [← hcomp, cfc_apply _ A ha hcont]
    congr 1
    ext x
    exact hpoint x
  rw [htarget] at hmap
  exact hmap.congr_fun (fun n => (hterms n).symm)

theorem weighted_series {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {ρ : ℝ}
    (hρ : ρ ≤ 1) (hn : ‖A‖ ≤ ρ) (c : ℕ → ℝ) (f : ℝ → ℝ)
    (hc : Summable fun n => |c n| * ((n : ℝ) + 1)^2)
    (hs : ∀ x, |x| ≤ ρ →
      HasSum (fun n : ℕ => c n * (T ℝ (n : ℤ)).eval x) (f ((1 + x) / 2))) :
    HasSum (fun n : ℕ => c n • Polynomial.aeval A (T ℝ (n : ℤ)))
      (cfc f ((2 : ℝ)⁻¹ • (1 + A))) := by
  apply series ha hρ hn c f _ hs
  apply hc.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro n
  calc
    |c n| = |c n| * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]) (abs_nonneg _)

end Lattice.WarmCheb
