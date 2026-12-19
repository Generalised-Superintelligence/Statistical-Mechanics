module

public import Lattice.ColdCutoffTorus
public import Mathlib.Analysis.PSeries

/-!
# A summable common envelope with one displacement moment
-/

@[expose] public section
noncomputable section
open Set Filter Topology BigOperators
open scoped Classical
namespace Lattice.ColdCutoff

def oneWeight (n : ℤ) : ℝ := (1+|(n:ℝ)|)^(-(2:ℝ))

theorem oneWeight_nonnegative (n : ℤ) : 0 ≤ oneWeight n :=
  Real.rpow_nonneg (by positivity) _

theorem oneWeight_summable : Summable oneWeight := by
  refine (Real.summable_abs_int_rpow (by norm_num : 1 < (2:ℝ))).of_norm_bounded_eventually ?_
  filter_upwards [show ∀ᶠ n : ℤ in cofinite, n ≠ 0 from
    (Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with n h
  rw [Real.norm_of_nonneg (oneWeight_nonnegative n),oneWeight]
  exact Real.rpow_le_rpow_of_nonpos
    (abs_pos.mpr (by exact_mod_cast h : (n:ℝ) ≠ 0)) (by linarith) (by norm_num)

theorem product_summable_fin (n : ℕ) :
    Summable (fun z : Fin n → ℤ => ∏ i, oneWeight (z i)) := by
  induction n with
  | zero =>
    let _ : Subsingleton (Fin 0 → ℤ) := ⟨fun f g => funext fun i => i.elim0⟩
    exact Summable.of_finite
  | succ n ih =>
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n+1) → ℤ) := Fin.consEquiv fun _ => ℤ
    have h : Summable (fun z : ℤ × (Fin n → ℤ) =>
        oneWeight z.1 * ∏ i, oneWeight (z.2 i)) :=
      oneWeight_summable.mul_of_nonneg ih oneWeight_nonnegative
        (fun z => Finset.prod_nonneg fun i _ => oneWeight_nonnegative (z i))
    apply e.summable_iff.mp
    refine h.congr fun z => ?_
    simp only [Function.comp_apply,e,Fin.consEquiv_apply,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ]

variable {d : Type*} [Fintype d]

theorem product_summable :
    Summable (fun z : d → ℤ => ∏ i, oneWeight (z i)) := by
  let e := Fintype.equivFin d
  let f : (Fin (Fintype.card d) → ℤ) ≃ (d → ℤ) :=
    (Equiv.piCongrLeft (fun _ : Fin (Fintype.card d) => ℤ) e).symm
  apply f.summable_iff.mp
  convert product_summable_fin (Fintype.card d) using 1
  funext z
  exact e.prod_comp (fun j => oneWeight (z j))

theorem coordinate_norm (h : d → ℤ) (i : d) : |(h i:ℝ)| ≤ ‖Atoms.vec h‖ := by
  have a := PiLp.norm_apply_le (Atoms.vec h) i
  change ‖(h i:ℝ)‖ ≤ ‖Atoms.vec h‖ at a
  rwa [Real.norm_eq_abs] at a

theorem lattice_norm (h : d → ℤ) : ‖Crystal.latticeCast h‖ ≤ ‖Atoms.vec h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  change ‖(h i:ℝ)‖ ≤ _
  simpa only [Real.norm_eq_abs] using coordinate_norm h i

theorem product_bound (h : d → ℤ) :
    (1+‖Atoms.vec h‖)^(-(2*(Fintype.card d:ℝ))) ≤ ∏ i, oneWeight (h i) := by
  have e : (1+‖Atoms.vec h‖)^(-(2*(Fintype.card d:ℝ))) =
      ((1+‖Atoms.vec h‖)^(-(2:ℝ)))^(Fintype.card d) := by
    rw [show -(2*(Fintype.card d:ℝ)) = (-(2:ℝ))*(Fintype.card d:ℝ) by ring,
      Real.rpow_mul (by positivity),Real.rpow_natCast]
  rw [e,← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _)
  intro i _
  exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+|(h i:ℝ)|)
    (by linarith [coordinate_norm h i] : 1+|(h i:ℝ)| ≤ 1+‖Atoms.vec h‖)
    (by norm_num)

theorem envelope_decay {q : ℝ} (p : 0 < q) {C : ℝ} (c : 0 ≤ C) :
    let s := (2*(Fintype.card d:ℝ)+1)/q
    Summable (fun h : d → ℤ =>
      (2+‖Crystal.latticeCast h‖) * (C*(1+‖Atoms.vec h‖)^(-s))^q) := by
  let s := (2*(Fintype.card d:ℝ)+1)/q
  have H := (product_summable (d := d)).mul_left (2*C^q)
  refine H.of_nonneg_of_le (fun h => by positivity) (fun h => ?_)
  let X := 1+‖Atoms.vec h‖
  have xp : 0 < X := by dsimp [X]; positivity
  have L : 2+‖Crystal.latticeCast h‖ ≤ 2*X := by
    dsimp [X]
    linarith [lattice_norm h,norm_nonneg (Atoms.vec h)]
  calc
    _ ≤ (2*X)*(C*X^(-s))^q := mul_le_mul_of_nonneg_right L (by positivity)
    _ = 2*C^q*X^(-(2*(Fintype.card d:ℝ))) := by
      rw [Real.mul_rpow c (by positivity),← Real.rpow_mul xp.le,
        show -s*q = -(2*(Fintype.card d:ℝ)+1) by dsimp [s]; field_simp]
      rw [show -(2*(Fintype.card d:ℝ)+1) =
        -(2*(Fintype.card d:ℝ))+-1 by ring,Real.rpow_add xp,Real.rpow_neg_one]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_bound h) (by positivity)

/-- The same summable envelope bounds the coefficients and their
Lipschitz constants, with a displacement moment at every positive
power. -/
theorem envelope (b : d → ℝ) {r : ℝ} (p : 0 < r) {q : ℝ} (qp : 0 < q) :
    ∃ w : (d → ℤ) → ℝ, (∀ h, 0 ≤ w h) ∧
      Summable (fun h => (2+‖Crystal.latticeCast h‖)*w h^q) ∧
      (∀ (t : Eucl d) (h : d → ℤ), (∀ i, t i ∈ Icc (-2:ℝ) 2) →
        ‖coefficient b p t h‖ ≤ w h) ∧
      (∀ (t u : Eucl d) (h : d → ℤ), (∀ i, t i ∈ Icc (-2:ℝ) 2) →
        (∀ i, u i ∈ Icc (-2:ℝ) 2) →
        ‖coefficient b p t h - coefficient b p u h‖ ≤ w h*‖t-u‖) := by
  let s := (2*(Fintype.card d:ℝ)+1)/q
  have sp : 0 < s := by unfold s; positivity
  obtain ⟨C,c,H,K⟩ := uniform b p sp
  refine ⟨fun h => C*(1+‖Atoms.vec h‖)^(-s),fun _ => by positivity,
    envelope_decay qp c,H,fun t u h ht hu => ?_⟩
  exact (K t u h ht hu).trans_eq (by ring)

#print axioms envelope

end Lattice.ColdCutoff
