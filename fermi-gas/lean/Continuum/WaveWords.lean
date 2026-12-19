module

public import Continuum.TaylorBound
public import Continuum.FourierTrace

/-!
# Coordinate products for a truncated plane wave

A word of length m records m coordinate choices in a power of an
inner product. Retaining repeated monomials simplifies the count.
Any exponential bound on the rank suffices for arbitrary powers.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.TaylorBound
namespace Continuum.WaveWords

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}

abbrev Axis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

abbrev Word (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :=
  Σ m : Fin n, Fin m.val → Axis E

def coordinate (i : Axis E) (x : E) := (↑⟪stdOrthonormalBasis ℝ E i,x⟫ : ℂ)

def monomial {m : ℕ} (w : Fin m → Axis E) (x : E) := ∏ i, coordinate (w i) x

def argument (p x : E) := (↑(-⟪p,x⟫):ℂ)*Complex.I

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem card (n : ℕ) : Fintype.card (Word E n) ≤ (Module.finrank ℝ E+1)^n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Axis,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => Module.finrank ℝ E ^ k)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ',pow_succ (Module.finrank ℝ E+1),mul_add,mul_one,pow_zero]
    simp_rw [pow_succ (Module.finrank ℝ E),← Finset.sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ih) (one_le_pow₀ (by omega))

omit [MeasurableSpace E] [BorelSpace E] in
theorem split (p x : E) (m : ℕ) :
    (↑⟪p,x⟫:ℂ)^m = ∑ w : Fin m → Axis E, monomial w p * monomial w x := by
  have t : (↑⟪p,x⟫:ℂ) = ∑ i : Axis E, coordinate i p * coordinate i x := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner p x]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordinate,coordinate,real_inner_comm p]
  rw [t,Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib,monomial]

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_bound {m : ℕ} (w : Fin m → Axis E) (x : E) : ‖monomial w x‖ ≤ ‖x‖^m := by
  rw [monomial,norm_prod]
  have b (i : Fin m) : ‖coordinate (w i) x‖ ≤ ‖x‖ := by
    rw [coordinate,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [OrthonormalBasis.norm_eq_one,one_mul])
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => b i)

variable (a : MeasurableSet D) (b : Bornology.IsBounded D)
include a b

theorem finite {m : ℕ} (w : Fin m → Axis E) :
    MemLp (fun x => conj (monomial w x)) 2 (volume.restrict D) := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr b.measure_lt_top.ne
  obtain ⟨R,h⟩ := b.exists_norm_le
  apply MemLp.of_bound (by apply Continuous.aestronglyMeasurable; unfold monomial coordinate; fun_prop) (R^m)
  filter_upwards [ae_restrict_mem a] with x p
  rw [RCLike.norm_conj]
  exact (norm_bound w x).trans (pow_le_pow_left₀ (norm_nonneg _) (h _ p) _)

def vector {m : ℕ} (w : Fin m → Axis E) : Space D :=
  (finite a b w).toLp _

def test (n : ℕ) (w : Word E n) := vector a b w.2

end Continuum.WaveWords
