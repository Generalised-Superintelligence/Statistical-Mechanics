module

public import Lattice.ChargeLimitFunctional
public import Lattice.TraceLimitEntropy

/-! A finite-volume expression for complementary entropy. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped Classical
open Lattice.Symbol Lattice.LayerTransfer
namespace Lattice.OuterPurity

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- The spectral trace on the finite interior with the reflected test. -/
def reflected (ha : Occupation a) (S : Finset (d → ℤ)) : Functional where
  toFun f := SiteTrace.trace ha (fun p => f (1-p)) S
  map_add' f g := by
    simp only [Pi.add_apply,SiteTrace.trace_add]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,SiteTrace.trace_smul,RingHom.id_apply]

/-- The complement increment and the reflected interior trace. -/
def functional (ha : Occupation a) (U S : Finset (d → ℤ)) : Functional :=
  ChargeLimit.functional ha (U \ S) S + reflected ha S

theorem functional_apply (ha : Occupation a) (U S : Finset (d → ℤ)) (f : Test) :
    functional ha U S f =
      SiteTrace.trace ha f (U ∪ S) - SiteTrace.trace ha f (U \ S) +
      SiteTrace.trace ha (fun p => f (1-p)) S := by
  change ChargeLimit.functional ha (U \ S) S f + reflected ha S f = _
  rw [ChargeLimit.functional_apply]
  have h : (U \ S) ∪ S = U ∪ S := by ext x; simp
  rw [h]
  rfl

theorem reflected_bound (ha : Occupation a) (S : Finset (d → ℤ)) :
    DerivativeBound (reflected ha S) S.card := by
  intro f g z h
  change |SiteTrace.trace ha (fun p => f (1-p)) S| ≤ _
  unfold SiteTrace.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : S, ∫ t in Ioc (0:ℝ) 1, |g t| := by
      apply Finset.sum_le_sum
      intro i _
      have hi := SiteTrace.eigenvalue_mem ha S i
      exact uniform_error h z _ ⟨sub_nonneg.mpr hi.2, by linarith [hi.1]⟩
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

/-- The cost of comparing the exterior and the interior is bounded in
test variation by twice the number of removed sites. -/
theorem functional_bound (ha : Occupation a) (U S : Finset (d → ℤ)) :
    DerivativeBound (functional ha U S) (2*S.card) := by
  intro f g z h
  have a := ChargeLimit.functional_bound ha (U \ S) S Finset.sdiff_disjoint _ _ z h
  have b := reflected_bound ha S _ _ z h
  change |ChargeLimit.functional ha (U \ S) S f + reflected ha S f| ≤ _
  exact (abs_add_le _ _).trans (by linarith)

#print axioms functional_bound

end Lattice.OuterPurity
