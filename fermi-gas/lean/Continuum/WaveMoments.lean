module

public import Continuum.WaveWords

/-!
# Cancellation of the truncated Fourier kernel

Orthogonality to the coordinate products of degree below n erases
every Taylor term of the plane wave of degree below n.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.TaylorBound
open Continuum.WaveWords
namespace Continuum.WaveMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}

variable (f : Space D) (a : MeasurableSet D) (b : Bornology.IsBounded D)
include a b

theorem monomial_int {m : ℕ} (w : Fin m → Axis E) :
    Integrable (fun x => monomial w x * f x) (volume.restrict D) := by
  have i := L2.integrable_inner (𝕜 := ℂ) (vector a b w) f
  apply i.congr
  filter_upwards [(WaveWords.finite a b w).coeFn_toLp] with x v
  rw [RCLike.inner_apply,vector,v,starRingEnd_self_apply,mul_comm]

theorem coefficient {m : ℕ} (w : Fin m → Axis E) :
    (∫ x in D, monomial w x * f x) = inner ℂ (vector a b w) f := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(WaveWords.finite a b w).coeFn_toLp] with x v
  rw [RCLike.inner_apply,vector,v,starRingEnd_self_apply,mul_comm]

variable {n : ℕ} (z : ∀ w : Word E n, inner ℂ (test a b n w) f = 0)
include z

theorem inner_moment (p : E) {m : ℕ} (j : m < n) :
    Integrable (fun x => (↑⟪p,x⟫:ℂ)^m * f x) (volume.restrict D) ∧
    (∫ x in D, (↑⟪p,x⟫:ℂ)^m * f x) = 0 := by
  let g (w : Fin m → Axis E) (x : E) := monomial w p * (monomial w x * f x)
  have i (w : Fin m → Axis E) : Integrable (g w) (volume.restrict D) :=
    (monomial_int f a b w).const_mul _
  have e : (fun x => (↑⟪p,x⟫:ℂ)^m * f x) = fun x => ∑ w, g w x := by
    funext x
    rw [WaveWords.split,Finset.sum_mul]
    simp only [g,mul_assoc]
  rw [e,integral_finsetSum _ (fun w _ => i w)]
  refine ⟨integrable_finsetSum _ (fun w _ => i w),Finset.sum_eq_zero fun w _ => ?_⟩
  have h : inner ℂ (vector a b w) f = 0 := z ⟨⟨m,j⟩,w⟩
  unfold g
  rw [integral_const_mul,coefficient f a b,h,mul_zero]

theorem power (p : E) {m : ℕ} (j : m < n) :
    Integrable (fun x => (argument p x ^ m / (m.factorial:ℂ)) * f x) (volume.restrict D) ∧
    (∫ x in D, (argument p x ^ m / (m.factorial:ℂ)) * f x) = 0 := by
  have e : (fun x => (argument p x ^ m / (m.factorial:ℂ)) * f x) =
      (fun x => ((-Complex.I)^m / (m.factorial:ℂ)) * ((↑⟪p,x⟫:ℂ)^m * f x)) := by
    funext x
    rw [argument,Complex.ofReal_neg,neg_mul,← mul_neg,mul_pow]
    ring
  obtain ⟨i,v⟩ := inner_moment f a b z p j
  rw [e,integral_const_mul,v,mul_zero]
  exact ⟨i.const_mul _,rfl⟩

theorem cancel (p : E) :
    Integrable (fun x => series (argument p x) n * f x) (volume.restrict D) ∧
    (∫ x in D, series (argument p x) n * f x) = 0 := by
  simp only [series,Finset.sum_mul]
  have h m (v : m ∈ Finset.range n) := power f a b z p (Finset.mem_range.mp v)
  rw [integral_finsetSum _ (fun m v => (h m v).1)]
  exact ⟨integrable_finsetSum _ (fun m v => (h m v).1),Finset.sum_eq_zero fun m v => (h m v).2⟩

end Continuum.WaveMoments
