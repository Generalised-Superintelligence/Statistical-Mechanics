module

public import Lattice.WarmOperatorSeaBlocks
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section

open Set ContinuousLinearMap InnerProductSpace Polynomial
open scoped Classical InnerProductSpace lp ComplexConjugate Lattice.WarmSeriesLimit Polynomial
open Lattice.Symbol (sea)
open Lattice.SiteMask Lattice.WarmCut
open Lattice.LatticeFourier (op)

namespace Lattice.WarmOperatorSea

variable {d : Type*} [Fintype d] {Γ : Set (UnitAddTorus d)}
variable (m : MeasurableSet Γ) (E : Finset (d → ℤ))

def varpoly : ℝ[X] := X-X^2

theorem varpoly_eval (x : ℝ) : varpoly.eval x = x*(1-x) := by
  simp [varpoly]
  ring

omit [Fintype d] in
theorem varpoly_op (A : Operator (d → ℤ)) : aeval A varpoly = A-A^2 := by
  simp [varpoly]

theorem k_selfAdjoint : IsSelfAdjoint (K m E) := by
  have hS : IsSelfAdjoint (S m E) := split_selfAdjoint E (projection_selfAdjoint m)
  change adjoint (S m E - S m E ^ 2) = S m E - S m E ^ 2
  rw [map_sub,pow_two]
  change adjoint (S m E) - adjoint (S m E ∘L S m E) = _
  rw [adjoint_comp,show adjoint (S m E) = S m E from hS]
  rfl

theorem apply_poly_k (q : ℝ[X]) (x : Space (d → ℤ)) :
    (aeval (K m E) q * K m E) x =
      (∑ i : E, ⟪u m E i,x⟫_ℂ • ((q.eval (mu m E i)*mu m E i) • u m E i)) +
      ∑ i : E, ⟪v m E i,x⟫_ℂ • (q.eval (mu m E i) • v m E i) := by
  rw [mul_apply_eq_comp,k_expansion,map_add]
  simp only [map_sum,map_smul,map_smul_of_tower]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have e : (aeval (K m E) q) (u m E i) =
        q.eval (mu m E i) • u m E i := WarmFinite.polynomial_eigen_action (k_u m E i) q
    rw [e]
    congr 1
    exact (smul_smul (mu m E i) (q.eval (mu m E i)) (u m E i)).trans
      (congrArg (fun a : ℝ => a • u m E i) (mul_comm _ _))
  · apply Finset.sum_congr rfl
    intro i _
    have e : (aeval (K m E) q) (v m E i) =
        q.eval (mu m E i) • v m E i := WarmFinite.polynomial_eigen_action (k_v m E i) q
    rw [e]

def annihilator : ℝ[X] := ∏ i : E, (X-C (mu m E i))

theorem annihilator_zero (i : E) : (annihilator m E).eval (mu m E i) = 0 := by
  rw [annihilator,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem annihilator_k : aeval (K m E) (annihilator m E*X) = 0 := by
  rw [map_mul,aeval_X]
  ext x : 1
  rw [apply_poly_k,zero_apply]
  simp only [annihilator_zero,zero_mul,zero_smul,smul_zero,Finset.sum_const_zero,zero_add]

/-- The variance's possible spectral values are zero and the finite
interior variances. -/
theorem k_spectrum (x : ℝ) (hx : x ∈ spectrum ℝ (K m E)) :
    x = 0 ∨ ∃ i : E, x = mu m E i := by
  let t := annihilator m E*X
  have h := cfc_map_spectrum t.eval (K m E) (k_selfAdjoint m E) t.continuous.continuousOn
  rw [cfc_polynomial _ _ (k_selfAdjoint m E),annihilator_k m E] at h
  have hx' : t.eval x ∈ spectrum ℝ (0 : Operator (d → ℤ)) := h ▸ ⟨x,hx,rfl⟩
  have hx0 : t.eval x = 0 := by
    by_contra hn
    rw [spectrum.mem_iff,sub_zero] at hx'
    exact hx' ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℝ (Operator (d → ℤ))))
  have et : t.eval x = (∏ i : E, (x-mu m E i))*x := by
    simp [t,annihilator,Polynomial.eval_prod]
  rw [et,mul_eq_zero] at hx0
  rcases hx0 with h | h
  · obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp h
    exact Or.inr ⟨i,sub_eq_zero.mp hi⟩
  · exact Or.inl h

theorem spectrum_of_split (x : ℝ) (hx : x ∈ spectrum ℝ (S m E)) :
    x = 0 ∨ x = 1 ∨ ∃ i : E, x = lambda m E i ∨ x = 1-lambda m E i := by
  have hS : IsSelfAdjoint (S m E) := split_selfAdjoint E (projection_selfAdjoint m)
  have h := cfc_map_spectrum varpoly.eval (S m E) hS varpoly.continuous.continuousOn
  rw [cfc_polynomial _ _ hS,varpoly_op] at h
  have hs : varpoly.eval x ∈ spectrum ℝ (K m E) := h ▸ ⟨x,hx,rfl⟩
  rcases k_spectrum m E _ hs with h | ⟨i,h⟩
  · rw [varpoly_eval,mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
  · right; right
    refine ⟨i,?_⟩
    rw [varpoly_eval,mu] at h
    have hz : (x-lambda m E i)*(x-(1-lambda m E i)) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr (sub_eq_zero.mp e)

theorem spectrum_of_projection (x : ℝ) (hx : x ∈ spectrum ℝ (P m)) :
    x = 0 ∨ x = 1 := by
  have hP := projection_selfAdjoint m
  have hp : aeval (P m) varpoly = 0 := by
    rw [varpoly_op,pow_two,projection_square,sub_self]
  have h := cfc_map_spectrum varpoly.eval (P m) hP varpoly.continuous.continuousOn
  rw [cfc_polynomial _ _ hP,hp] at h
  have hs : varpoly.eval x ∈ spectrum ℝ (0 : Operator (d → ℤ)) := h ▸ ⟨x,hx,rfl⟩
  have e : varpoly.eval x = 0 := by
    by_contra hn
    rw [spectrum.mem_iff,sub_zero] at hs
    exact hs ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℝ (Operator (d → ℤ))))
  rw [varpoly_eval,mul_eq_zero] at e
  exact e.imp id (fun h => by linarith)

theorem symmetric_value (f : ℝ → ℝ) (symm : ∀ x, f (1-x) = f x)
    (i j : E) (h : mu m E i = mu m E j) :
    f (lambda m E i) = f (lambda m E j) := by
  unfold mu at h
  have hz : (lambda m E i-lambda m E j)*
      (lambda m E i-(1-lambda m E j)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · rw [sub_eq_zero.mp h]
  · rw [sub_eq_zero.mp h,symm]

theorem endpoint_value (f : ℝ → ℝ) (zero : f 0 = 0)
    (symm : ∀ x, f (1-x) = f x) (i : E) (h : mu m E i = 0) :
    f (lambda m E i) = 0 := by
  have one : f 1 = 0 := by simpa only [sub_zero,zero] using symm 0
  rw [mu,mul_eq_zero] at h
  rcases h with h | h
  · rwa [h]
  · rw [show lambda m E i = 1 by linarith,one]

/-- Interpolate the symmetric function on the distinct variance levels,
dividing by the variance precisely on nonzero levels. -/
theorem interpolate_weight (f : ℝ → ℝ) (zero : f 0 = 0)
    (symm : ∀ x, f (1-x) = f x) :
    ∃ q : ℝ[X], ∀ i : E, q.eval (mu m E i)*mu m E i = f (lambda m E i) := by
  let nodes : Finset ℝ := Finset.univ.image (mu m E)
  let target (x : ℝ) : ℝ :=
    if h : ∃ i : E, mu m E i = x then f (lambda m E h.choose) / x else 0
  let q := Lagrange.interpolate nodes id target
  refine ⟨q,fun i => ?_⟩
  have hm : mu m E i ∈ nodes := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h : q.eval (mu m E i) = target (mu m E i) :=
    Lagrange.eval_interpolate_at_node target (fun _ _ _ _ he => he) hm
  rw [h]
  by_cases hz : mu m E i = 0
  · rw [hz,mul_zero,endpoint_value m E f zero symm i hz]
  · have ex : ∃ j : E, mu m E j = mu m E i := ⟨i,rfl⟩
    dsimp only [target]
    rw [dite_eq_left ex,div_mul_cancel₀ _ hz]
    exact symmetric_value m E f symm _ _ ex.choose_spec

theorem cfc_projection (f : ℝ → ℝ) (zero : f 0 = 0)
    (symm : ∀ x, f (1-x) = f x) : cfc f (P m) = 0 := by
  rw [← cfc_const_zero ℝ (P m)]
  apply cfc_congr
  intro x hx
  rcases spectrum_of_projection m _ hx with h | h
  · simpa only [h] using zero
  · have one : f 1 = 0 := by simpa only [sub_zero,zero] using symm 0
    simpa only [h] using one

theorem cfc_split_eq (f : ℝ → ℝ) (zero : f 0 = 0)
    (symm : ∀ x, f (1-x) = f x) (q : ℝ[X])
    (hq : ∀ i : E, q.eval (mu m E i)*mu m E i = f (lambda m E i)) :
    cfc f (S m E) = aeval (K m E) q * K m E := by
  have hS : IsSelfAdjoint (S m E) := split_selfAdjoint E (projection_selfAdjoint m)
  have eq : cfc f (S m E) = cfc (fun x => (q*X).eval (varpoly.eval x)) (S m E) := by
    apply cfc_congr
    intro x hx
    simp only [eval_mul,eval_X,varpoly_eval]
    rcases spectrum_of_split m E x hx with h | h | ⟨i,h | h⟩
    · simp [h,zero]
    · subst x
      have one : f 1 = 0 := by simpa only [sub_zero,zero] using symm 0
      simp [one]
    · rw [h,← show mu m E i = lambda m E i*(1-lambda m E i) from rfl,hq]
    · rw [h,symm,show (1-lambda m E i)*(1-(1-lambda m E i)) = mu m E i by unfold mu; ring,hq]
  rw [eq,cfc_map_polynomial _ _ _ hS varpoly.continuous.continuousOn,
    cfc_polynomial _ _ hS,varpoly_op,map_mul,aeval_X]
  rfl

#print axioms cfc_split_eq

end Lattice.WarmOperatorSea
