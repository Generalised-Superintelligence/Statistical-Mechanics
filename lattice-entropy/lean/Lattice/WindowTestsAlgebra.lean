module

public import Lattice.ChargeComparison
public import Lattice.WindowMean

/-! Linear combinations of stable insertion rules. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.LocalRule Lattice.SiteChange
namespace Lattice.WindowTests

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {q p : Finset G → ℝ}

/-- Stable local rules are closed under subtraction. -/
def subRule (r : Rule q) (s : Rule p) : Rule (fun A => q A - p A) where
  γ P := r.γ P - s.γ P
  K := r.K+s.K
  k0 := add_nonneg r.k0 s.k0
  capped P := (abs_sub _ _).trans (add_le_add (r.capped P) (s.capped P))
  finite A x hx := by
    have hr := r.finite A x hx
    have hs := s.finite A x hx
    unfold cost at hr hs ⊢
    rw [← hr,← hs]
    ring
  stable ε pe := by
    obtain ⟨N,hn⟩ := r.stable (ε/2) (by positivity)
    obtain ⟨M,hm⟩ := s.stable (ε/2) (by positivity)
    refine ⟨N∪M,?_⟩
    intro A B agree
    have a := hn A B (fun x hx => agree x (mem_union_left M hx))
    have b := hm A B (fun x hx => agree x (mem_union_right N hx))
    rw [show r.γ A-s.γ A-(r.γ B-s.γ B) = (r.γ A-r.γ B)-(s.γ A-s.γ B) by ring]
    exact (abs_sub _ _).trans (by linarith)

/-- Nonnegative scaling preserves the local rule with the scaled cap. -/
def smulRule (r : Rule q) (M : ℝ) (m : 0 ≤ M) : Rule (fun A => M*q A) where
  γ P := M*r.γ P
  K := M*r.K
  k0 := mul_nonneg m r.k0
  capped P := by rw [abs_mul,abs_of_nonneg m]; exact mul_le_mul_of_nonneg_left (r.capped P) m
  finite A x hx := by
    have h := r.finite A x hx
    unfold cost at h ⊢
    rw [← h]
    ring
  stable ε pe := by
    obtain ⟨N,hN⟩ := r.stable (ε/(M+1)) (by positivity)
    refine ⟨N,?_⟩
    intro A B agree
    rw [← mul_sub,abs_mul,abs_of_nonneg m]
    refine (mul_le_mul_of_nonneg_left (hN A B agree) m).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith

variable {d : Type*} [Fintype d] [LinearOrder d]

theorem subCharge {q p : Finset (d → ℤ) → ℝ} (r : Rule q) (s : Rule p)
    (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) :
    TiedLayer.charge (subRule r s).γ φ E = TiedLayer.charge r.γ φ E - TiedLayer.charge s.γ φ E := by
  simp only [TiedLayer.charge,subRule,sum_sub_distrib]

theorem smulCharge {q : Finset (d → ℤ) → ℝ} (r : Rule q) (M : ℝ) (m : 0 ≤ M)
    (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ)) :
    TiedLayer.charge (smulRule r M m).γ φ E = M*TiedLayer.charge r.γ φ E := by
  simp only [TiedLayer.charge,smulRule,mul_sum]

#print axioms subRule
#print axioms smulRule

end Lattice.WindowTests
