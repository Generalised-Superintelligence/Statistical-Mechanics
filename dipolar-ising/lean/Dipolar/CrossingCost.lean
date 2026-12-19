module

public import Dipolar.TriangleSymbol

/-!
# Transferring a Fourier lower bound to the original Hamiltonian

We can test the same residual with different nonnegative filters.
One controls corners, another controls magnetization. They need not
be added together in the pointwise estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.TriangleLift
open Dipolar.TriangleSymbol Dipolar.FirstBand Dipolar.FilterMoments Dipolar.Neighbours
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy bulk)
open Dipolar.Corners (east north)

namespace Dipolar.CrossingCost

structure Lift (h : ℕ) (b : ℕ → ℕ) : Prop where
  width : 1 ≤ h
  legal : Legal h b
  dominates : Dominates h b

def Tests (h : ℕ) (b : ℕ → ℕ) (g : Space → ℝ) :=
  ∀ k x y, Angles x y k → g k ≤ Z h b x y

def Corner (h : ℕ) (b : ℕ → ℕ) (c : ℝ) :=
  ∀ x y, 4 * c * ((1-cos x)*(1-cos y)) ≤ Z h b x y

def Cost (h : ℕ) (c d : ℝ) :=
  ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    reference (s h) h + c * (∫ x, defect x ∂μ) ≤ energy μ (s h) 0 ∧
    reference (s h) h + d * |magnetization μ| ≤ energy μ (s h) 0

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}
  {h : ℕ} {b : ℕ → ℕ} {c : ℝ}

theorem bound (l : Lift h b) (inv : Invariant μ) (p : Represents (pair μ) ν)
    {g : Space → ℝ} (f : Continuous g) (a : Tests h b g) :
    reference (s h) h + (∫ k, g k ∂(ν : Measure Space)) ≤ energy μ (s h) 0 := by
  have t (k : Space) : reference (s h) h + s h * (mode east k + mode north k) +
      Q h b k + g k ≤ FirstIntegral.potential k := by
    obtain ⟨x,y,e⟩ := angles k
    have u : Angles x y k := e
    rw [identity u l.legal l.width]
    exact add_le_add_right (a k x y u) _
  have v := integral_mono (LinearFilter.integrable (ν := ν) (by fun_prop))
    (FirstIntegral.potential_int ν) t
  rw [FirstIntegral.split,FirstIntegral.split,FirstIntegral.split,integral_const,
    probReal_univ,one_smul,integral_const_mul,FirstIntegral.split,p,p,FirstIntegral.integral inv p]
    at v <;> try fun_prop
  rw [energy,zero_mul,sub_zero,bulk]
  linarith only [v,TriangleLift.nonnegative l.legal l.dominates inv p]

theorem corners (l : Lift h b) (r : Corner h b c) (inv : Invariant μ) :
    reference (s h) h + c * (∫ x, defect x ∂μ) ≤ energy μ (s h) 0 := by
  obtain ⟨ν,p⟩ := spectrum inv
  have a : Tests h b (fun k => (16*c)*u k) := by
    intro k x y e
    unfold Angles at e
    simp only [u,east,north,e,Int.cast_zero,Int.cast_one,zero_mul,one_mul,zero_add,add_zero]
    linarith only [r x y]
  have v := bound l inv p (by fun_prop) a
  rw [integral_const_mul] at v
  rw [plaquette inv p]
  linarith only [v]

theorem first : Cost 1 (1/16000) (23/10000) := by
  intro μ pr inv
  have a : FirstTransition.range (s 1) := by norm_num [FirstTransition.range]
  have b : FirstTransition.allowed 0 := by norm_num [FirstTransition.allowed]
  have t := FirstTransition.coercive inv a b
  rw [index,ite_eq_left le_rfl] at t
  have n := integral_nonneg (μ := μ) (f := fun x => W x ^ 2) (fun x => sq_nonneg _)
  refine ⟨by linarith only [n,t],?_⟩
  have v := Plateau.right inv
  rw [energy,Plateau.product] at v
  rw [energy,zero_mul,sub_zero,one]
  linarith only [v]

end Dipolar.CrossingCost
