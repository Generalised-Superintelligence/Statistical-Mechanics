module

public import Dipolar.EvenSignal

/-!
# A diagonal test for field stability

Four binomial filters annihilate the two sets of stripe frequencies.
Summing h diagonal translates multiplies the mean by h. The parity
estimate transfers that gain to a lower bound on the field threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Real
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw
open Dipolar.EvenSignal Dipolar.HermiteEdge Dipolar.CrossingCost Dipolar.TriangleSymbol
open Dipolar.StripeEnergy (reference)
open Dipolar.PlaneEnergy (energy)
open Dipolar.FirstBand (s)

namespace Dipolar.Diagonal

def filters (h : ℕ) : List Site := [(h,0),(h+1,0),(0,h),(0,h+1)]
def step (n : ℕ) : Site := (n,n)
def multiplier (h : ℕ) (k : Space) :=
  IntegerFilter.weight (filters h) k * ‖amplitude step h k‖^2
def mid (h : ℕ) := (h:ℝ)+1/2
def slope (h : ℕ) := 1/(1600 * (mid h)^3)
def field (h : ℕ) := h/(800 * (mid h)^3)
def Stable (h : ℕ) (b : ℕ → ℕ) (v : ℝ) :=
  ∀ k x y, Angles x y k →
    v * (nodes h x * nodes h y * ‖amplitude step h k‖^2) ≤ Z h b x y

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}
  {h : ℕ} {b : ℕ → ℕ} {k : Space} {x y v c : ℝ}

theorem formula (h : ℕ) (a : Angles x y k) :
    multiplier h k = nodes h x * nodes h y * ‖amplitude step h k‖^2 := by
  unfold Angles at a
  simp only [multiplier,nodes,filters,IntegerFilter.weight,EdgeSeries.cosine,a,
    Int.cast_zero,Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one,
    zero_mul,add_zero,zero_add]
  ring

@[fun_prop] theorem continuous (h : ℕ) : Continuous (multiplier h) := by
  have r : Continuous (amplitude step h) :=
    continuous_finsetSum _ fun _ _ => (wave _).continuous
  unfold multiplier
  fun_prop

theorem length (h : ℕ) (k : Space) : ‖amplitude step h k‖ ≤ h := by
  apply le_trans (norm_sum_le _ _)
  have a (i : ℕ) : ‖wave (step i) k‖ ≤ 1 := Lattice.Gram.bounded _ _
  exact (sum_le_sum fun i _ => a i).trans (by simp)

theorem coercive (l : Lift h b) (r : Stable h b v) (p : 0 ≤ v) (inv : Invariant μ) :
    reference (s h) h + (2*h*v)*|magnetization μ| ≤ energy μ (s h) 0 := by
  obtain ⟨ν,a⟩ := spectrum inv
  have t : Tests h b (fun k => v * multiplier h k) := by
    intro k x y e
    simp only [formula h e]
    exact r _ _ _ e
  have m := bound l inv a (by fun_prop) t
  rw [integral_const_mul] at m
  have u : 2 * h * |magnetization μ| ≤ ∫ k, multiplier h k ∂(ν : Measure Space) :=
    EvenSignal.lower inv a (filters h) (by simp [filters]) step h
  linarith only [m,mul_le_mul_of_nonneg_left u p]

theorem certificate (l : Lift h b) (a : Corner h b c) (r : Stable h b (slope h)) :
    Cost h c (field h) := by
  intro μ pr inv
  have t : field h = 2*h*slope h := by unfold field slope;ring
  rw [t]
  exact ⟨corners l a inv,coercive l r (by unfold slope mid;positivity) inv⟩

theorem positive (w : 1 ≤ h) : 0 < field h := by unfold field mid;positivity

theorem decreasing (w : 1 ≤ h) : field (h+1) ≤ field h := by
  unfold field mid
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a : (1:ℝ) ≤ h := by exact_mod_cast w
  nlinarith only [a,show (0:ℝ) ≤ (h:ℝ)^2 by positivity,
    show (0:ℝ) ≤ (h:ℝ)^3 by positivity]

end Dipolar.Diagonal
