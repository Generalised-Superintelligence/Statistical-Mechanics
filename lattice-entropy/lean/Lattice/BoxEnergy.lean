module

public import Lattice.BoxScale

/-!
# Balancing the thermal regularization with the number of translates
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
open Lattice.WaveAverage (int)
open Lattice.WaveMoments (mass size first second Mixed)
open Lattice.LevelCooling (tail tail_range)
open Lattice.FlowLogistic (p)
open Lattice.WaveThermal (Modulus step Profile)
open Lattice.WaveCone (Transverse near)
open scoped ContDiff
open Lattice.WaveDisjoint (residual envelope penalty)
open Lattice.WavePacket (On poly)
open scoped Pointwise
open Lattice.BoxSeries (block multiplier)
open Lattice.BoxSmooth (smooth wave cover)
open Lattice.PropagationSmooth (cube)
open Continuum.WavePrice (logWeight)
open Continuum.RealResolvent (price)
open Continuum.SquareFTC (unit)
open Lattice.TiltInputs (tag Separator Smoothed)
open Lattice.TiltProfile (Level logProfile)
open Lattice.WaveData (Cut Approx)
open Lattice.BoxProfiles (field)
open Lattice.BoxScreen (Gap screen width)
open Lattice.BoxQuiet (Stable Same)
open Lattice.BoxApprox (constant Rates make)
open Lattice.WaveData (scale)
open Lattice.WaveEdge (rowCost)
open Lattice.BoxMetrics (Summary)
open Lattice.BoxScale (Sizes)
namespace Lattice.BoxEnergy

variable {m : ℕ} {r H R Q x T τ ρ a C K : ℝ}

def cutoff (ρ r Q : ℝ) := ρ^2/(3*r*Q^2)
def rate (ρ : ℝ) := 72/ρ^4

structure Cold (T τ ρ r Q x : ℝ) : Prop where
  pos : 0 < T
  reg : 0 < ρ
  half : ρ ≤ 1/2
  low : T ≤ x^2/r
  width : τ=cutoff ρ r Q

theorem positive (s : Sizes m r H R Q x) (b : Cold T τ ρ r Q x) : 0 < τ := by
  obtain ⟨_,_,_,_⟩ := BoxScale.bounds s
  have := b.reg
  rw [b.width,cutoff];positivity

theorem reach (s : Sizes m r H R Q x) (b : Cold T τ ρ r Q x) :
    Q*(3*τ/ρ) = ρ/(r*Q) := by
  obtain ⟨_,_,_,_⟩ := BoxScale.bounds s
  have := b.reg
  rw [b.width,cutoff];field_simp

theorem span_bound (s : Sizes m r H R Q x) (b : Cold T τ ρ r Q x) :
    Q*(3*τ/ρ) ≤ ρ := by
  rw [reach s b]
  exact div_le_self b.reg.le (one_le_mul_of_one_le_of_one_le (BoxScale.bounds s).2.2.1 (BoxScale.one s))

theorem span_product (s : Sizes m r H R Q x) (b : Cold T τ ρ r Q x) :
    (R*(Q*(3*τ/ρ)))^2 ≤ 1/Q := by
  obtain ⟨p,q,a,_⟩ := BoxScale.bounds s
  have := b.reg
  rw [reach s b,s.radius,mul_div_assoc', show r*x^2*ρ/(r*Q)=ρ*x^2/Q by field_simp]
  rw [div_pow,mul_pow,div_le_div_iff₀ (by positivity) q]
  have t := BoxScale.large s
  rw [← pow_mul,show (2:ℕ)*2=4 from rfl]
  have v : ρ^2 ≤ 1 := pow_le_one₀ b.reg.le (by linarith [b.half])
  nlinarith [mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (show 0 ≤ x^4 by positivity) v).trans t) q.le]

theorem width (s : Sizes m r H R Q x) (b : Cold T τ ρ r Q x) :
    T+τ ≤ 2*x^2/r := by
  obtain ⟨p,q,a,_⟩ := BoxScale.bounds s
  have := b.reg
  have t := BoxScale.one s
  have e : τ ≤ x^2/r := by
    rw [b.width,cutoff]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ b.reg.le
      (by linarith [b.half,s.base]) _) (by positivity)
        (by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ t (n:=2)) (show 0 ≤ r by positivity)])
  rw [mul_div_assoc]
  linarith [b.low]

theorem slope (s : Sizes m r H R Q x) (b : Cold T τ ρ r Q x) :
    WavePhase.slope T τ ≤ rate ρ * r * Q^5 := by
  obtain ⟨xp,qp,rp,_⟩ := BoxScale.bounds s
  have hp := positive s b
  have p := b.reg
  have e := (b.low.trans (div_le_div_of_nonneg_right (BoxScale.two s) (by positivity)))
  have h : T/τ ≤ 3*Q^3/ρ^2 := by
    refine (div_le_div_of_nonneg_right e hp.le).trans_eq ?_
    rw [b.width,cutoff];field_simp
  have w : 1 ≤ Q^3/ρ^2 := by
    rw [one_le_div (by positivity)]
    exact (pow_le_one₀ p.le (by linarith [b.half])).trans (one_le_pow₀ (BoxScale.one s))
  have u : 1+T/τ ≤ 4*Q^3/ρ^2 := by rw [mul_div_assoc];rw [mul_div_assoc] at h;linarith
  refine (mul_le_mul_of_nonneg_left u (show 0 ≤ 6/τ by positivity)).trans_eq ?_
  rw [b.width,cutoff,rate];field_simp; norm_num

theorem cost_comparison (s : Sizes m r H R Q x) :
    Q^15/r ≤ 1/x^2 := by
  obtain ⟨p,q,a,_⟩ := BoxScale.bounds s
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_left (BoxScale.two s) (show 0 ≤ Q^15 by positivity)).trans ?_
  rw [← pow_succ];exact s.room

theorem mass_comparison (s : Sizes m r H R Q x) :
    Q/r ≤ 1/x^2 := by
  exact (div_le_div_of_nonneg_right (le_self_pow₀ (BoxScale.one s) (by decide : (15:ℕ) ≠ 0))
    (zero_le_one.trans (BoxScale.bounds s).2.2.1)).trans (cost_comparison s)

#print axioms slope

end Lattice.BoxEnergy
