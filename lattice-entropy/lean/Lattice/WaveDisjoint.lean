module

public import Lattice.WaveCone

/-!
# A packing inequality for the near-resonant part of the phase defect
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
namespace Lattice.WaveDisjoint

universe v
variable {d : Type v} [Fintype d] {A B J : Operator (Grid d)}
    {w v : Grid d → ℝ} {F G : UnitAddTorus d → ℂ}
    {g s : UnitAddTorus d → ℝ} {T τ : ℝ}
variable {x y : UnitAddTorus d} {ρ K a U : ℝ} {N : ℕ}

def residual (g : UnitAddTorus d → ℝ) (F : UnitAddTorus d → ℂ) (T τ : ℝ)
    (x y : UnitAddTorus d) := (err T τ (g x) (g y):ℂ) / 2 * F (x-y)

def envelope (g : UnitAddTorus d → ℝ) (T τ : ℝ) (x : UnitAddTorus d) :=
  9 * (tail (T+τ) (g x))^2

def penalty (ρ : ℝ) (F : UnitAddTorus d → ℂ) (t r : UnitAddTorus d) :=
  2*‖F (t-r)-F t‖^2 + (‖F (t-r)‖*‖t-r‖)^2 / ρ^2

omit [Fintype d] in
theorem cutoff (hT : 0 < T) (ht : 0 < τ) (g : UnitAddTorus d → ℝ) (F : UnitAddTorus d → ℂ)
    (x y : UnitAddTorus d) :
    ‖residual g F T τ x y‖^2 ≤ envelope g T τ x * ‖F (x-y)‖^2 := by
  by_cases z : τ ≤ |g x-g y|
  · rw [residual,WaveInteraction.vanish hT ht z,Complex.ofReal_zero,zero_div,zero_mul,
      norm_zero,zero_pow (by decide)]
    unfold envelope; positivity
  have e := (WaveInteraction.bounded hT ht _ _).trans
    (WaveInteraction.envelope hT (le_of_not_ge z))
  rw [residual,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    show ‖(2:ℂ)‖ = 2 by norm_num,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right e
    (by norm_num : (0:ℝ) ≤ 2)) 2).trans_eq ?_
  unfold envelope;ring

theorem double (a b : ℂ) : ‖a‖^2 ≤ 2*‖b‖^2 + 2*‖a-b‖^2 := by
  have u := norm_sub_norm_le a b
  nlinarith [norm_nonneg a,norm_nonneg b,norm_nonneg (a-b),sq_nonneg (‖b‖-‖a-b‖)]

theorem point (hT : 0 < T) (ht : 0 < τ) (hρ : 0 < ρ)
    (g : UnitAddTorus d → ℝ) (F : UnitAddTorus d → ℂ)
    (x y r : UnitAddTorus d) :
    ‖residual g F T τ x (y+r)‖^2 ≤ envelope g T τ x *
      ((if near g x (y+r) ρ τ then 2*‖F (x-y)‖^2 else 0) + penalty ρ F (x-y) r) := by
  have p : 0 ≤ envelope g T τ x := by unfold envelope;positivity
  by_cases b : τ ≤ |g x-g (y+r)|
  · rw [residual,WaveInteraction.vanish hT ht b,Complex.ofReal_zero,zero_div,zero_mul,
      norm_zero,zero_pow (by decide)]
    unfold penalty;split <;> positivity
  refine (cutoff hT ht g F _ _).trans (mul_le_mul_of_nonneg_left ?_ p)
  rw [show x-(y+r)=x-y-r by abel,penalty]
  by_cases v : ‖x-(y+r)‖ ≤ ρ
  · rw [ite_eq_left (show near g x (y+r) ρ τ from ⟨v,le_of_not_ge b⟩),← add_assoc]
    exact le_add_of_le_of_nonneg (double _ _) (by positivity)
  · rw [ite_eq_right (show ¬near g x (y+r) ρ τ from fun a => v a.1),zero_add]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ (by positivity : 0 < ρ^2),mul_pow]
    have e : ρ ≤ ‖x-y-r‖ := by rw [show x-y-r=x-(y+r) by abel]; exact le_of_not_ge v
    gcongr

theorem count {ι : Type*} (S : Finset ι) (hit : ι → Prop) [DecidablePred hit]
    (unique : ∀ i j, i ∈ S → j ∈ S → hit i → hit j → i=j) {b : ℝ} (hb : 0 ≤ b) :
    (∑ i ∈ S, if hit i then b else 0) ≤ b := by
  by_cases e : ∃ j ∈ S, hit j
  · obtain ⟨j,hj,g⟩ := e
    rw [Finset.sum_eq_single_of_mem j hj,ite_eq_left g]
    exact fun i hi h => ite_eq_right (fun u => h (unique i j hi hj u g))
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun u => e ⟨i,hi,u⟩]
    exact hb

theorem combine (hT : 0 < T) (ht : 0 < τ) (hρ : 0 < ρ)
    {v : ℕ → UnitAddTorus d}
    (u : ∀ (i j : ℕ), i < N → j < N →
      near g x (y+v i) ρ τ → near g x (y+v j) ρ τ → i=j) (F : UnitAddTorus d → ℂ) :
    (∑ j ∈ Finset.range N, ‖residual g F T τ x (y+v j)‖^2) ≤ envelope g T τ x *
      (2*‖F (x-y)‖^2 + ∑ j ∈ Finset.range N, penalty ρ F (x-y) (v j)) := by
  refine (Finset.sum_le_sum fun i _ => point hT ht hρ g F x y (v i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by unfold envelope;positivity)
  exact count _ _ (fun i j hi hj => u i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
    (by positivity)

#print axioms combine

end Lattice.WaveDisjoint
