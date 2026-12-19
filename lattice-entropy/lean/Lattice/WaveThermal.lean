module

public import Lattice.WaveMoments

/-!
# Thermal translation bounds uniform up to the Fermi surface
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
namespace Lattice.WaveThermal

universe v
variable {d : Type v} [Fintype d] {A B J : Operator (Grid d)}
    {w v : Grid d → ℝ} {F G : UnitAddTorus d → ℂ}
    {g s : UnitAddTorus d → ℝ} {T τ : ℝ}
variable {K L D : ℝ}

structure Profile (g : UnitAddTorus d → ℝ) (K : ℝ) : Prop where
  large : 1 ≤ K
  cont : Continuous g
  regular : ∀ T : ℝ, 0 < T → (∫ x, tail T (g x)) ≤ K*T
  linear : ∀ x h, |g x-g (x-h)| ≤ K*‖h‖
  mixed : Mixed g K

def step (s : UnitAddTorus d → ℝ) (h : UnitAddTorus d) :=
  ∫ x, |s x-s (x-h)|^2

structure Modulus (s : UnitAddTorus d → ℝ) (T L : ℝ) : Prop where
  cont : Continuous s
  pos : 0 ≤ L
  thermal : 0 < T
  weak : ∀ h, step s h ≤ L*‖h‖
  strong : ∀ h, step s h ≤ L/T*‖h‖^2

theorem scalar (hT : 0 < T) (_hD : 0 ≤ D) :
    (6*min 1 (D/T))^2 * (T+D) ≤ 72*D*min 1 (D/T) := by
  rcases le_total T D with e|e
  · rw [min_eq_left ((one_le_div hT).mpr e)]
    linarith
  · rw [min_eq_right ((div_le_one hT).mpr e)]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr e)]

theorem step_bound (profile : Profile g K) (hT : 0 < T)
    (eq : ∀ x, s x = p (g x/T)) (h : UnitAddTorus d) :
    step s h ≤ 72*K^2 * ‖h‖ * min 1 (K*‖h‖/T) := by
  have k := zero_le_one.trans profile.large
  let D := K*‖h‖
  have hd : 0 ≤ D := mul_nonneg k (norm_nonneg _)
  have t := add_pos_of_pos_of_nonneg hT hd
  have cg := profile.cont
  calc
    _ ≤ ∫ x, (6*min 1 (D/T))^2 * tail (T+D) (g x) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (int (by unfold tail;fun_prop))
      filter_upwards with x
      simp only [eq]
      exact WaveInteraction.increments hT (profile.linear x h)
    _ ≤ (6*min 1 (D/T))^2 * (K*(T+D)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (profile.regular _ t) (sq_nonneg _)
    _ = K * ((6*min 1 (D/T))^2 * (T+D)) := by ring
    _ ≤ K * (72*D*min 1 (D/T)) := mul_le_mul_of_nonneg_left (scalar hT hd) k
    _ = _ := by unfold D;ring

theorem modulus (profile : Profile g K) (hT : 0 < T) (eq : ∀ x, s x = p (g x/T)) :
    Modulus s T (72*K^3) := by
  have k := zero_le_one.trans profile.large
  refine ⟨?_,by positivity,hT,fun h => (step_bound profile hT eq h).trans ?_,
    fun h => (step_bound profile hT eq h).trans ?_⟩
  · rw [show s = fun x => p (g x/T) from funext eq]
    exact FlowLogistic.p_continuous.comp (profile.cont.div_const T)
  · refine (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ profile.large (by decide : 2 ≤ 3)) (by norm_num)) (norm_nonneg _)
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    ring

#print axioms modulus

end Lattice.WaveThermal
