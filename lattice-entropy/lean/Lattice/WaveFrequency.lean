module

public import Lattice.WavePacking

/-!
# Fourier translation control from a finite spatial radius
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
open Lattice.Angular (wrap)
open Lattice.WaveLift (short project)
open Lattice.WavePacket (On poly)
open Lattice.WavePacking (ShiftBound)
open Real
namespace Lattice.WaveFrequency

variable {d : Type*} [Fintype d] {S : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {R L : ℝ}

theorem angle (i : Grid d) (z : d → ℝ) :
    mFourier i (wrap z) = Complex.exp (Complex.I *
      ((∑ j, 2*π*(i j:ℝ)*z j : ℝ):ℂ)) := by
  simp only [mFourier,ContinuousMap.coe_mk,wrap,fourier_coe_apply,← Complex.exp_sum,
    Complex.ofReal_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem oscillation (i : Grid d) (t : UnitAddTorus d) :
    ‖mFourier i t-1‖ ≤ 8 * Fintype.card d * ‖i‖ * ‖t‖ := by
  have z : mFourier i t = Complex.exp (Complex.I *
      ((∑ j, 2*π*(i j:ℝ)*short t j : ℝ):ℂ)) := by
    rw [← angle,project]
  rw [z]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _j : d, 2*4*‖i‖*‖t‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul,norm_mul, Real.norm_eq_abs (r:=π),abs_of_pos pi_pos]
      have h : ‖(i j:ℝ)‖ ≤ ‖i‖ := by
        rw [Real.norm_eq_abs,← Int.norm_eq_abs]
        exact norm_le_pi_norm i j
      have l := (norm_le_pi_norm (short t) j).trans (WaveLift.size t)
      norm_num
      gcongr
      all_goals first | linarith [pi_le_four] | simpa using h | simpa using l
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ];ring

theorem lower (t : UnitAddTorus d) (j : d) :
    4*‖t j‖ ≤ ‖mFourier (Pi.single j 1) t - 1‖ := by
  let a := short t j
  have e : (a:UnitAddCircle) = t j := congrFun (project t) j
  have u : |a| ≤ 1/2 := WaveLift.entry t j
  have v : ‖t j‖ = |a| := by
    rw [← e,AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero,abs_one];exact u
  have q : mFourier (Pi.single j 1) t =
      Complex.exp (Complex.I * ((2*π*a:ℝ):ℂ)) := by
    rw [mFourier_single,← e,fourier_coe_apply]
    push_cast
    ring_nf
  rw [q,v,Complex.norm_exp_I_mul_ofReal_sub_one,show 2*π*a/2=π*a by ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h : |π*a| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]; nlinarith [pi_pos]
  have r := Real.mul_abs_le_abs_sin h
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_ne_zero] at r
  linarith

theorem translation (f : On S w F) (hR : 0 ≤ R) (sup : ∀ i ∈ S, ‖i‖ ≤ R) :
    ShiftBound F L ((8*Fintype.card d * R * L)^2 * mass F) := by
  intro r hr
  rw [WavePacket.shift f,mass,WavePacket.mass f,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (|w i|^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (oscillation i r).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (sup i hi) (by positivity)) hr (norm_nonneg _) (by positivity))

#print axioms translation
#print axioms lower

end Lattice.WaveFrequency
