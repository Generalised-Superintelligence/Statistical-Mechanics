module

public import Lattice.BoxSmooth

/-!
# First and second Fourier moments after spatial averaging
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
namespace Lattice.BoxMoment

variable {d : Type*} [Fintype d] {S : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H : ℕ} {A R : ℝ}

structure Bounds (F : UnitAddTorus d → ℂ) (C A H : ℝ) : Prop where
  mass_bound : mass F ≤ C*A^2
  second_bound : second F ≤ C*A^2/H^2
  size_bound : size F ≤ C*A/H^(Fintype.card d)
  first_bound : first F ≤ C*A/H^(Fintype.card d)/H

theorem support (r : ∀ i ∈ S, ‖i‖ ≤ R) (H : ℕ) :
    ∀ i ∈ cover S H, ‖i‖ ≤ R+3*(H:ℝ) := by
  intro i₀ hi₀
  obtain ⟨a,ha,l,hl,rfl⟩ := Finset.mem_add.mp hi₀
  obtain ⟨b,hb,k,hk,rfl⟩ := Finset.mem_add.mp ha
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp hb
  have u := r i hi
  have v := BoxSeries.radius hj
  have p := BoxSeries.radius hk
  have q := BoxSeries.radius hl
  linarith [norm_add_le i j,norm_add_le (i+j) k,norm_add_le (i+j+k) l]

theorem raw (f : On S w F) (h : ∀ i, |w i| ≤ A) (t : UnitAddTorus d) : ‖F t‖ ≤ S.card*A := by
  rw [f.wave,poly]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (((mFourier (-i)).norm_coe_le_norm t).trans_eq mFourier_norm)).trans (h _)

theorem mass_bound (f : On S w F) (h : ∀ i, |w i| ≤ A) : mass F ≤ S.card*A^2 := by
  rw [mass,WavePacket.mass f,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) _

theorem contraction (hp : 0 < H) (F : UnitAddTorus d → ℂ) (t : UnitAddTorus d) :
    ‖wave H F t‖ ≤ ‖F t‖ := by
  rw [wave,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (BoxSeries.unit hp _))

theorem smoothing (hp : 0 < H) (F : UnitAddTorus d → ℂ) (t : UnitAddTorus d) :
    ‖wave H F t‖*‖t‖ ≤ ‖multiplier H t‖^2 * ‖F t‖ / H := by
  rw [wave,norm_mul,norm_pow]
  have b := mul_le_mul_of_nonneg_left (BoxSeries.decay hp t)
    (show 0 ≤ ‖multiplier H t‖^2 * ‖F t‖ by positivity)
  convert b using 1 <;> ring

theorem pointwise (f : On S w F) (h : ∀ i, |w i| ≤ A) (hp : 0 < H)
    (t : UnitAddTorus d) :
    ‖wave H F t‖ ≤ ‖multiplier H t‖^2 * (S.card*A) := by
  rw [wave,norm_mul,norm_pow]
  have q := BoxSeries.unit hp t
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) q (by decide : 2 ≤ 3))
    (raw f h t) (norm_nonneg _) (sq_nonneg _)

theorem moment (f : On S w F) (h : ∀ i, |w i| ≤ A) (hp : 0 < H) :
    Bounds (wave H F) S.card A H := by
  have cf := WavePacket.smooth (w:=w) ⟨S,f⟩
  have cm := BoxSeries.continuous (d:=d) H
  have cw : Continuous (wave H F) := by unfold wave; fun_prop
  constructor
  · refine le_trans ?_ (mass_bound f h)
    apply integral_mono (int (by fun_prop)) (int (by fun_prop))
    exact fun t => pow_le_pow_left₀ (norm_nonneg _) (contraction hp _ t) _
  · refine le_trans ?_ (div_le_div_of_nonneg_right (mass_bound f h)
      (sq_nonneg (H:ℝ)))
    rw [mass,← integral_div,second]
    apply integral_mono (int (by fun_prop)) (int (by fun_prop))
    intro t
    dsimp only
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    refine (smoothing hp F t).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (BoxSeries.unit hp _))) (Nat.cast_nonneg _)
  · unfold size
    refine (integral_mono (int (by fun_prop)) (int (by fun_prop)) (pointwise f h hp)).trans_eq ?_
    rw [integral_mul_const,BoxSeries.square d hp]
    ring
  · unfold first
    have g (t : UnitAddTorus d) :
        ‖wave H F t‖*‖t‖ ≤ ‖multiplier H t‖^2 * (S.card*A)/H := by
      refine (smoothing hp F t).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (raw f h t)
        (sq_nonneg _)) (Nat.cast_nonneg _)
    refine (integral_mono (int (by fun_prop)) (int (by fun_prop)) g).trans_eq ?_
    rw [integral_div,integral_mul_const,BoxSeries.square d hp]
    ring

#print axioms moment

end Lattice.BoxMoment
