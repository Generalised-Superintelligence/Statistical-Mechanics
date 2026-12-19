module

public import Lattice.WaveThermal

/-!
# Local and global estimates for a spatial cutoff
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
namespace Lattice.WaveBare

universe v
variable {d : Type v} [Fintype d] {A B J : Operator (Grid d)}
    {w v : Grid d → ℝ} {F G : UnitAddTorus d → ℂ}
    {g s : UnitAddTorus d → ℝ} {T τ : ℝ}
variable {r L a : ℝ}

def difference (s : UnitAddTorus d → ℝ) (F : UnitAddTorus d → ℂ) (x y : UnitAddTorus d) :=
  ((s y-s x:ℝ):ℂ)*F (x-y)

theorem total (h : Modulus s T L) (f : Plan w F) :
    (∫ x, energy volume (difference s F) x) = ∫ t, ‖F t‖^2 * step s t := by
  have cs := h.cont
  have cf := WavePacket.smooth f
  let k (x t : UnitAddTorus d) := ‖F t‖^2 * |s x-s (x-t)|^2
  have e (x : UnitAddTorus d) : energy volume (difference s F) x = ∫ t, k x t := by
    rw [← integral_sub_left_eq_self (k x) volume x,energy]
    apply integral_congr_ae
    filter_upwards with y
    simp only [k,difference,sub_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    rw [abs_sub_comm,mul_comm]
  simp_rw [e]
  have t : Integrable (Function.uncurry k) (volume.prod volume) :=
    int (by unfold Function.uncurry k;fun_prop)
  rw [integral_integral_swap t]
  simp only [k,integral_const_mul,step]

theorem strong (hs : Occupation s) (h : Modulus s T L) (f : Plan w F) (u : Acts A w)
    (ha : 0 ≤ a) (c : L/T * second F ≤ a^2) :
    Bound (bracket A (op hs)) a := by
  have cf := WavePacket.smooth f
  apply WaveKernel.bound (WaveGenerator.bare hs f u) ha
  refine (total h f).le.trans ?_
  refine le_trans ?_ c
  rw [second,← integral_const_mul]
  apply integral_mono_of_nonneg _ (int (by fun_prop))
  · filter_upwards with t
    refine (mul_le_mul_of_nonneg_left (h.strong t) (sq_nonneg ‖F t‖)).trans_eq ?_
    ring
  · exact ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem weak (hs : Occupation s) (h : Modulus s T L) (f : Plan w F) (u : Acts A w)
    (hr : 0 < r) (ha : 0 ≤ a) (c : L * (mass F/r+r*second F) ≤ a^2) :
    Bound (bracket A (op hs)) a := by
  have cf := WavePacket.smooth f
  apply WaveKernel.bound (WaveGenerator.bare hs f u) ha
  refine (total h f).le.trans ?_
  refine le_trans ?_ c
  rw [mass,second,← integral_div,← integral_const_mul,← integral_add (int (by fun_prop))
    (int (by fun_prop)),← integral_const_mul]
  apply integral_mono_of_nonneg _ (int (by fun_prop))
  · filter_upwards with t
    refine (mul_le_mul_of_nonneg_left (h.weak t) (sq_nonneg ‖F t‖)).trans ?_
    have e : ‖t‖ ≤ 1/r + r*‖t‖^2 := by
      field_simp
      nlinarith [sq_nonneg (r*‖t‖-1)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e h.pos)
      (sq_nonneg ‖F t‖)).trans_eq ?_
    ring
  · exact ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem single (h : Modulus s T L) (f : Plan w F) (i : Grid d) (x : UnitAddTorus d) :
    ‖pair volume (difference s F) (toTorus d (point i)) x‖ ≤ ∫ t, ‖F t‖*|s x-s (x-t)| := by
  have cs := h.cont
  have cf := WavePacket.smooth f
  rw [pair,LatticeFourier.point_transform,← integral_sub_left_eq_self
    (fun t => ‖F t‖*|s x-s (x-t)|) volume x]
  apply norm_integral_le_of_norm_le (int (by fun_prop))
  filter_upwards [coeFn_mFourierLp 2 (-i)] with y e
  rw [e,difference,sub_sub_cancel,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_sub_comm,mul_comm ‖F (x-y)‖]
  exact mul_le_of_le_one_right (by positivity)
    (((mFourier (-i)).norm_coe_le_norm y).trans_eq mFourier_norm)

theorem local_bound (hs : Occupation s) (h : Modulus s T L) (f : Plan w F) (u : Acts A w)
    (i : Grid d) :
    ‖bracket A (op hs) (point i)‖^2 ≤ size F * (L * first F) := by
  have cs := h.cont
  have cf := WavePacket.smooth f
  have j : Represents (bracket A (op hs)) (difference s F) := WaveGenerator.bare hs f u
  let x := toTorus d (point i)
  have inte : Integrable (fun t => ‖pair volume (difference s F) x t‖^2) := by
    have k := j.2 (point i)
    refine ((Lp.memLp (toTorus d (bracket A (op hs) (point i)))).integrable_norm_pow
      (by norm_num : 2 ≠ 0)).congr ?_
    filter_upwards [k] with t e
    rw [e]
  rw [WaveKernel.square j]
  refine (WaveAverage.mixture (a:=fun t => ‖F t‖) (b:=fun t y => |s t-s (t-y)|)
    cf.norm (fun _ => norm_nonneg _) (by unfold Function.uncurry;fun_prop) inte
    (fun t => pow_le_pow_left₀ (norm_nonneg _) (single h f i t) 2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => norm_nonneg _)
  rw [first,← integral_const_mul]
  apply integral_mono_of_nonneg _ (int (by fun_prop))
  · filter_upwards with y
    refine (mul_le_mul_of_nonneg_left (h.weak y) (norm_nonneg (F y))).trans_eq ?_
    ring
  · exact ae_of_all _ fun t => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

#print axioms local_bound
#print axioms strong
#print axioms weak

end Lattice.WaveBare
