module

public import Thermal.Periodic

/-!
# Supporting planes for temperature and exchange

Absorb inverse temperature into the pair interaction. The same
conditional comparison then allows *both* temperature and exchange
to change, with one boundary loss for each interaction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit
open Thermal.BlockSupport Thermal.ExchangeBox Thermal.Periodic Thermal.SquareSignal
namespace Thermal.JointPressure

variable {I : Type}

def scaled (P : Pair I) (b : ℝ) : Pair I where
  K i j := b * P.K i j
  sym i j := by rw [P.sym i j]
  diagonal i := by rw [P.diagonal,mul_zero]
  finite i := by
    simp only [abs_mul]
    exact (P.finite i).mul_left _

variable (P : Pair I) (b : ℝ) (A : Finset I)

theorem bond_scale (i j : I) (x : Config I) :
    bond (scaled P b) x i j = b * bond P x i j := by
  simp only [bond,scaled,mul_assoc]

theorem row_scale (i : I) (x : Config I) :
    row (scaled P b) i x = b * row P i x := by
  simp only [Specification.row,bond_scale,tsum_mul_left]

theorem energy_scale (x : Config I) : energy (scaled P b) A x = b * energy P A x := by
  simp only [energy,row_scale,bond_scale,← mul_sum,mul_sub,mul_div_assoc]

theorem loss (v : 0 < b) : leak (scaled P b) A = b * leak P A := by
  simp only [leak,scaled,abs_mul,abs_of_pos v,tsum_mul_left,← mul_sum,← mul_sub]

variable [DecidableEq I]

theorem partition (v : 0 < b) :
    Gibbs.free 1 (freeScore (scaled P b) A) = b * Gibbs.free b (freeScore P A) := by
  have z : ∀ y, freeScore (scaled P b) A y = b * freeScore P A y := by
    intro y
    simp only [freeScore,inside,bond_scale,← mul_sum]
    ring
  simp only [Gibbs.free,Gibbs.Z,one_mul,z,div_one,mul_div_cancel₀ _ v.ne']

theorem gibbs {μ : Law I} (a : IsGibbs P b μ) : IsGibbs (scaled P b) 1 μ := by
  intro D f c
  rw [a D f c]
  simp only [resample,prob,Specification.mass,energy_scale,neg_mul,one_mul]

variable {s β γ J K : ℝ} (hs : ((2:ℕ):ℝ) < s)

theorem pressure_limit (J : ℝ) (v : 0 < β) :
    Tendsto (fun L => Gibbs.free 1 (freeScore (scaled (inversePower hs J) β) (ExchangeBox.cube 2 L)) /
      Fintype.card (Box 2 L)) atTop (𝓝 (pressure s β J)) := by
  simp only [partition _ β _ v,mul_div_assoc]
  exact (free_limit hs J v).const_mul β

theorem loss_limit (J : ℝ) (v : 0 < β) :
    Tendsto (fun L => leak (scaled (inversePower hs J) β) (ExchangeBox.cube 2 L) / Fintype.card (Box 2 L))
      atTop (𝓝 0) := by
  simp only [loss _ β _ v,mul_div_assoc]
  simpa only [mul_zero] using (leak_limit hs J).const_mul β

theorem support (v : 0 < β) (y : 0 < γ) {μ : Law Plane} (g : IsGibbs (inversePower hs J) β μ)
    (f : Plane → ℝ) (a : ∀ i, f i =
      ∫ x, rowGain (scaled (inversePower hs J) β) (scaled (inversePower hs K) γ) i x
        ∂(μ : Measure State)) {H : ℕ} (p : 0 < H) (q : Repeats H f) :
    pressure s β J + average f H ≤ pressure s γ K := by
  have u : Tendsto (fun n => n * H) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n p) tendsto_id
  have right := ((pressure_limit hs K y).comp u).add
    (((((loss_limit hs J v).comp u).const_mul 5).add ((loss_limit hs K y).comp u)).div_const 2)
  rw [mul_zero,add_zero,zero_div,add_zero] at right
  apply le_of_tendsto_of_tendsto' (((pressure_limit hs J v).comp u).add (period_limit q)) right
  intro n
  have h := row_support (scaled (inversePower hs J) β) (scaled (inversePower hs K) γ)
    (ExchangeBox.cube 2 (n*H)) zero_lt_one (gibbs _ _ g) f (fun i => (a i).le)
  rw [sum_cube] at h
  have d := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card (Box 2 (n*H))))
  rw [add_div,add_div,div_right_comm _ (2:ℝ),add_div,mul_div_assoc] at d
  exact d

end Thermal.JointPressure
