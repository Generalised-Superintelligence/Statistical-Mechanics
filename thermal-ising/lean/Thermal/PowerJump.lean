module

public import Thermal.TangentCurve

/-!
# Latent heat at any summable inverse power

The physical energy is the negative of the temperature reading of the
pressure at fixed exchange. Two different energies in periodic Gibbs
states force a corner of the dimensionless pressure in inverse temperature.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Finset
open Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit Thermal.JointPressure
open Thermal.BlockSupport Thermal.ExchangeBox Thermal.Periodic Thermal.SquareSignal
open Thermal.PairReading Thermal.SupportVector
namespace Thermal.PowerJump

variable {p : ℝ} (d : ((2:ℕ):ℝ) < p) {J b : ℝ} {μ ν : Law Plane} {H K : ℕ}

def density (J : ℝ) (μ : Law Plane) (H : ℕ) := -PairReading.energy (inversePower d J) μ H
def jump (p J b : ℝ) := derivWithin (fun t => pressure p t J) (Ioi b) b -
  derivWithin (fun t => pressure p t J) (Iio b) b

include d

theorem temperature_convex (J : ℝ) : ConvexOn ℝ (Ioi 0) (fun t => pressure p t J) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb s
  have z : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb s
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto' (pressure_limit d J z)
    (((pressure_limit d J hx).const_mul a).add ((pressure_limit d J hy).const_mul b))
  intro L
  let P := inversePower d J
  let A := ExchangeBox.cube 2 L
  let f := fun t => freeScore (scaled P t) A
  have w (u v c e : ℝ) (_ : c+e=1) (i : Config A) :
      f (c*u+e*v) i = c*f u i + e*f v i := by
    simp only [f,freeScore,inside,bond_scale,← mul_sum]
    ring
  change Gibbs.free 1 (f (a*x+b*y)) / _ ≤
    a*(Gibbs.free 1 (f x)/_) + b*(Gibbs.free 1 (f y)/_)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (Kink.free_convex zero_lt_one f w _ _ _ _ ha hb s) (by positivity)

theorem support (v : 0 < b) (h : 0 < H) (u : IsGibbs (inversePower d J) b μ)
    (s : invariant μ H) :
    derivWithin (fun t => pressure p t J) (Iio b) b ≤ -density d J μ H ∧
      -density d J μ H ≤ derivWithin (fun t => pressure p t J) (Ioi b) b := by
  have a (y : ℝ) (r : 0 < y) : pressure p b J + (y-b)*(-density d J μ H) ≤ pressure p y J := by
    simpa only [density,neg_neg,offset,sub_self,mul_zero,zero_mul,add_zero] using!
      tangent d J v r h u s J
  have h : b ∈ interior (Ioi 0) := mem_interior_iff_mem_nhds.mpr (Ioi_mem_nhds v)
  have c := temperature_convex d J
  rw [c.leftDeriv_eq_sSup_slope_of_mem_interior h,c.rightDeriv_eq_sInf_slope_of_mem_interior h]
  constructor
  · refine csSup_le ⟨_,b/2,⟨half_pos v,half_lt_self v⟩,rfl⟩ ?_
    rintro _ ⟨y,⟨z,l⟩,rfl⟩
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr l)]
    linarith only [a y z]
  · refine le_csInf ⟨_,b+1,⟨by exact add_pos v zero_lt_one,lt_add_one _⟩,rfl⟩ ?_
    rintro _ ⟨y,⟨z,l⟩,rfl⟩
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr l)]
    linarith only [a y z]

theorem lower (v : 0 < b) (h : 0 < H) (q : 0 < K)
    (u : IsGibbs (inversePower d J) b μ) (w : IsGibbs (inversePower d J) b ν)
    (s : invariant μ H) (t : invariant ν K) :
    |density d J ν K - density d J μ H| ≤ jump p J b := by
  obtain ⟨l,r⟩ := support d v h u s
  obtain ⟨a,d⟩ := support d v q w t
  unfold jump
  exact abs_le.mpr ⟨by linarith only [l,d],by linarith only [r,a]⟩

theorem change (J₀ J : ℝ) (μ : Law Plane) (H : ℕ) :
    density d J μ H = -PairReading.energy (inversePower d J₀) μ H - (J-J₀)*response μ H := by
  have r (i : Plane) :
      localEnergy (inversePower d J) μ i = localEnergy (inversePower d J₀) μ i + (J-J₀)*localSignal μ i := by
    have a := (gain d J 0 1 J J μ i).trans (gain d J₀ 0 1 J J μ i).symm
    simpa only [offset,sub_zero,zero_mul,sub_self,one_mul,mul_zero,add_zero] using! a
  simp only [density,PairReading.energy,PairReading.response,average,r,sum_add_distrib,← mul_sum,
    add_div,mul_div_assoc,neg_add,sub_eq_add_neg]

end Thermal.PowerJump
