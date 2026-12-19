module

public import Lattice.BoxMoment
public import Lattice.PropagationSmooth

/-!
# Truncated spatial profiles and averages of logarithmic weights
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
namespace Lattice.BoxProfiles

universe v
variable {d : Type v} [Fintype d] {S X Y Z : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H r n R : ℕ} {z A C : ℝ}

def clip (n : ℕ) (w : Grid d → ℝ) (i : Grid d) : ℝ :=
  if i ∈ cube d n then w i else 0

def field (H n : ℕ) (w : Grid d → ℝ) := smooth H (clip n w)

def fourier (H n : ℕ) (w : Grid d → ℝ) :=
  wave H (poly (cube d n) (fun i => (clip n w i:ℂ)))

theorem inside {i : Grid d} : i ∈ cube d n ↔ ‖i‖ ≤ (n:ℝ) := by
  rw [PropagationSmooth.mem_cube,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  apply forall_congr'
  intro j
  rw [Int.norm_eq_abs]
  exact_mod_cast Iff.rfl

theorem card (d : Type*) [Fintype d] (n : ℕ) :
    ((cube d n).card:ℝ) = (2*(n:ℝ)+1)^Fintype.card d := by
  rw [PropagationSmooth.cube,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
    Int.card_Icc,show ((n:ℤ)+1 - -(n:ℤ)).toNat = 2*n+1 by omega]
  push_cast
  rfl

theorem packet (H n : ℕ) (w : Grid d → ℝ) :
    On (cover (cube d n) H) (field H n w) (fourier H n w) := by
  apply BoxSmooth.smooth_on
  exact ⟨fun i e => by simp [clip,e],rfl⟩

theorem plan (H n : ℕ) (w : Grid d → ℝ) :
    Plan (field H n w) (fourier H n w) := ⟨_,packet H n w⟩

theorem radius {i : Grid d} (h : i ∈ cover (cube d n) H) :
    ‖i‖ ≤ (n:ℝ)+3*(H:ℝ) :=
  BoxMoment.support (S:=cube d n) (fun _ e => inside.mp e) H i h

theorem moment (hp : 0 < H) (a : ∀ i, |w i| ≤ A) (n : ℕ) :
    BoxMoment.Bounds (fourier H n w) ((2*(n:ℝ)+1)^Fintype.card d) A H := by
  rw [← card d n]
  have f : On (cube d n) (clip n w) (poly (cube d n) (fun i => (clip n w i:ℂ))) :=
    ⟨fun i e => by simp [clip,e],rfl⟩
  refine BoxMoment.moment f (fun i => ?_) hp
  unfold clip
  split
  · exact a i
  · rw [abs_zero];exact (abs_nonneg _).trans (a i)

theorem fixed (hp : 0 < H) (i : Grid d) (b : ℝ)
    (hi : ‖i‖+3*(H:ℝ) ≤ n) (eq : ∀ k, ‖i-k‖ ≤ 3*(H:ℝ) → w k=b) :
    field H n w i=b := by
  apply BoxSmooth.fixed hp
  intro k e
  have s : ‖k‖ ≤ n := by linarith [norm_sub_norm_le k i,norm_sub_rev k i]
  rw [clip,ite_eq_left (inside.mpr s),eq k e]

theorem in_unit (hp : 0 < H) (h : ∀ i, w i ∈ unit) (n : ℕ) (i : Grid d) :
    field H n w i ∈ unit := by
  apply BoxSmooth.range_smooth hp
  intro j
  unfold clip;split
  · exact h _
  · simp

theorem tag_unit (S : Finset (Grid d)) (i : Grid d) : tag S i ∈ unit := by
  unfold tag; split <;> simp [unit]

omit [Fintype d] in
theorem abs_unit (h : ∀ i, w i ∈ unit) (i : Grid d) : |w i| ≤ 1 := by
  rw [abs_of_nonneg (h i).1]; exact (h i).2

theorem convex (hp : 0 < H) {S : Set ℝ} (c : Convex ℝ S) (h : ∀ i, w i ∈ S) (i : Grid d) :
    BoxSmooth.average H w i ∈ S := by
  rw [BoxSmooth.average,Finset.mul_sum]
  refine c.sum_mem (w:=fun _ => ((H:ℝ)^Fintype.card d)⁻¹) (z:=fun j => w (i-j))
    (fun _ _ => by positivity) ?_ (fun _ _ => h _)
  rw [Finset.sum_const,BoxSeries.card,nsmul_eq_mul,Nat.cast_pow,mul_inv_cancel₀ (by positivity)]

theorem logarithmic (hp : 0 < H) (hz : -1 < z) (h : Level z w) (n : ℕ) :
    Level z (field H n w) := by
  have c : ContinuousOn (logWeight z) unit := by
    apply ContinuousOn.log (by fun_prop : ContinuousOn (fun u : ℝ => 1+u*z) unit)
    intro u hu
    have b := hu.1
    have a := hu.2
    rcases b.eq_or_lt with e|e
    · rw [← e];norm_num
    · nlinarith [mul_pos e (by linarith : 0 < 1+z)]
  have j : Convex ℝ (logWeight z '' unit) := (isPreconnected_Icc.image _ c).convex
  have a (i : Grid d) : clip n w i ∈ logWeight z '' unit := by
    unfold clip;split
    · obtain ⟨v,hv,e⟩ := h i
      exact ⟨v,hv,e.symm⟩
    · exact ⟨0,by simp [unit],by simp [logWeight]⟩
  intro i
  obtain ⟨v,hv,e⟩ := convex hp j (convex hp j (convex hp j a)) i
  exact ⟨v,hv,e.symm⟩

#print axioms logarithmic
#print axioms moment

end Lattice.BoxProfiles
