module

public import Lattice.BoxProfiles

/-!
# A smoothed separator between arbitrary separated subsets of a lattice box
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
namespace Lattice.BoxScreen

universe v
variable {d : Type v} [Fintype d] {S X Y Z : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H r n R : ℕ} {z A C : ℝ}

structure Gap (X Y : Finset (Grid d)) (r : ℕ) : Prop where
  left : ∀ i ∈ X, ‖i‖ ≤ 4*(r:ℝ)
  right : ∀ i ∈ Y, ‖i‖ ≤ 4*(r:ℝ)
  dist : ∀ i ∈ X, ∀ j ∈ Y, (r:ℝ) ≤ ‖i-j‖

def width (r : ℕ) := max 1 (r/16)

def mark (X : Finset (Grid d)) (r : ℕ) (i : Grid d) : ℝ :=
  if ∃ x ∈ X, ‖i-x‖ ≤ (r:ℝ)/3 then 1 else 0

theorem bounds (hr : 1 ≤ r) : 0 < width r ∧ width r ≤ r ∧ (r:ℝ)/32 ≤ width r := by
  unfold width
  refine ⟨by omega,by omega,?_⟩
  have h : r ≤ max 1 (r/16) * 32 := by omega
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast h

theorem one (w : Grid d → ℝ) : BoxSmooth.average 1 w = w := by
  have t : block d 1 = {0} := by
    ext i
    rw [BoxSeries.block,Finset.mem_image,Finset.mem_singleton]
    constructor
    · rintro ⟨v,_,rfl⟩
      funext j
      simp [BoxSeries.index]
    · rintro rfl
      exact ⟨0,Finset.mem_univ _,by ext;simp [BoxSeries.index]⟩
  funext i
  simp [BoxSmooth.average,t]

theorem site (hr : 1 ≤ r) (i : Grid d) (hi : ‖i‖ ≤ 4*(r:ℝ)) (w : Grid d → ℝ)
    (eq : ∀ k, ‖i-k‖ ≤ (r:ℝ)/3 → w k=z) : field (width r) (5*r) w i=z := by
  by_cases p : width r=1
  · rw [p,BoxProfiles.field,BoxSmooth.smooth,one,one,one,BoxProfiles.clip,
      ite_eq_left (BoxProfiles.inside.mpr (by push_cast;linarith))]
    exact eq _ (by rw [sub_self,norm_zero];positivity)
  have m : 16*width r ≤ r := by unfold width at *;omega
  have c : 16*(width r:ℝ) ≤ r := by exact_mod_cast m
  exact BoxProfiles.fixed (bounds hr).1 i _ (by push_cast;linarith) (fun j h => eq j (by linarith))

theorem range (X : Finset (Grid d)) (r : ℕ) (i : Grid d) : mark X r i ∈ unit := by
  unfold mark;split <;> simp [unit]

theorem separated (hr : 1 ≤ r) (h : Gap X Y r) :
    Separator X Y (field (width r) (5*r) (mark X r)) := by
  have p : 0 < (r:ℝ) := by exact_mod_cast hr
  refine ⟨BoxProfiles.in_unit (bounds hr).1 (range X r) _, fun i hi =>
    site hr _ (h.left i hi) _ (fun k e => ?_),fun i hi =>
    site hr _ (h.right i hi) _ (fun k e => ?_)⟩
  · rw [mark,ite_eq_left ⟨i,hi,(norm_sub_rev k i).le.trans e⟩]
  · rw [mark,ite_eq_right]
    rintro ⟨x,hx,g⟩
    have a := norm_sub_le_norm_sub_add_norm_sub x k i
    linarith [norm_sub_rev k x,norm_sub_rev k i,h.dist x hx i hi]

def screen (hr : 1 ≤ r) (h : Gap X Y r) : Cut X Y where
  χ := field (width r) (5*r) (mark X r)
  S := cover (cube d (5*r)) (width r)
  F := BoxProfiles.fourier (width r) (5*r) (mark X r)
  sep := separated hr h
  packet := BoxProfiles.packet _ _ _

theorem radius (hr : 1 ≤ r) (h : Gap X Y r) (i : Grid d) (e : i ∈ (screen hr h).S) :
    ‖i‖ ≤ 8*(r:ℝ) := by
  have q := BoxProfiles.radius (H:=width r) (n:=5*r) e
  have w : (width r:ℝ) ≤ r := by exact_mod_cast (bounds hr).2.1
  push_cast at q
  linarith

theorem count (hr : 1 ≤ r) (h : Gap X Y r) :
    ((screen hr h).S.card:ℝ) ≤ (17*(r:ℝ))^Fintype.card d := by
  have e : (screen hr h).S ⊆ cube d (8*r) := by
    intro i u
    rw [BoxProfiles.inside]
    push_cast
    exact radius hr h i u
  refine (Nat.cast_le.mpr (Finset.card_le_card e)).trans ?_
  rw [BoxProfiles.card]
  have p : (1:ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  gcongr; linarith

theorem moment (hr : 1 ≤ r) (h : Gap X Y r) :
    BoxMoment.Bounds (screen hr h).F ((2*((5*r:ℕ):ℝ)+1)^Fintype.card d) 1 (width r) :=
  BoxProfiles.moment (bounds hr).1 (BoxProfiles.abs_unit (range X r)) _

#print axioms screen

end Lattice.BoxScreen
