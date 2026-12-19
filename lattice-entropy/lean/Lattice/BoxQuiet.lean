module

public import Lattice.BoxScreen

/-!
# Agreement of the smoothed and sharp profiles away from exceptional sites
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
namespace Lattice.BoxQuiet

universe v
variable {d : Type v} [Fintype d] {S X Y Z : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H r n R : ℕ} {z A C : ℝ}
variable {u t : ℝ} {E : Finset (Grid d)} {i j : Grid d}

def Same (X Y Z : Finset (Grid d)) (i j : Grid d) : Prop :=
  (i ∈ X ↔ j ∈ X) ∧ (i ∈ Y ↔ j ∈ Y) ∧ (i ∈ Z ↔ j ∈ Z)

def Stable (X Y Z : Finset (Grid d)) (H R : ℕ) (E : Finset (Grid d)) : Prop :=
  ∀ i, ‖i‖ ≤ 15*(R:ℝ) → i ∉ E → ∀ j, ‖i-j‖ ≤ 9*(H:ℝ) → Same X Y Z i j

def good (X Y Z : Finset (Grid d)) (H : ℕ) (i : Grid d) : ℝ :=
  if ∀ j, ‖i-j‖ ≤ 6*(H:ℝ) → Same X Y Z i j then 1 else 0

def mask (X Y Z : Finset (Grid d)) (H R : ℕ) (i : Grid d) :=
  1 - field H (20*R) (good X Y Z H) i

def θ (d : Type v) [Fintype d] (R : ℕ) :=
  field R (12*R) (fun _ : Grid d => (1:ℝ))

omit [Fintype d] in
theorem join {k : Grid d} (a : Same X Y Z k i) (b : Same X Y Z k j) : Same X Y Z i j :=
  ⟨a.1.symm.trans b.1,a.2.1.symm.trans b.2.1,a.2.2.symm.trans b.2.2⟩

theorem good_unit (X Y Z : Finset (Grid d)) (H : ℕ) (i : Grid d) : good X Y Z H i ∈ unit := by
  unfold good;split <;> simp [unit]

theorem mask_unit (hp : 0 < H) (X Y Z : Finset (Grid d)) (R : ℕ) (i : Grid d) :
    mask X Y Z H R i ∈ unit := by
  have v := BoxProfiles.in_unit hp (good_unit X Y Z H) (20*R) i
  exact ⟨sub_nonneg.mpr v.2,sub_le_self _ v.1⟩

theorem off (hp : 0 < H) (hr : H ≤ R) (e : Stable X Y Z H R E)
    (hi : ‖i‖ ≤ 15*(R:ℝ)) (h : i ∉ E) :
    mask X Y Z H R i = 0 := by
  have le : (H:ℝ) ≤ R := by exact_mod_cast hr
  refine sub_eq_zero.mpr (BoxProfiles.fixed hp i 1 (by push_cast;linarith) ?_).symm
  intro k hk
  rw [good,ite_eq_left]
  intro j hj
  exact join (e i hi h k (by linarith))
    (e i hi h j (by linarith [norm_sub_le_norm_sub_add_norm_sub i k j]))

theorem witness (hp : 0 < H) (a : mask X Y Z H R i ≠ 1) :
    ∃ k, ‖i-k‖ ≤ 3*(H:ℝ) ∧ ‖k‖ ≤ 20*(R:ℝ) ∧ ∀ j, ‖k-j‖ ≤ 6*(H:ℝ) → Same X Y Z k j := by
  by_contra! h
  apply a
  unfold mask BoxProfiles.field
  rw [sub_eq_self]
  apply BoxSmooth.fixed hp
  intro k hk
  unfold BoxProfiles.clip
  split
  · next hk' =>
      have w := BoxProfiles.inside.mp hk'
      push_cast at w
      rw [good,ite_eq_right]
      intro q
      obtain ⟨j,hj,e⟩ := h k hk w
      exact e (q j hj)
  · rfl

theorem agree (hp : 0 < H) (hr : H ≤ R) (a : mask X Y Z H R i ≠ 1)
    (h : ∀ k, Same X Y Z i k → w k=w i) :
    w i = field H (26*R) w i := by
  obtain ⟨k,hk,p,q⟩ := witness hp a
  have le : (H:ℝ) ≤ R := by exact_mod_cast hr
  symm
  apply BoxProfiles.fixed hp
  · push_cast;linarith [norm_sub_norm_le i k]
  intro j hj
  exact h j (join (q i (by rw [norm_sub_rev];linarith)) (q j (by
    linarith [norm_sub_le_norm_sub_add_norm_sub k i j,norm_sub_rev k i])))

theorem smoothed (hp : 0 < H) (hr : H ≤ R) (hz : -1 < z) (hu : u ∈ unit) (ht : t ∈ unit)
    (X Y Z : Finset (Grid d)) :
    Smoothed X Y (logProfile X Y Z u t z)
      (field H (26*R) (logProfile X Y Z u t z))
      (field H (26*R) (tag X)) (field H (26*R) (tag Y)) (mask X Y Z H R) z := by
  refine ⟨BoxProfiles.logarithmic hp hz (TiltProfile.level _ _ _ hu ht _) _,
    BoxProfiles.in_unit hp (BoxProfiles.tag_unit _) _,
    BoxProfiles.in_unit hp (BoxProfiles.tag_unit _) _,mask_unit hp X Y Z R,fun i a =>
      ⟨agree hp hr a ?_,agree hp hr a ?_,agree hp hr a ?_⟩⟩
  · intro k e
    simp only [logProfile,TiltProfile.profile,e.1,e.2.1,e.2.2]
    split_ifs <;> rfl
  · intro k e; simp only [tag,e.1]
  · intro k e; simp only [tag,e.2.1]

theorem far_support (i : Grid d) (e : 15*(R:ℝ) < ‖i‖) : θ d R i=0 := by
  apply (BoxProfiles.packet R (12*R) (fun _ : Grid d => (1:ℝ))).support
  intro h
  have s := BoxProfiles.radius h
  push_cast at s
  linarith

theorem inner (hR : 0 < R) (i : Grid d) (e : ‖i‖ ≤ 8*(R:ℝ)) : θ d R i=1 :=
  BoxProfiles.fixed hR i 1 (by push_cast;linarith) fun _ _ => rfl

#print axioms smoothed

end Lattice.BoxQuiet
