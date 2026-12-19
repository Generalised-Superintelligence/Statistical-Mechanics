module

public import Lattice.RootIntegral

/-!
# A common subsequence and boundary measure for all local statistics
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.RootAverage
open Lattice.RootLimit
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.PlaneLimit Lattice.Atoms
open Lattice.RootNormal
open Lattice.RootPlane
open Lattice.RootMark
open Lattice.RootSide
open Lattice.RootProfile
open Lattice.RootTypical
open Lattice.RootIdentity
open Lattice.RootLayer
namespace Lattice.RootSequence

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

abbrev Box (d : Type*) [Fintype d] (R : ℝ) := ↥(Metric.closedBall (0 : d → ℝ) R)

theorem mark_bound {R L : ℝ} (rad : ∀ x ∈ D, ‖x‖ ≤ R) (large : 1 ≤ L)
    {m : d → ℤ} (active : ActiveTube.unstable (L • D) m) :
    L⁻¹ • latticeCast m ∈ Metric.closedBall (0 : d → ℝ) (|R|+3) := by
  obtain ⟨u,_,hu,_,inside,_⟩ := active
  have pos := zero_lt_one.trans_le large
  have b := rad _ ((mem_smul_set_iff_inv_smul_mem₀ pos.ne' _ _).mp inside)
  rw [smul_add] at b
  have t : ‖L⁻¹ • u‖ ≤ 3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_eq_div]
    exact (div_le_self (norm_nonneg _) large).trans hu
  rw [Metric.mem_closedBall,dist_zero_right]
  calc
    _ = ‖L⁻¹ • latticeCast m + L⁻¹ • u - L⁻¹ • u‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (b.trans (le_abs_self _)) t

variable {L : ℕ → ℝ} {θ : ℕ → d → ℝ}

theorem build (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Continuum.GraphWindow.Smooth (region D))
    (large : Tendsto L atTop atTop) (size : ∀ i, 1 ≤ L i)
    (cell : ∀ i, θ i ∈ unitCell) :
    ∃ (R C : ℝ) (a : ℕ → Frame bd (Box d R)) (ν : FiniteMeasure (State (Box d R) d))
      (k : ℕ → ℕ), StrictMono k ∧ Limit a Subtype.val ν C ∧
      (∀ i, (a i).L = L (k i)) ∧ (∀ i, (a i).θ = θ (k i)) := by
  obtain ⟨R,rad⟩ := bd.exists_norm_le
  let X := Box d (|R|+3)
  let z : X := ⟨0,Metric.mem_closedBall_self (by positivity)⟩
  have : Nonempty X := ⟨z⟩
  obtain ⟨C,c,h⟩ := ActiveTube.common_exact D bd sm
  have data (n) : ∃ b : Frame bd X, b.L = L n ∧ b.θ = θ n ∧
      areaInv d b.L * b.V.card ≤ C ∧
      ∀ m ∈ b.V, (b.mark m).val = b.L⁻¹ • latticeCast m := by
    obtain ⟨V,_,count,_,_,_,exactV⟩ := h _ (size n)
    let point (m : d → ℤ) : X := if p : m ∈ V then
      ⟨(L n)⁻¹ • latticeCast m,mark_bound rad (size n) ((exactV _).mp p)⟩ else z
    refine ⟨⟨L n,size n,θ n,cell n,V,exactV,point⟩,rfl,rfl,count,?_⟩
    intro m hm
    change m ∈ V at hm
    simp [point,hm]
  choose a e f area mark using data
  obtain ⟨ν,k,hk,w⟩ := RootLimit.extract op a area
  have position : Positioned a Subtype.val :=
    ⟨isometry_subtype_coe,mark,large.congr fun i => (e i).symm⟩
  exact ⟨|R|+3,C,a ∘ k,ν,k,hk,
    ⟨subsequence position hk.tendsto_atTop,op,c,fun i => area (k i),w⟩,
    fun i => e (k i),fun i => f (k i)⟩

theorem pick (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Continuum.GraphWindow.Smooth (region D))
    (large : Tendsto L atTop atTop) (cell : ∀ i, θ i ∈ unitCell) :
    ∃ (R C : ℝ) (a : ℕ → Frame bd (Box d R)) (ν : FiniteMeasure (State (Box d R) d))
      (k : ℕ → ℕ), StrictMono k ∧ Limit a Subtype.val ν C ∧
      (∀ i, (a i).L = L (k i)) ∧ (∀ i, (a i).θ = θ (k i)) := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (large.eventually (eventually_ge_atTop 1))
  obtain ⟨R,C,a,ν,k,hk,t,e,f⟩ := build op bd sm (large.comp (tendsto_add_atTop_nat N))
    (fun i => h _ (Nat.le_add_left N i)) (θ := fun i => θ (i+N)) (fun i => cell _)
  exact ⟨R,C,a,ν,fun i => k i+N,fun _ _ lt => Nat.add_lt_add_right (hk lt) _,t,e,f⟩

#print axioms pick

end Lattice.RootSequence
