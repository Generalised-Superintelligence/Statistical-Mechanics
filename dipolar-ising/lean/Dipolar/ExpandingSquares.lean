module

public import Dipolar.SquareLaws
public import Dipolar.SpinDecay
public import Dipolar.BinaryEnergy

/-!
# Growing boxes with an exterior stripe

A flip at any fixed site eventually preserves admissibility. Leaving
out its center forces the reference spin. A change of center costs
a sum of a fixed column of the spatial kernel off a growing set.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.GibbsEnergy
open Dipolar.LabelSlope Dipolar.SpinCutoff Dipolar.ThermalInput Dipolar.CellHamiltonian
open Dipolar.SpinProbe Dipolar.CenteredSquares
open Thermal Thermal.Pure Thermal.KernelMixing Thermal.SquareSignal
open scoped Classical
namespace Dipolar.ExpandingSquares

variable {A Λ W : Type} [Zero W] [Fintype A] {M : CellLabels.System A Λ}
variable {d : CellTable.Code M State} {P : CellScore.Weights M W}
variable {q : Λ} {β : ℝ} {U : Specification.Pair Plane} {x : State}

theorem inside (f : FullCells.Flips d P U β q x) (p i : Plane) :
    ∀ᶠ N in atTop, ∃ j ∈ region p N,
      TableLaw.flips (CellTable.family d P ((2*N+1)^2+1) q (region p N) 0) U β i ∧
      TableLaw.agrees (CellTable.family d P ((2*N+1)^2+1) q (region p N) 0)
        (CellTable.family d P ((2*N+1)^2+1) q ((region p N).erase j) 0) x i := by
  obtain ⟨j,coin⟩ := f.pin i
  obtain ⟨R,step⟩ := f.edit i
  filter_upwards [covers p R,grows p j] with N h y
  let D := region p N
  have z := closed p N
  rw [← SquareLaws.area p N]
  refine ⟨j,y,?_,?_,?_⟩
  · intro a t
    obtain ⟨s,b,rfl⟩ := (CellTable.entry d P _ _).mp t
    obtain ⟨u,l,v,e,k⟩ := step D h s b.1 b.2.1
    refine ⟨(CellTable.entry d P _ _).mpr ⟨u,FullCells.all z l v,e⟩,?_⟩
    change CellScore.score P q (d.write (Specification.flip i (d.read s))) D 0 =
      CellScore.score P q (d.write (d.read s)) D 0 + _
    rw [← e,d.recover _ l,d.recover _ b.1,k]
  · intro a t
    obtain ⟨s,b,rfl⟩ := (CellTable.entry d P _ _).mp t
    exact (CellTable.entry d P _ _).mpr ⟨s,FullCells.all z b.1
      (fun j v => b.2.1 j (fun k => v (mem_erase.mp k).2)),rfl⟩
  · intro a t
    obtain ⟨s,b,rfl⟩ := (CellTable.entry d P _ _).mp t
    have k := b.2.1 _ (notMem_erase j D)
    refine ⟨coin s b.1 k,?_⟩
    change CellScore.score P q (d.write (d.read s)) (D.erase j) 0 ≤
      CellScore.score P q (d.write (d.read s)) D 0
    rw [d.recover _ b.1,CellScore.part P q s 0 (show {j} ⊆ D from singleton_subset_iff.mpr y),
      sdiff_singleton_eq_erase]
    simp [CellScore.score,CellScore.single,CellScore.between,CellScore.row,k,P.label,P.clean,P.vanish]

variable {O : OrbitPair} {c : O.Setup} {z : ℕ → ℝ} {w : ℝ} {v : 0 < β}
variable (b : CellTest.Estimates (tables c v.le))
variable (r : TunedStrip.Roots (CellTest.data (tables c v.le)) z w)

def sequence (c : O.Setup) (β w : ℝ) (q : O.Label) (p : Plane) (N : ℕ) :=
  law (weights c β w) q ((2*N+1)^2+1) (region p N)

def current (h : ℕ) (t : Bool) (β w : ℝ) := Crossing.shift β (GibbsStability.exchange t h) h w

include b r in
theorem limits (q : O.Label) (p i : Plane) :
    ∀ᶠ N in atTop, Specification.balanced (O.R.potential (O.current β w)) β i
      (sequence c β w q p N) ∧
      Specification.errorAt (SpinTable.state q.val) i (sequence c β w q p N) ≤
        StripStep.η (CellTest.data (tables c v.le)) := by
  have s := CellTest.tests b
  filter_upwards [inside (BinaryEnergy.physical_flips c v w q) p i] with N a
  obtain ⟨j,k,l,f⟩ := a
  have u := TunedStrip.live b.rates s r ((2*N+1)^2) q (region p N)
  exact ⟨TableLaw.balance _ u l,(TableLaw.pin _ u (TunedStrip.live b.rates s r
    ((2*N+1)^2) q ((region p N).erase j)) f).trans
    (TunedStrip.vacancy b.rates s r ((2*N+1)^2) q _ j k)⟩

include b r in
theorem compare (q : O.Label) (p a i : Plane) :
    Tendsto (fun N => means (sequence c β w q p N) (spin i) -
      means (sequence c β w q a N) (spin i)) atTop (𝓝 0) := by
  have e := MatrixMass.rows (MatrixMass.transpose (SpinDecay.mass b)) (point i)
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨S,tail⟩ := summable_iff_vanishing_norm.mp e (ε/5) (by positivity)
  filter_upwards [covers p S,covers a S] with N x y
  have z := SpinDecay.compare b r q (region p N) (region a N) ((2*N+1)^2) (local_spin i)
  simp only [sites,map_singleton,Equiv.toEmbedding_apply,AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv,sum_singleton] at z
  have l (D : Finset Site) (u : Disjoint D S) :
      2*‖spin i‖ * (∑ k ∈ D, SpinDecay.envelope c v.le k (point i)) ≤ 2*(ε/5) := by
    have m : |∑ k ∈ D, SpinDecay.envelope c v.le k (point i)| < ε/5 := by
      rw [← Real.norm_eq_abs]
      exact tail D u
    exact mul_le_mul ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (norm_spin_le i)))
      (le_abs_self _ |>.trans m.le) (sum_nonneg fun _ _ => (SpinDecay.mass b).nn ..) (by norm_num)
  rw [dist_zero_right,Real.norm_eq_abs]
  exact lt_of_le_of_lt (z.trans (add_le_add (l _ (disjoint_left.mpr fun k t d =>
    (mem_sdiff.mp t).2 (y d))) (l _ (disjoint_left.mpr fun k t d => (mem_sdiff.mp t).2 (x d)))))
    (by linarith only [pos])

include b r in
theorem estimates (q : O.Label) (p : Plane) :
    Phase.Estimates (SpinTable.state q.val) (StripStep.η (CellTest.data (tables c v.le)))
      (Crossing.Related (SpinTable.state q.val)) (SpinDecay.kernel b) (sequence c β w q p) := by
  constructor
  · intro i δ pos
    exact (limits (v := v) b r q p i).mono fun _ h => h.2.trans (le_add_of_nonneg_right pos.le)
  · intro S T f g hf hg d δ pos
    exact Eventually.of_forall fun N =>
      (SpinDecay.control b r q (region p N) ((2*N+1)^2) S T f g hf hg d).trans
        (le_add_of_nonneg_right pos.le)
  · rintro i j ⟨e,a,u,rfl⟩
    have h := BinaryEnergy.physical_energy c v w
    exact (compare (v := v) b r q (e p) p (e i)).congr (fun N =>
      congrArg (fun t => t - means (sequence c β w q p N) (spin (e i)))
        (SquareLaws.means_move a u h p N i))

include b r in
theorem ordered (q : O.Label) :
    ∃ μ : Law Plane,
      Phase.Ordered (O.R.potential (O.current β w)) β (SpinTable.state q.val)
        (StripStep.η (CellTest.data (tables c v.le))) (Crossing.Related (SpinTable.state q.val)) μ ∧
      Controlled (SpinDecay.kernel b) μ := by
  exact Phase.exists_ordered (WeakLimit.inversePower_affine O.R.dim)
    (tendsto_const_nhds (x := O.current β w))
    (fun i => (limits (v := v) b r q 0 i).mono fun _ h => h.1) (estimates (v := v) b r q 0)

end Dipolar.ExpandingSquares
