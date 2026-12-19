module

public import Dipolar.CenteredSquares
public import Dipolar.SpinProbe

/-!
# Symmetry of the full spin table

At full cutoff the exterior condition can be read entirely in
terms of spins and distances. No choice of filtered potential or
path decomposition has to be invariant under the isometry.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsEnergy
open Dipolar.SpinWindow Dipolar.SpinTable Dipolar.CenteredSquares Dipolar.CellLabels
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.KernelMixing
open scoped Classical
namespace Dipolar.SquareLaws

variable {n k N : ℕ} {B : Config → Prop} {r : reads B n}
variable {q : {x // B x}} {W : Type} [Zero W]
variable {P : CellScore.Weights (SpinWindow.model r) W} {β J : ℝ}
variable {p i j : Plane} {e : Plane ≃ Plane} {x : State}

def fixed (q : {x // B x}) (p : Plane) (N n : ℕ) (x : State) :=
  ∀ i j, ¬ near N p i → near n i j → x j = state q.val j

theorem base_iff :
    base (SpinWindow.model r) (lift n (config x)) q (region p N) ↔ fixed q p N n x := by
  constructor
  · intro z i j a d
    have t := congrFun (z (point i) (mt (mem p i N).mp a)) ⟨point j - point i,d⟩
    simp only [SpinWindow.model,lift,sub_add_cancel,config,point.symm_apply_apply] at t
    change x j = !(q.val (point j))
    rw [← t,Bool.not_not]
  · intro z i a
    obtain ⟨l,rfl⟩ := point.surjective i
    funext u
    obtain ⟨j,b⟩ := point.surjective (u.val+point l)
    have d : near n l j := by rw [near,b,add_sub_cancel_right]; exact u.2
    have t := z l j (mt (mem p l N).mpr a) d
    simp only [SpinWindow.model,lift,← b,config,point.symm_apply_apply,t,state,Bool.not_not]

theorem entry (d : (region p N).card + 1 ≤ k) :
    x ∈ (SpinMotion.table P k q (region p N)).states ↔ fixed q p N n x := by
  rw [SpinMotion.entry,← base_iff (r := r)]
  exact ⟨fun t => t.2.1,fun t =>
    TileComparison.bigger (FullCells.all (closed p N) (legal_lift r _) t) d⟩

variable (a : CenteredSquares.Isometry e) (u : ∀ i, state q.val (e i) = state q.val i)
variable {R : Exponent} (g : exactEnergy R P β J)

include a u in
theorem action (d : fixed q p N n x) : fixed q (e p) N n (move e x) := by
  intro i j b c
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [move,Equiv.symm_apply_apply,u]
  exact d i j (mt (preserve a _ _ _).mpr b) ((preserve a _ _ _).mp c)

include g in
theorem score (d : fixed q p N n x) :
    (SpinMotion.table P k q (region p N)).score x =
    -β * (Specification.energy (R.potential J) (plane (region p N)) x -
      Specification.energy (R.potential J) (plane (region p N)) (state q.val)) := by
  have t := (base_iff (r := r)).mpr d
  change CellScore.score P q (lift n (config x)) (region p N) 0 = _
  rw [g q _ _ t,← SpinTable.change R J t,pack]

include g a u in
theorem score_move (d : fixed q p N n x) (k : ℕ) :
    (SpinMotion.table P k q (region (e p) N)).score (move e x) =
      (SpinMotion.table P k q (region p N)).score x := by
  have s := energy_eq R a J (state q.val) p N
  rw [keep u] at s
  rw [score g (action a u d),score g d,energy_eq R a,s]

include g a u in
theorem integral (d : (region p N).card + 1 ≤ k) (h : (region (e p) N).card + 1 ≤ k)
    (f : State → ℝ) :
    ∑ y ∈ (SpinMotion.table P k q (region (e p) N)).states,
      exp ((SpinMotion.table P k q (region (e p) N)).score y) * f y =
    ∑ x ∈ (SpinMotion.table P k q (region p N)).states,
      exp ((SpinMotion.table P k q (region p N)).score x) * f (move e x) := by
  symm
  refine sum_bij (fun x _ => move e x) (fun x t => (entry h).mpr (action a u ((entry d).mp t)))
    (fun _ _ _ _ z => inject _ z) ?_ ?_
  · intro y v
    have b : ∀ i, state q.val (e.symm i) = state q.val i :=
      fun i => (u (e.symm i)).symm.trans (by rw [e.apply_symm_apply])
    have l := action (back a) b ((entry h).mp v)
    rw [Equiv.symm_apply_apply] at l
    exact ⟨_,(entry d).mpr l,undo e.symm y⟩
  intro y v
  rw [score_move a u g ((entry d).mp v)]

theorem area (p : Plane) (N : ℕ) : (region p N).card = (2*N+1)^2 := by
  rw [region,card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

theorem mean (f : Test Plane) :
    means (SpinProbe.law P q k (region p N)) f =
      CellExpectation.average (SpinMotion.table P k q (region p N)) f := by
  have v : (SpinMotion.table P k q (region p N)).states.Nonempty := CellTable.live ..
  rw [means,SpinProbe.law,TableLaw.mean (SpinMotion.table P k q (region p N)) v (fun x => f x)]
  simp only [CellExpectation.average,TableLaw.prob,Cavity.recover v,div_mul_eq_mul_div,← sum_div]

include g a u in
theorem means_move (p : Plane) (N : ℕ) (i : Plane) :
    means (SpinProbe.law P q ((2*N+1)^2+1) (region (e p) N)) (spin (e i)) =
      means (SpinProbe.law P q ((2*N+1)^2+1) (region p N)) (spin i) := by
  have d := (congrArg Nat.succ (area p N)).le
  have h := (congrArg Nat.succ (area (e p) N)).le
  have y := integral a u g d h (fun _ => 1)
  simp only [mul_one] at y
  rw [mean,mean,CellExpectation.average,CellExpectation.average,Cavity.mass,Cavity.mass,y,
    integral a u g d h]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have z : spin (e i) (move e x) = spin i x := by
    change Cuts.sign (move e x) (e i) = Cuts.sign x i
    simp only [Cuts.sign,move,e.symm_apply_apply]
  rw [z]

end Dipolar.SquareLaws
