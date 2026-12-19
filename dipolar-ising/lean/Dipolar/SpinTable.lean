module

public import Dipolar.SpinWindow
public import Dipolar.PowerGibbs
public import Dipolar.FullCells

/-!
# Gibbs specification of a binary window model

The physical input is an equality of log weights with the infinite-exterior
energy increment. It is required only on arrays equal to the fixed reference
off a finite set. A spin flip requires a reflected copy of the window.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsEnergy
open Dipolar.CellLabels Dipolar.SpinWindow Dipolar.CellScore
open Thermal.SquareSignal
open Thermal.Specification (flip energy energy_flip)
open scoped Classical

namespace Dipolar.SpinTable

variable {n : ℕ} {L : Config → Prop} (r : reads L n)

def state (x : Config) : State := fun i => !x (point i)

theorem unpack (x : Config) : config (state x) = x := by
  ext; simp [config,state]

theorem pack (x : State) : state (config x) = x := GibbsStripes.unique (unpack _)

def code : CellTable.Code (model r) State where
  read x := state (view x)
  write y := lift n (config y)
  recover x h := by rw [unpack,recover h]

theorem binary : ShapeRecord.faithful (model r) (fun _ => atZero) := by
  intro x y h k e
  have v : view x = view y := funext e
  exact (recover h).symm.trans ((congrArg (lift n) v).trans (recover k))

theorem output (x : Config) : (code r).read (lift n x) = state x := by
  change state (view _) = _
  rw [read_lift]

variable {r} {x : Config} {q : {x // L x}} {D : Finset Site}

theorem exterior (u : base (model r) (lift n x) q D) : FiniteChange.Agrees D q.val x := by
  intro i h
  simpa only [model,lift,zero_add] using congrFun (u i h) ⟨0,center n⟩

def plane (D : Finset Site) := D.map point.symm.toEquiv.toEmbedding

theorem plane_mem (a : Plane) : a ∈ plane D ↔ point a ∈ D := by
  simp only [plane,mem_map,Equiv.toEmbedding_apply,AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv]
  exact ⟨fun ⟨i,h,e⟩ => e ▸ (show point (point.symm i) ∈ D by simpa),fun h =>
    ⟨_,h,point.symm_apply_apply _⟩⟩

theorem roundtrip (D : Finset Site) : sites (plane D) = D := by
  ext a
  obtain ⟨i,rfl⟩ := point.surjective a
  change point.toEquiv.toEmbedding i ∈ (plane D).map point.toEquiv.toEmbedding ↔ _
  rw [mem_map',plane_mem]

variable (R : Exponent)

theorem change (J : ℝ) (u : base (model r) (lift n x) q D) :
    energy (R.potential J) (plane D) (state x) - energy (R.potential J) (plane D) (state q.val) =
      R.difference J D q.val x := by
  have h (i : Plane) (v : i ∉ plane D) : state x i = state q.val i := by
    simp only [state,exterior u _ (mt (plane_mem i).mpr v)]
  rw [PowerGibbs.change R J h,roundtrip,unpack,unpack]

def affected (n : ℕ) (i : Plane) := (square n).image (fun a => point i - a)

theorem affected_self (n : ℕ) (i : Plane) : point i ∈ affected n i :=
  mem_image.mpr ⟨0,center n,sub_zero _⟩

theorem edit {i : Plane} (b : affected n i ⊆ D) (u : base (model r) (lift n x) q D) :
    base (model r) (lift n (config (flip i (state x)))) q D := by
  intro j h
  refine Eq.trans ?_ (u j h)
  funext a
  have g : point.symm (a.val+j) ≠ i := by
    intro e
    have v : point i = a.val+j := by rw [← e,point.apply_symm_apply]
    exact h (b (mem_image.mpr ⟨_,a.2,by rw [v,add_sub_cancel_left]⟩))
  simp only [lift,config,Thermal.Specification.flip,g,↓reduceIte]
  simp [state]

variable {W : Type} [Zero W] (P : Weights (model r) W) (β J : ℝ)

def exactEnergy :=
  ∀ q x D, base (model r) (lift n x) q D →
    score P q (lift n x) D 0 = -β * R.difference J D q.val x

theorem flips (h : exactEnergy R P β J) (q : {x // L x}) :
    FullCells.Flips (code r) P (R.potential J) β q (state q.val) := by
  constructor
  · intro i
    refine ⟨point i,fun y _ e => ?_⟩
    change (!atZero (y (point i))) = _
    rw [e]
    simp [model,lift,atZero,state]
  · intro i
    refine ⟨affected n i,fun D b y u v => ?_⟩
    obtain ⟨x,rfl⟩ : ∃ x, y = lift n x := ⟨view y,(recover u).symm⟩
    have z := edit b v
    refine ⟨_,legal_lift r _,z,?_,?_⟩
    · rw [output,pack,output]
    rw [h _ _ _ z,h _ _ _ v,← change R J z,← change R J v,pack,output,
      energy_flip _ ((plane_mem i).mpr (b (affected_self n i)))]
    ring

end Dipolar.SpinTable
