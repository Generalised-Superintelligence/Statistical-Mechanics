module

public import Lattice.RootSide

/-!
# Geometric constraints on the limiting marked configurations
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
namespace Lattice.RootProfile

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

def Ordered (φ : Height d) (A : Set (d → ℤ)) :=
  ∀ i j, φ i < φ j → j ∈ A → i ∈ A

structure Profile (φ : Height d) (A B V : Set (d → ℤ)) : Prop where
  first : Ordered φ A
  second : Ordered φ B
  varies : (∃ i, i ∈ B) ∧ ∃ j, j ∉ B
  same : ∀ i, i ∉ V → (i ∈ A ↔ i ∈ B)
  side : (∀ i, 0 ≤ φ i → i ∈ A ∨ i ∈ B → i ∈ V) ∨
    (∀ i, φ i ≤ 0 → i ∈ A ∧ i ∈ B)

variable {L : ℕ → ℝ} {m : ℕ → d → ℤ} {g : Covector d} {c : ℝ}
  {u v : ℕ → d → ℝ} {A B V : Set (d → ℤ)}

theorem inner (h : Flat D L m g c) (a : Realized D L m u A)
    (t : ∀ i, ∀ᶠ n in atTop, i ∈ V ↔ ActiveTube.unstable (L n • D) (m n+i))
    (w : d → ℝ) (nw : ‖w‖ ≤ 3) (out : c < g w) {i : d → ℤ}
    (hi : 0 ≤ height g i) (ia : i ∈ A) : i ∈ V := by
  have e : 0 < (g w-c)/2 := by linarith
  obtain ⟨n,cut,eq,act⟩ := ((h i _ e).and ((a.2 i).and (t i))).exists
  exact act.mpr ⟨u n,w,(a.1 n).trans (by norm_num),nw,eq.mp ia,
    (cut w nw).2 (by linarith)⟩

theorem profile (ng : g ≠ 0) (h : Flat D L m g c) (a : Realized D L m u A)
    (b : Realized D L m v B)
    (t : ∀ i, ∀ᶠ n in atTop, i ∈ V ↔ ActiveTube.unstable (L n • D) (m n+i)) :
    Profile (height g) A B V := by
  refine ⟨fun _ _ => ordered h a,fun _ _ => ordered h b,nonconstant h b ng,?_,?_⟩
  · intro i no
    obtain ⟨n,act,x,y⟩ := ((t i).and ((a.2 i).and (b.2 i))).exists
    rw [x,y]
    exact ActiveTube.stable_membership (mt act.mpr no) _ _
      ((a.1 n).trans (by norm_num)) ((b.1 n).trans (by norm_num))
  · by_cases yes : ∃ w : d → ℝ, ‖w‖ ≤ 3 ∧ c < g w
    · obtain ⟨w,nw,out⟩ := yes
      exact Or.inl fun _ hi z => z.elim (inner h a t w nw out hi) (inner h b t w nw out hi)
    · exact Or.inr fun i hi => ⟨outer h a ng yes i hi,outer h b ng yes i hi⟩

variable {X : Type*} {bnd : Bornology.IsBounded D} {a : ℕ → Frame bnd X}
  {z : State X d}

theorem from_atoms [TopologicalSpace X] (ng : g ≠ 0)
    (h : Flat D (fun n => (a n).L) m g c) (hu : ∀ n, u n ∈ unitCell)
    (s : Tendsto (fun n => atom (a n) (m n) (u n)) atTop (𝓝 z)) :
    Profile (height g) (bits z.2.1) (bits z.2.2.1) (bits z.2.2.2) := by
  refine profile (u := fun n => (a n).θ) (v := u) ng h
    ⟨fun n => cell_norm (a n).cell,?_⟩ ⟨fun n => cell_norm (hu n),?_⟩ ?_
  · intro i
    filter_upwards [s.eventually (read (P := fun z : State X d => z.2.1)
      (by fun_prop) z i)] with n hn
    rw [bit,← hn]
    simp only [atom,encode,decide_eq_true_eq,view,mem_ofPred_eq]
    exact sampled _ _ _ (a n).cell _
  · intro i
    filter_upwards [s.eventually (read (P := fun z : State X d => z.2.2.1)
      (by fun_prop) z i)] with n hn
    rw [bit,← hn]
    simp only [atom,ref,encode,decide_eq_true_eq,mem_ofPred_eq]
  · intro i
    filter_upwards [s.eventually (read (P := fun z : State X d => z.2.2.2)
      (by fun_prop) z i)] with n hn
    rw [bit,← hn]
    simp only [atom,encode,decide_eq_true_eq,view,mem_ofPred_eq]
    exact (a n).exactV _

#print axioms from_atoms

end Lattice.RootProfile
