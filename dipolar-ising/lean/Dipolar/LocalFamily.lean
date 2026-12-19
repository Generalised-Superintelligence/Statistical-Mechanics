module

public import Dipolar.EnergyList

/-!
# Counting compact modifications

Every modified site is reachable from an anchor through modified sites
at unit steps in the maximum norm. An induction along these steps puts
the entire modification in one outer tile. The diameter enters only
the boundary loss and the upper bound on the size of the tile.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow Dipolar.CellLabels
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open scoped Classical
open Dipolar.BlockDefect (ground nonempty injective pad ext_pad)
namespace Dipolar.LocalFamily

variable {h : ℕ} {t : Bool} {c : Choice h t} {q : Labels h t}
  {D : Finset Site} {a b i : Site} {x : Config}
variable {ι : Type} {F : Config → Site → ι → Config} {k : ι}

structure Shape (F : Config → Site → ι → Config) : Prop where
  anchor : ∀ x a k, F x a k a ≠ x a
  bounded : ∃ d : ℕ, ∀ x a k i, F x a k i ≠ x i → i-a ∈ SpinWindow.square (d+1)
  reach : ∀ x a k (P : Site → Prop), P a →
    (∀ i j, P i → GridPotential.close i j → F x a k j ≠ x j → P j) →
    ∀ i, F x a k i ≠ x i → P i
  unique : ∀ x a b k l, F x a k = F x b l → a = b ∧ k = l

variable (s : Shape F)
def Shape.radius : ℕ := s.bounded.choose

include s

theorem covered (c : Choice h t) (q : Labels h t) (a : Site) (k : ι) :
    base (cells c) (lift c.d (F q.val a k)) q (pad (c.d+s.radius) a) := by
  intro i e
  funext j
  change F q.val a k (j.val+i) = q.val (j.val+i)
  apply not_ne_iff.mp
  intro v
  have z : j.val+i-a ∈ SpinWindow.square (s.radius+1) := s.bounded.choose_spec _ _ _ _ v
  rw [SpinWindow.inside] at z
  have l := SpinWindow.inside _ |>.mp j.2
  apply e
  simp only [ext_pad,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at z
  omega

theorem contained (g : Cargo (cells c) q D) (p : view g.x = F q.val a k) : a ∈ box g :=
  Classical.byContradiction fun t => s.anchor q.val a k ((congrFun p.symm a).trans (ground g a t))

theorem size_bound (g : Cargo (cells c) q D) (p : view g.x = F q.val a k) :
    g.S.card ≤ (SpinWindow.square (c.d+s.radius+1)).card := by
  have v : g.S ⊆ pad (c.d+s.radius) a := by
    intro i j
    by_contra b
    have t := covered s c q a k i b
    rw [← p,recover g.valid.1] at t
    exact (mark g i).mp ((GridParts.component.mp (shell g)).2.2.1 j) ⟨q,t⟩
  exact (card_le_card v).trans card_image_le

theorem realize (c : Choice h t) (q : Labels h t) (k : ι) (v : pad (c.d+s.radius) a ⊆ D) :
    ∃ g : Cargo (cells c) q D, view g.x = F q.val a k := by
  let x := F q.val a k
  have t := FullCells.all (BlockDefect.closed _ _) (legal_lift c.large x) (covered s c q a k)
  obtain ⟨L,e,f⟩ := TileMap.onto v (TileComparison.bigger t (Nat.succ_le_succ (card_le_card v)))
  have z (i : Site) (b : x i ≠ q.val i) : ∃ g ∈ L, i ∈ box g := by
    by_contra! h
    have j : TileMap.join L i = (cells c).pure q i := GridAssembly.empty h
    rw [f] at j
    exact b (by simpa only [SpinWindow.model,lift,zero_add] using congrFun j ⟨0,center _⟩)
  obtain ⟨g,r,y⟩ := z a (s.anchor q.val a k)
  have l : ∀ i, x i ≠ q.val i → i ∈ box g := by
    apply s.reach q.val a k (fun i => i ∈ box g) y
    intro i j b h u
    obtain ⟨v,m,p⟩ := z j u
    have d := GridAssembly.same e.2 r m b p h
    exact d.symm ▸ p
  refine ⟨g,funext fun i => ?_⟩
  by_cases u : i ∈ box g
  · have w : TileMap.join L i = g.x i := GridAssembly.agree e.2 r u
    rw [f] at w
    exact (congrArg atZero w.symm).trans (congrFun (read_lift c.d x) i)
  exact (ground g i u).trans (not_ne_iff.mp (mt (l i) u)).symm

end Dipolar.LocalFamily
