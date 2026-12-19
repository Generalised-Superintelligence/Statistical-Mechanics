module

public import Dipolar.CrossingCoefficient

/-!
# Counting a two-by-two spin change once

At every cutoff large enough for the domain there is at most one
decorated hull for this change. Existence in the interior follows
from the exact cell decomposition. The four changed sites are pairwise
neighbors in the cell graph, so they must occupy a single hull.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow Dipolar.CellLabels
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open scoped Classical
namespace Dipolar.BlockDefect

variable {h : ℕ} {t : Bool} {c : Choice h t} {q : Labels h t}
  {D : Finset Site} {a b i : Site} {x : Config}

def patch (a : Site) := Icc a.1 (a.1+1) ×ˢ Icc a.2 (a.2+1)
def flip (x : Config) (a : Site) : Config := fun i => if i ∈ patch a then !(x i) else x i
def pad (n : ℕ) (a : Site) := (SpinWindow.square (n+1)).image (fun u => a+u)

theorem mem : i ∈ patch a ↔ (a.1 ≤ i.1 ∧ i.1 ≤ a.1+1) ∧ (a.2 ≤ i.2 ∧ i.2 ≤ a.2+1) := by
  simp [patch]

theorem anchor (a : Site) : a ∈ patch a := mem.mpr (by omega)

theorem close (r : i ∈ patch a) : GridPotential.close a i := by
  rw [mem] at r
  rw [GridPotential.coord]
  omega

theorem different : flip x a i ≠ x i ↔ i ∈ patch a := by
  by_cases v : i ∈ patch a <;> simp [flip,v]

theorem same (v : flip x a = flip x b) : a = b := by
  have j : a ∈ patch b := different.mp (v ▸ (different (x := x)).mpr (anchor a))
  have k : b ∈ patch a := different.mp (v.symm ▸ (different (x := x)).mpr (anchor b))
  rw [mem] at j k
  exact Prod.ext (by omega) (by omega)

theorem ext_pad {n : ℕ} :
    i ∈ pad n a ↔ i-a ∈ SpinWindow.square (n+1) := by
  simp only [pad,mem_image]
  exact ⟨fun ⟨j,w,r⟩ => by rw [← r,add_sub_cancel_left]; exact w,
    fun v => ⟨_,v,add_sub_cancel ..⟩⟩

theorem closed (n : ℕ) (a : Site) : FullCells.closed (pad n a) := by
  intro i e
  obtain ⟨l,r⟩ := mem_product.mp e
  obtain ⟨j,m,p⟩ := mem_image.mp l
  obtain ⟨k,u,v⟩ := mem_image.mp r
  simp only [ext_pad,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub] at m u ⊢
  omega

theorem covered (c : Choice h t) (q : Labels h t) (a : Site) :
    base (cells c) (lift c.d (flip q.val a)) q (pad c.d a) := by
  intro i e
  funext j
  change flip q.val a (j.val+i) = q.val (j.val+i)
  apply not_ne_iff.mp
  intro v
  have s := mem.mp (different.mp v)
  have l := SpinWindow.inside _ |>.mp j.2
  apply e
  simp only [ext_pad,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
  simp only [Prod.fst_add,Prod.snd_add] at s
  omega

theorem ground (g : Cargo (cells c) q D) : Agrees (box g) q.val (view g.x) := by
  apply SpinTable.exterior (r := c.large)
  rw [recover g.valid.1]
  exact g.valid.2.1

theorem nonempty (g : Cargo (cells c) q D) : view g.x ≠ q.val := by
  intro k
  have v := recover g.valid.1
  rw [k] at v
  obtain ⟨i,s⟩ := live g
  have b := (GridParts.component.mp (shell g)).2.2.1 s
  exact (mark g i).mp b ⟨q,congrFun v.symm i⟩

theorem injective (g j : Cargo (cells c) q D) (p : view g.x = view j.x) : g = j := by
  apply OuterTile.identify
  exact (recover g.valid.1).symm.trans ((congrArg (lift c.d) p).trans (recover j.valid.1))

theorem contained (g : Cargo (cells c) q D) (p : view g.x = flip q.val a) :
    patch a ⊆ box g := by
  intro i h
  exact Classical.byContradiction fun t => (different (x := q.val)).mpr h
    ((congrFun p.symm i).trans (ground g i t))

theorem size_bound (g : Cargo (cells c) q D) (p : view g.x = flip q.val a) :
    g.S.card ≤ (SpinWindow.square (c.d+1)).card := by
  have v : g.S ⊆ pad c.d a := by
    intro i j
    by_contra b
    have t := covered c q a i b
    rw [← p,recover g.valid.1] at t
    exact (mark g i).mp ((GridParts.component.mp (shell g)).2.2.1 j) ⟨q,t⟩
  exact (card_le_card v).trans card_image_le

theorem realize (c : Choice h t) (q : Labels h t) (v : pad c.d a ⊆ D) :
    ∃ g : Cargo (cells c) q D, view g.x = flip q.val a := by
  let x := flip q.val a
  have t := FullCells.all (closed _ _) (legal_lift c.large x) (covered c q a)
  obtain ⟨L,e,f⟩ := TileMap.onto v (TileComparison.bigger t (Nat.succ_le_succ (card_le_card v)))
  have z (i : Site) (b : i ∈ patch a) : ∃ g ∈ L, i ∈ box g := by
    by_contra! h
    have j : TileMap.join L i = (cells c).pure q i := GridAssembly.empty h
    rw [f] at j
    exact (different (x := q.val)).mpr b (by
      simpa only [SpinWindow.model,lift,x,cells,zero_add] using congrFun j ⟨0,center _⟩)
  obtain ⟨g,r,y⟩ := z a (anchor a)
  have l : patch a ⊆ box g := by
    intro i b
    obtain ⟨u,k,p⟩ := z i b
    have d := GridAssembly.same e.2 r k y p (close b)
    exact d.symm ▸ p
  refine ⟨g,funext fun i => ?_⟩
  by_cases u : i ∈ box g
  · have w : TileMap.join L i = g.x i := GridAssembly.agree e.2 r u
    rw [f] at w
    exact (congrArg atZero w.symm).trans (congrFun (read_lift c.d x) i)
  exact (ground g i u).trans (not_ne_iff.mp (mt different.mp (mt (@l i) u))).symm

theorem shrink {D F : Finset Site} {x y : Config} (j : ℝ)
    (i : F ⊆ D) (v : Agrees F x y) :
    difference j D x y = difference j F x y := by
  unfold difference
  congr 1
  apply tsum_congr
  intro a
  refine congrArg (fun t => OpenHamiltonian.coupling j a*t) (sum_subset i ?_).symm
  intro k _ b
  rw [term,agrees v _ b,sub_self,zero_mul]

def toll (j : ℝ) (x : Config) (a : Site) := difference j (patch a) x (flip x a)

theorem spent (g : Cargo (cells c) q D) (p : view g.x = flip q.val a) :
    energy c g = toll (exchange t h) q.val a := by
  rw [energy,p,toll]
  exact shrink _ (contained g p) (fun i h => by simp [flip,h])

end Dipolar.BlockDefect
