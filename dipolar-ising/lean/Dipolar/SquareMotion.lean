module

public import Dipolar.GridMotion
public import Dipolar.SpinWindow

/-!
# Isometries used for zero-source comparisons

The eight signed permutations of the axes, translations and global
spin reversal act on the entire spin configuration, including its exterior.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.GridMotion Dipolar.SpinWindow Dipolar.EdgeBoundary
open Dipolar.PeriodPath (east north)
open scoped Classical

namespace Dipolar.SquareMotion

structure Motion where
  turn : Bool
  a : Site
  flip : Bool
  mask : Bool × Bool

def axes (v : Bool) : Site ≃+ Site where
  toFun b := if v then b.swap else b
  invFun b := if v then b.swap else b
  left_inv _ := by cases v <;> rfl
  right_inv _ := by cases v <;> rfl
  map_add' _ _ := by cases v <;> rfl

def reflect (b : Bool × Bool) : Site ≃+ Site where
  toFun i := (if b.1 then -i.1 else i.1,if b.2 then -i.2 else i.2)
  invFun i := (if b.1 then -i.1 else i.1,if b.2 then -i.2 else i.2)
  left_inv _ := by rcases b with ⟨a,b⟩; cases a <;> cases b <;> simp
  right_inv _ := by rcases b with ⟨a,b⟩; cases a <;> cases b <;> simp
  map_add' _ _ := by rcases b with ⟨a,b⟩; cases a <;> cases b <;> ext <;> simp [add_comm]

def toggle (b x : Bool) := if b then !x else x

variable (g : Motion)

def linear := (axes g.turn).trans (reflect g.mask)
def mapSite := (linear g).toEquiv.trans (Equiv.addRight g.a)
def reverse : Motion :=
  ⟨g.turn,-(linear g).symm g.a,g.flip,if g.turn then g.mask.swap else g.mask⟩

theorem back : linear (reverse g) = (linear g).symm := by
  rcases g with ⟨t,a,b,u,v⟩
  cases t <;> rfl
def act (x : Config) : Config := fun i => toggle g.flip (x ((mapSite g).symm i))

theorem apply (i : Site) : mapSite g i = linear g i + g.a := rfl

theorem plus (a i : Site) : mapSite g (a+i) = linear g a + mapSite g i := by
  rw [apply,map_add,add_assoc,apply]

theorem twice (v : Bool) (i : Site) : axes v (axes v i) = i := by cases v <;> rfl

theorem inv : mapSite (reverse g) = (mapSite g).symm := by
  ext i : 1
  apply (mapSite g).injective
  rw [Equiv.apply_symm_apply,apply,apply]
  rw [back,show (reverse g).a = -(linear g).symm g.a from rfl]
  simp only [map_add,map_neg,AddEquiv.apply_symm_apply,neg_add_cancel_right]

theorem undo (x : Config) (i : Site) : act g x (mapSite g i) = toggle g.flip (x i) := by
  simp only [act,Equiv.symm_apply_apply]

theorem recover (x : Config) : act (reverse g) (act g x) = x := by
  funext i
  rw [act,inv,Equiv.symm_symm,undo]
  change toggle g.flip (toggle g.flip _) = _
  cases g.flip <;> simp [toggle]

theorem restore (x : Config) : act g (act (reverse g) x) = x := by
  funext i
  obtain ⟨a,rfl⟩ := (mapSite g).surjective i
  rw [undo,act,inv,Equiv.symm_symm]
  change toggle g.flip (toggle g.flip _) = _
  cases g.flip <;> simp [toggle]

theorem graph : maps (mapSite g) := by
  intro i j
  rw [GridPotential.close,GridPotential.close,apply,apply,add_sub_add_right_eq_sub,← map_sub]
  rcases g with ⟨t,a,b,u,v⟩
  cases t <;> cases u <;> cases v <;> simp [linear,axes,reflect,CutSites.moves] <;> omega

theorem cell (n : ℕ) (i : Site) : linear g i ∈ square n ↔ i ∈ square n := by
  rw [inside,inside]
  rcases g with ⟨t,a,b,u,v⟩
  cases t <;> cases u <;> cases v <;> simp [linear,axes,reflect] <;> omega

theorem exits_eq (D : Finset Site) (a : Site) :
    (exits (carry (mapSite g) D) (linear g a)).card = (exits D a).card := by
  have h : exits (carry (mapSite g) D) (linear g a) = carry (mapSite g) (exits D a) := by
    ext i
    obtain ⟨x,rfl⟩ := (mapSite g).surjective i
    rw [GridMotion.mem,exits,exits,mem_filter,mem_filter,GridMotion.mem,
      add_comm _ (linear g a),← plus,GridMotion.mem,add_comm a]
  rw [h,GridMotion.count]

theorem boundary (D : Finset Site) : perimeter (carry (mapSite g) D) = perimeter D := by
  have a := exits_eq g D (east 1)
  have b := exits_eq g D (-east 1)
  have c := exits_eq g D (north 1)
  have d := exits_eq g D (-north 1)
  rw [map_neg] at b d
  unfold perimeter
  rcases g with ⟨t,x,y,u,v⟩
  cases t <;> cases u <;> cases v <;>
    norm_num [linear,axes,reflect,east,north] at a b c d ⊢ <;> omega

theorem sign (x : Config) (i : Site) :
    spin (mapSite g i) (act g x) = if g.flip then -spin i x else spin i x := by
  rw [spin,undo]
  cases g.flip <;> cases h : x i <;> simp [toggle,spin,h]

theorem cost (R : Exponent) (J : ℝ) (a : Site) :
    R.coupling J (linear g a) = R.coupling J a := by
  have e : radiusSq (linear g a) = radiusSq a := by
    rcases g with ⟨t,x,y,u,v⟩
    cases t <;> cases u <;> cases v <;> simp [linear,axes,reflect,radiusSq,add_comm]
  simp only [Exponent.coupling,Exponent.interaction,OpenHamiltonian.exchange,
    OpenHamiltonian.nearest,e]

theorem edit (D : Finset Site) (x y : Config) (a : Site) :
    loss (carry (mapSite g) D) (act g x) (act g y) (linear g a) = loss D x y a := by
  rw [loss,loss,carry,sum_map]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Equiv.toEmbedding_apply,term,sign,← map_neg,← plus]
  split <;> ring

theorem energy (R : Exponent) (J : ℝ) (D : Finset Site) (x y : Config) :
    R.difference J (carry (mapSite g) D) (act g x) (act g y) = R.difference J D x y := by
  unfold Exponent.difference
  rw [← (linear g).toEquiv.tsum_eq]
  simp only [AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv,cost,edit]

end Dipolar.SquareMotion
