module

public import Dipolar.SingleColumn
public import Dipolar.OrdinarySelection

/-!
# The two possible anchors per stripe

Use the lowest changed site as the anchor. Its column is at a
wall precisely when it is a right edge or follows a right edge.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
open Dipolar.RunLength (first E lengths)
open Dipolar.FirstBand (s)
open Dipolar.RunSeparation (Safe)
open Dipolar.BlockCount (density places)
open Dipolar.StripeFrame (chart)
open Dipolar.SingleColumn (vertical)
namespace Dipolar.RunAnchors

def allowed (w : ℕ) (a : Site) := wall w a.1
def change (x : Config) (a : Site) (n : ℕ) : Config :=
  fun i => if i ∈ boxAt a 1 n then !x i else x i

variable {h w m n : ℕ} {a i b : Site} {x y : Config} {D : Finset Site}

theorem split (p : 2 ≤ w) (a : Site) : allowed w a ↔
    (WallIsolation.anchor w ∘ chart false (-1,0)) a ∨ WallIsolation.anchor w a := by
  have l : (0:ℤ) < w := by omega
  have t := Int.emod_nonneg a.1 l.ne'
  have u := Int.emod_lt_of_pos a.1 l
  change (a.1%(w:ℤ) = 0 ∨ a.1%(w:ℤ) = w-1) ↔
    (a.1+(-1))%(w:ℤ) = w-1 ∨ a.1%(w:ℤ) = w-1
  rw [← Int.emod_add_emod]
  by_cases b : a.1%(w:ℤ) = 0
  · rw [b,zero_add,Int.neg_emod_eq_sub_emod,
      Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ w-1) (by omega)]
    simp
  rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ a.1%(w:ℤ)+(-1)) (by omega)]
  omega

theorem frequency (p : 2 ≤ w) : density (allowed w) (2/w) := by
  have v := WallIsolation.frequency (by omega : 0 < w)
  obtain ⟨c,u⟩ := StripeFrame.frequency v false (-1,0)
  obtain ⟨d,t⟩ := v
  let P := WallIsolation.anchor w ∘ chart false (-1,0)
  let Q := WallIsolation.anchor w
  have f : ∀ i, P i → ¬ Q i := by
    intro i a b
    change (i.1+(-1))%(w:ℤ) = w-1 at a
    change i.1%(w:ℤ) = w-1 at b
    rw [← Int.emod_add_emod,b,Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ w-1+(-1)) (by omega)] at a
    omega
  refine ⟨c+d,fun D => ?_⟩
  have j : Disjoint (places P D) (places Q D) :=
    disjoint_left.mpr fun i l r => f i (mem_filter.mp l).2 (mem_filter.mp r).2
  have e : places (allowed w) D = places P D ∪ places Q D := by
    ext i
    simp only [places,mem_filter,mem_union,split p,P,Q,and_or_left]
  rw [e,card_union_of_disjoint j,Nat.cast_add,abs_le]
  have a : |((places P D).card:ℝ) - D.card*(1/w)| ≤ c * EdgeBoundary.perimeter D := u D
  have b : |((places Q D).card:ℝ) - D.card*(1/w)| ≤ d * EdgeBoundary.perimeter D := t D
  rw [show (2:ℝ)/w = 1/w+1/w by ring]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem anchor (p : 0 < n) (a : Site) : a ∈ boxAt a 1 n := by rw [RunEnergy.mem];omega

theorem different : change x a n i ≠ x i ↔ i ∈ boxAt a 1 n := by
  by_cases v : i ∈ boxAt a 1 n <;> simp [change,v]

theorem equal (r : reversal x y (boxAt a 1 n)) : y = change x a n := by
  funext i
  have e := r i
  cases u : x i <;> cases v : y i <;> simp [u,v] at e <;> simp [change,u,e]

theorem unique (p : 0 < n) (q : 0 < m) (e : change x a n = change x b m) :
    a = b ∧ n = m := by
  have h : boxAt a 1 n = boxAt b 1 m := by
    ext i
    rw [← different (x := x),e,different]
  have s := anchor p a
  have r := anchor q b
  rw [h,RunEnergy.mem] at s
  rw [← h,RunEnergy.mem] at r
  have v : a = b := Prod.ext s.1 (by omega)
  subst b
  have f := congrArg Finset.card h
  simp [boxAt,Int.card_Ico] at f
  exact ⟨rfl,by omega⟩

theorem same (a : Site) (n : ℕ) : vertical (boxAt a 1 n) := by
  intro i u j v
  exact (RunEnergy.mem.mp u).1.trans (RunEnergy.mem.mp v).1.symm

end Dipolar.RunAnchors
