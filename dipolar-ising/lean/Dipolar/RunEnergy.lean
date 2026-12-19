module

public import Dipolar.RunSite

/-!
# The cost of lengthening a vertical run

The added spin meets precisely one earlier spin at each distance
through the current length. Its nearest-neighbour exchange term
cancels the vertical part of the field once the run is nonempty.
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
namespace Dipolar.RunEnergy

def expense (w : ℕ) (J : ℝ) (A : Finset Site) :=
  ∑ i ∈ A, (price w i.1 J + 2 * ∑ j ∈ A, link (phase w) J i j)

def tail (n : ℕ) := zetaThree - ∑ k ∈ range n, cube (k+1)
def U (w : ℕ) (J : ℝ) (n : ℕ) :=
  4*J + ∑ k ∈ range n, (line w - 4*tail k)

variable {w n : ℕ} {J : ℝ} {p : Site} {y : Config} {D A B : Finset Site}

theorem energy (a : 0 < w) (g : Agrees D (phase w) y) (b : reversal (phase w) y A) (J : ℝ) :
    difference J D (phase w) y = expense w J A :=
  FlipEnergy.energy (H := fun i => price w i.1 J) (fun i => RunSite.identity a i _) g b

theorem symm (J : ℝ) (x : Config) (p q : Site) : link x J p q = link x J q p := by
  rw [link,link,← GibbsEnergy.reflection J (q-p),neg_sub,mul_comm (spin p x)]

theorem point (w : ℕ) (p : Site) (J : ℝ) : expense w J {p} = price w p.1 J := by
  simp [expense,link,OpenHamiltonian.origin]

theorem union (d : Disjoint A B) (w : ℕ) (J : ℝ) :
    expense w J (A ∪ B) = expense w J A + expense w J B +
      4 * ∑ i ∈ A, ∑ j ∈ B, link (phase w) J i j := by
  have e : ∑ i ∈ B, ∑ j ∈ A, link (phase w) J i j =
      ∑ i ∈ A, ∑ j ∈ B, link (phase w) J i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symm J _ j i
  simp only [expense,sum_union d,mul_add,sum_add_distrib,← mul_sum,e]
  ring

theorem mem {i : Site} : i ∈ boxAt p 1 n ↔ i.1 = p.1 ∧ p.2 ≤ i.2 ∧ i.2 < p.2+n := by
  simp only [boxAt,mem_product,mem_Ico,Nat.cast_one]; omega

theorem axis (a : 0 < w) (i j : Site) (h : i.1 = j.1) :
    link (phase w) J i j = coupling J (0,j.2-i.2) := by
  rw [link,show j-i = (0,j.2-i.2) by ext <;> simp [h]]
  simp only [show spin i (phase w) = _ from read a i.1 i.2,
    show spin j (phase w) = _ from read a j.1 j.2,h,WallProfile.square,mul_one]

theorem interaction_sum (a : 0 < w) (p : Site) (v : 0 < n) (J : ℝ) :
    (∑ i ∈ boxAt p 1 n, link (phase w) J i (p.1,p.2+n)) =
      zetaThree - tail n - J := by
  have g : (∑ k ∈ range n, (cube (k+1) - if k = 0 then J else 0)) =
      zetaThree - tail n - J := by
    rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr v),tail]
    ring
  rw [← g]
  symm
  refine sum_bij (fun k _ => (p.1,p.2+n-(k+1))) ?_ ?_ ?_ ?_
  · intro k l
    simp only [mem_range] at l
    rw [mem]; dsimp; omega
  · intro k _ l _ e
    simp only [Prod.mk.injEq] at e
    omega
  · intro i s
    rw [mem] at s
    refine ⟨(p.2+n-i.2-1).toNat,mem_range.mpr (by omega),?_⟩
    ext <;> dsimp <;> omega
  · intro k _
    rw [axis a (p.1,p.2+n-(k+1)) (p.1,p.2+n) rfl]
    dsimp only
    rw [show p.2+n-(p.2+n-(k+1)) = ↑(k+1:ℕ) by omega,RunSite.natural,cube]
    simp

theorem extend (a : 0 < w) (p : Site) (v : 0 < n) (J : ℝ) :
    expense w J (boxAt p 1 (n+1)) =
      expense w J (boxAt p 1 n) + (RunSeries.field w p.1 J - 4*tail n) := by
  have b : boxAt p 1 (n+1) = boxAt p 1 n ∪ {(p.1,p.2+n)} := by
    ext i
    simp only [mem,mem_union,mem_singleton,Prod.ext_iff]; omega
  have d : Disjoint (boxAt p 1 n) {(p.1,p.2+n)} := by
    simp [disjoint_singleton_right,mem]
  rw [b,union d,point]
  simp only [sum_singleton,interaction_sum a p v,price]
  ring

theorem succ (w : ℕ) (J : ℝ) (n : ℕ) :
    U w J (n+1) = U w J n + (line w - 4*tail n) := by
  rw [U,U,sum_range_succ,add_assoc]

theorem one (w : ℕ) (J : ℝ) : U w J 1 = 4*J - 4*zetaThree + line w := by
  simp [U,tail]; ring

theorem interval (a : 0 < w) (p : Site) (v : 0 < n) (J : ℝ) :
    expense w J (boxAt p 1 n) =
      U w J n + n * (RunSeries.field w p.1 J - line w) := by
  induction n,v using Nat.le_induction with
  | base =>
    rw [ExitCount.singleton,point,price,one]
    push_cast
    ring
  | succ n k ih =>
    rw [extend a p k,ih,succ]
    push_cast
    ring

theorem edge (a : 2 ≤ w) (h : wall w p.1) (v : 0 < n) (J : ℝ) :
    expense w J (boxAt p 1 n) = U w J n := by
  rw [interval (by omega : 0 < w) p v,RunSeries.endpoint a h,sub_self,mul_zero,add_zero]

end Dipolar.RunEnergy
