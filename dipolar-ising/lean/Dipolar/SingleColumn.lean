module

public import Dipolar.RunSeparation

/-!
# All finite changes in one column

A missing site between the lowest and highest reversed spins
separates two nonempty changes. Every pair across the gap has
positive coupling, even at an arbitrarily large exchange.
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
namespace Dipolar.SingleColumn

def vertical (A : Finset Site) := ∀ i ∈ A, ∀ j ∈ A, i.1 = j.1
def interval (A : Finset Site) := ∃ p n, 0 < n ∧ A = boxAt p 1 n

variable {w n : ℕ} {p i j : Site} {A B : Finset Site} {J C : ℝ}

theorem mono (t : vertical A) (b : B ⊆ A) : vertical B :=
  fun i r j s => t i (b r) j (b s)

theorem split (t : vertical A) (a : A.Nonempty) (g : ¬ interval A) :
    ∃ B D : Finset Site, B ⊂ A ∧ D ⊂ A ∧ B.Nonempty ∧ D.Nonempty ∧
      A = B ∪ D ∧ Disjoint B D ∧ ∀ i ∈ B, ∀ j ∈ D, i.2+2 ≤ j.2 := by
  obtain ⟨p,u,l⟩ := exists_min_image A Prod.snd a
  obtain ⟨q,v,r⟩ := exists_max_image A Prod.snd a
  have k := r p u
  have z : ∃ m : ℤ, p.2 < m ∧ m < q.2 ∧ (p.1,m) ∉ A := by
    by_contra! h
    apply g
    refine ⟨p,(q.2-p.2+1).toNat,by omega,?_⟩
    ext i
    rw [RunEnergy.mem]
    refine ⟨fun b => ⟨t i b p u,l i b,by have := r i b; omega⟩,?_⟩
    rintro ⟨d,e,f⟩
    rcases (show i.2 = p.2 ∨ i.2 = q.2 ∨ (p.2 < i.2 ∧ i.2 < q.2) by omega) with s|s|s
    · exact (Prod.ext d s).symm ▸ u
    · have m : i = q := Prod.ext (d.trans (t p u q v)) s
      exact m.symm ▸ v
    · simpa [← d] using h i.2 s.1 s.2
  obtain ⟨m,c,d,e⟩ := z
  let P := fun i : Site => i.2 < m
  refine ⟨A.filter P,A.filter (fun i => ¬ P i),filter_ssubset.mpr ⟨q,v,not_lt.mpr d.le⟩,
    filter_ssubset.mpr ⟨p,u,not_not.mpr c⟩,⟨p,mem_filter.mpr ⟨u,c⟩⟩,
    ⟨q,mem_filter.mpr ⟨v,not_lt.mpr d.le⟩⟩,(filter_union_filter_not_eq P A).symm,?_,?_⟩
  · exact disjoint_left.mpr fun _ b f => (mem_filter.mp f).2 (mem_filter.mp b).2
  · intro i b j f
    obtain ⟨x,y⟩ := mem_filter.mp f
    have h : i.2 < m := (mem_filter.mp b).2
    have o : j.2 ≠ m := fun s => e ((show j = (p.1,m) from Prod.ext (t j x p u) s) ▸ x)
    unfold P at y
    omega

theorem separated (a : 0 < w) (h : i.1 = j.1) (e : i.2+2 ≤ j.2) (J : ℝ) :
    0 < link (phase w) J i j := by
  have q : (j.2-i.2).toNat ≠ 1 := by omega
  have b : 0 < ((j.2-i.2).toNat:ℝ) := by exact_mod_cast (show 0 < (j.2-i.2).toNat by omega)
  rw [RunEnergy.axis a i j h,show j.2-i.2 = ↑(j.2-i.2).toNat by omega,
    RunSite.natural,ite_eq_right q,sub_zero]
  positivity

theorem run (h : Safe w J C) (p : Site) (b : 0 < n) :
    E w J ≤ expense w J (boxAt p 1 n) ∧
      (expense w J (boxAt p 1 n) ≤ C ↔ wall w p.1 ∧ U w J n ≤ C) := by
  have a : 0 < w := lt_of_lt_of_le (by decide : 0 < 2) h.width
  have d := (RunLength.minimum a b J).1
  by_cases t : wall w p.1
  · rw [RunEnergy.edge h.width t b]
    exact ⟨d,iff_and_self.mpr (fun _ => t)⟩
  obtain ⟨l,r⟩ := h.interior p.1 t
  have m := le_mul_of_one_le_left l.le (show (1:ℝ) ≤ n by exact_mod_cast b)
  rw [RunEnergy.interval a p b]
  exact ⟨by linarith only [d,l,m],iff_of_false (by linarith only [d,m,r]) (fun k => t k.1)⟩

theorem lower (h : Safe w J C) (t : vertical A) (a : A.Nonempty) :
    E w J ≤ expense w J A ∧ (¬ interval A → 2*E w J < expense w J A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases k : interval A
    · obtain ⟨p,n,b,e⟩ := k
      rw [e]
      exact ⟨(run h p b).1,fun d => False.elim (d ⟨p,n,b,rfl⟩)⟩
    obtain ⟨B,D,l,r,u,v,e,d,g⟩ := split t a k
    have x := (ih B l (mono t l.1) u).1
    have y := (ih D r (mono t r.1) v).1
    have q : 0 < ∑ i ∈ B, ∑ j ∈ D, link (phase w) J i j := by
      have z : 0 < w := lt_of_lt_of_le (by decide : 0 < 2) h.width
      exact sum_pos (fun i b => sum_pos (fun j c =>
        separated z (t i (l.1 b) j (r.1 c)) (g i b j c) _) v) u
    rw [e,RunEnergy.union d]
    exact ⟨by linarith only [x,y,q,h.positive],fun _ => by linarith only [x,y,q]⟩

theorem through (h : Safe w J C) (t : vertical A) (a : A.Nonempty) :
    expense w J A ≤ C ↔ ∃ p n, 0 < n ∧ wall w p.1 ∧ A = boxAt p 1 n ∧ U w J n ≤ C := by
  constructor
  · intro b
    have k : interval A := by_contra fun e =>
      ((lower h t a).2 e).not_ge (b.trans h.two.le)
    obtain ⟨p,n,v,rfl⟩ := k
    obtain ⟨l,r⟩ := (run h p v).2.mp b
    exact ⟨p,n,v,l,rfl,r⟩
  · rintro ⟨p,n,v,l,rfl,r⟩
    exact (run h p v).2.mpr ⟨l,r⟩

end Dipolar.SingleColumn
