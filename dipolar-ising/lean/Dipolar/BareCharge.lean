module

public import Dipolar.CellShift

/-!
# The support charge in a perturbed exchange

A bare shape carries the reference pattern throughout each hole.
Its exchange displacement on the reduced domains therefore equals
the volume offsets at the old crossing. At most nine cells per
support cell are left over. The displacement within the strip costs
at most one additional unit of the slope bound.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPath Dipolar.GridOutside Dipolar.GridHoles
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed Dipolar.OuterTile
open Dipolar.CellScore Dipolar.CellShift Dipolar.HoleCut Dipolar.BareShape
open Dipolar.PeelRecord Dipolar.ErasureCost
open Thermal Thermal.SecantRoot
open scoped Classical

namespace Dipolar.BareCharge

variable {A Λ W : Type} [Zero W] {M : CellLabels.System A Λ}
variable {q r : Λ} {Q H : Finset Site} {n : ℕ} {g : Tile M q Q n}
variable {P : ℝ → Weights M W} {type : Λ → Bool} {G z t B : ℝ} {a : Bool → ℝ}
variable {l : Finset Site → Λ}

def inner (S : Finset Site) := (holes S).biUnion (room S)

theorem covers (S : Finset Site) : inner S ⊆ fill S := by
  intro i x
  obtain ⟨H,t,k⟩ := mem_biUnion.mp x
  exact (GridHoles.inner t (mem_sdiff.mp k).1).1

theorem boundary (S : Finset Site) : (fill S \ inner S).card ≤ 9*S.card := by
  refine le_trans (card_le_card (t := fence S) ?_) (GridHoles.size _)
  intro i p
  obtain ⟨x,y⟩ := mem_sdiff.mp p
  by_contra h
  have u : i ∉ S := fun t => h (GridHoles.covered _ t)
  obtain ⟨H,t,b⟩ := GridParts.covered (mem_sdiff.mpr ⟨x,u⟩)
  exact y (mem_biUnion.mpr ⟨H,t,mem_sdiff.mpr ⟨b,h⟩⟩)

theorem all_regular (b : bare g) (p : Piece g H r) (i : Site) (e : i ∈ H) :
    g.x i = M.pure r i := by
  obtain ⟨j,u,k⟩ := touches (live g) p.member
  have w := mark g
  rw [show bad g = g.S from b] at w
  have h := p.label j u (near.mpr k.2)
  have z := Link.const (across p.member e u) (f := label M g.x q)
    (fun _ _ => align g.valid.1 w q)
  exact (realize (q := q) w (GridHoles.inner p.member e).2).trans
    (by rw [z,identify q h])

theorem offset_eq (e : a false - a true = t) (x y : Bool) :
    a x - a y = t * (flag y - flag x) := by
  cases x <;> cases y <;> norm_num [flag] <;> linarith only [e]

variable (u : Shift P type G)
include u

theorem volume (b : bare g) (s : ∀ H ∈ holes g.S, Piece g H (l H))
    (e : a false - a true = t) :
    t * slope u q g.x (inner g.S) =
      ((holesAt g l).map (offset (a ∘ type) q)).sum := by
  have d : Set.PairwiseDisjoint ↑(holes g.S) (room g.S) :=
    fun _ j _ k h => (GridParts.separated j k h).disjoint.mono sdiff_subset sdiff_subset
  rw [CellShift.slope,inner,sum_biUnion d,mul_sum,holesAt,List.map_map,sum_map_toList]
  refine sum_congr rfl (fun H h => ?_)
  have y (i) (v : i ∈ room g.S H) :
      u.reading i (g.x i) - flag (type q) = flag (type (l H)) - flag (type q) := by
    rw [all_regular b (s H h) i (mem_sdiff.mp v).1,u.base]
  rw [sum_congr rfl y,sum_const,nsmul_eq_mul]
  simp only [Function.comp_apply,slot,offset,ErasureCost.area,offset_eq e]
  ring

theorem collar (h : |t| ≤ 1) (g : Tile M q Q n) :
    t * slope u q g.x (box g \ inner g.S) ≤ 9*G*g.S.card := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have y : 0 ≤ G := zero_le_one.trans u.nn
  have c : ((box g \ inner g.S).card:ℝ) ≤ 9*g.S.card := by exact_mod_cast boundary g.S
  refine (mul_le_of_le_one_left (abs_nonneg _) h).trans
    ((bounded u ..).trans ((mul_le_mul_of_nonneg_right c y).trans ?_))
  exact le_of_eq (by ring)

theorem shift (b : bare g) (s : ∀ H ∈ holes g.S, Piece g H (l H))
    (e : a false - a true = t) (h : |t| ≤ 1) :
    t * slope u q g.x (box g) ≤
      9*G*g.S.card + ((holesAt g l).map (offset (a ∘ type) q)).sum := by
  rw [← volume u b s e]
  have c := collar u h g
  unfold CellShift.slope at c ⊢
  rw [← sum_sdiff (show inner g.S ⊆ box g from covers _),mul_add]
  exact add_le_add_left c _

theorem charge {m : W → ℝ} {v r : Site → ℝ}
    (old : a false - a true = t) (h : |t| ≤ 1) (p : z ∈ strip t (radius n))
    (energy : ∀ g : Tile M q Q (n+1), bare g → ∀ f, StaticField.allowed m v r (box g) f →
      score (P 0) q g.x (box g) f ≤ -(B+10*G)*g.S.card) :
    CellPeel.charge (P z) m v r q (a ∘ type) B Q n := by
  intro g b l k f w
  have c : 0 ≤ G := zero_le_one.trans u.nn
  have y : |z-t| * (box g).card ≤ 1 := by
    refine (mul_le_mul (SecantRoot.mem.mp p) (Nat.cast_le.mpr g.area)
      (Nat.cast_nonneg _) (positive n).le).trans ?_
    rw [radius,div_mul_cancel₀ _ (by positivity)]
  have x := mul_le_mul_of_nonneg_left y c
  have j := (abs_le.mp (difference u q g.x (box g) f z t)).2
  rw [affine u q g.x _ f t] at j
  have y' : (1:ℝ) ≤ g.S.card := by exact_mod_cast card_pos.mpr (live g)
  linarith only [j,shift u b k old h,energy g b f w,x,mul_le_mul_of_nonneg_left y' c]

end Dipolar.BareCharge
