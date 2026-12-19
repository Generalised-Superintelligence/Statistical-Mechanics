module

public import Dipolar.TileComparison

/-!
# The energy identity on each fiber of erasure

After the hole has been emptied, the remaining tile supplies the
same source for every preimage. The score difference is exactly
the score of the removed configuration in that source.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridOutside Dipolar.GridHoles
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.Enclosed Dipolar.OuterTile
open Dipolar.CellScore Dipolar.CellGas Dipolar.CellTable
open Dipolar.ShapeRecord Dipolar.HoleCut Dipolar.PeelRecord Dipolar.ErasureCost
open Thermal Thermal.Cavity Thermal.ShapeSum
open scoped Classical
namespace Dipolar.CellPeel

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable {q r : Λ} {Q H : Finset Site} {n : ℕ} {f : CellScore.Field W}
variable {P : Weights M W} {m : W → ℝ} {v w : Site → ℝ}
variable {g k y : Tile M q Q (n+1)}
variable (d : Code M Ω) (u : CellChannels.Bounds P m v w)

theorem fits (p : Piece g H r) : room g.S H ⊆ box g :=
  fun _ a => (inner p.member (mem_sdiff.mp a).1).1

theorem after (p : Piece g H r) (e : record y = record g) (t : PeelRecord.remove H r y = k) :
    k.x = clear M y.x r (room g.S H) := by
  rw [← t,fiber p e]
  change clear M y.x r (room y.S H) = _
  rw [ShapeRecord.same e]

variable [Fintype A]
include u

theorem price (p : Piece g H r) (a : StaticField.allowed m v w (box g) f) :
    PeelRecord.price (HoleSwap.choices (family d P n) m v w)
      (EraseContour.energy (model P q Q (n+1)) (CellGas.mark P) f)
      d.read g H r := by
  intro k e
  let E := room g.S H
  let b := f + CellScore.row P k.x (box g \ E)
  have admissible : StaticField.allowed m v w E b := CellChannels.exterior u a (fits p) _
  refine ⟨family d P n r E b,⟨b,admissible,rfl⟩,fun y h t => ?_⟩
  have m := earlier (transfer p h.symm) (le_refl _)
  have s : y.S = g.S := ShapeRecord.same h
  change allowed M r (room y.S H) n (fillIn H r y) at m
  rw [s] at m
  refine ⟨(entry d P _ _).mpr ⟨_,m,rfl⟩,le_of_eq ?_⟩
  change _ = _ + score P r (d.write (d.read (fillIn H r y))) E b
  rw [d.recover _ m.1,EraseContour.energy,EraseContour.energy,CellGas.shell,CellGas.shell]
  have z := CellScore.remove P q r y.x f (fits p) (fun _ i => (a _ (fits p i)).1)
  have t' : box k = box g := congrArg GridOutside.fill (ShapeRecord.same e)
  have a' : box y = box g := congrArg GridOutside.fill s
  unfold b fillIn
  rw [a',t',s,after p h t]
  exact z

def charge (P : Weights M W) (m : W → ℝ) (v w : Site → ℝ) (q : Λ)
    (a : Λ → ℝ) (B : ℝ) (Q : Finset Site) (n : ℕ) :=
  ∀ g : Tile M q Q (n+1), BareShape.bare g → ∀ l, (∀ H ∈ holes g.S, Piece g H (l H)) →
    ∀ f, StaticField.allowed m v w (box g) f →
      score P q g.x (box g) f ≤ -B*g.S.card + ((holesAt g l).map (offset a q)).sum

theorem surgery {a : Λ → ℝ} {B C b : ℝ} (s : 0 ≤ b) (e : b*((n+1:ℕ):ℝ) ≤ C)
    (h : charge P m v w q a B Q n) :
    EraseContour.Surgery (model P q Q (n+1)) (CellGas.mark P) m v w
      record (fun i => fill i.1) index (family d P n) q a B 40 b C := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · rintro i ⟨g,t⟩
    have k : record g = i := (mem_filter.mp t).2
    subst i
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g.area) s).trans e
  · rintro i ⟨g,t⟩ f x
    have k : record g = i := (mem_filter.mp t).2
    subst i
    exact TileComparison.previous P d (Nat.le_succ n) g.domain (fun _ p => (x _ p).1)
  · rintro i ⟨g,t⟩ f x
    have j : record g = i := (mem_filter.mp t).2
    obtain ⟨k,c,y⟩ := BareShape.exists_tile g
    obtain ⟨l,r⟩ := labels k
    subst i
    rw [← c] at x ⊢
    rw [ShapeRecord.length]
    refine ⟨k,holesAt k l,plan k l,?_,projection (CellTable.inject d) y r
      (fun _ a => price d u (r _ a) x)⟩
    rw [EraseContour.energy,CellGas.shell]
    exact h k y l r f x

end Dipolar.CellPeel
