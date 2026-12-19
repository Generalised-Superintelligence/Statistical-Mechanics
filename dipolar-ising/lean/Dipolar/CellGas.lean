module

public import Dipolar.CellChannels

/-!
# The gas built from the cell weights
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GridPath Dipolar.GridOutside
open Dipolar.CellLabels Dipolar.SingleBody Dipolar.OuterTile Dipolar.CellScore
open Thermal
open scoped Classical
namespace Dipolar.CellGas

variable {A Λ W : Type} [Zero W] {M : CellLabels.System A Λ} {q : Λ}
variable {Q U : Finset Site} {n : ℕ} {m : W → ℝ} {v r : Site → ℝ}

variable (P : Weights M W)

def cost (g : Tile M q Q n) := score P q g.x (box g) 0
def mark (g : Tile M q Q n) (i : Site) := P.mark i (g.x i)
def link (g k : Tile M q Q n) :=
  if g = k then 0 else between P g.x (box g) k.x (box k)

theorem symmetric (g k : Tile M q Q n) : link P g k = link P k g := by
  by_cases e : g = k
  · rw [e]
  simp only [link,e,Ne.symm e,↓reduceIte]
  exact CellScore.sym ..

theorem diagonal (g : Tile M q Q n) : link P g g = 0 := by simp [link]

def model (q : Λ) (Q : Finset Site) (n : ℕ) :=
  gas M q Q n (cost P) (link P) (symmetric P) (diagonal P)

theorem nearby (q : Λ) (Q : Finset Site) (n : ℕ) : CutSites.Local (model P q Q n) :=
  local_gas ..

theorem legal (L : Finset (Tile M q Q n)) :
    (model P q Q n).legal U L ↔ TileMap.fits L U :=
  TileMap.model _ _ _ _

theorem pair {g k : Tile M q Q n} (h : Disjoint (box g) (box k)) :
    link P g k = between P g.x (box g) k.x (box k) := by
  have e : g ≠ k := by
    rintro rfl
    obtain ⟨x,d⟩ := active g
    exact disjoint_left.mp h d d
  simp [link,e]

theorem shell (g : Tile M q Q n) (f : CellScore.Field W) :
    (model P q Q n).cost g + StaticField.score (model P q Q n) (mark P) f g =
      score P q g.x (box g) f := (field_eq ..).symm

theorem fades (g : Tile M q Q n) {i : Site} (h : i ∉ box g) : mark P g i = 0 := by
  rw [mark,g.valid.2.1 _ h,P.clean]

variable {P} (u : CellChannels.Bounds P m v r)

def system (q : Λ) (Q : Finset Site) (n : ℕ) (u : CellChannels.Bounds P m v r) :
    MarkInteraction.System (model P q Q n) (mark P) m v r where
  main := u.main
  nn := u.nn
  short := u.short
  unit i g := by
    change |m (mark P g i)| ≤ if i ∈ box g then 1 else 0
    by_cases h : i ∈ box g
    · simpa only [h,mark,↓reduceIte] using u.norm i (g.x i)
    · simp [h,fades P g h,u.empty]
  coeff g := CellChannels.coefficient u (box g) g.x
  arm g := CellScore.row P g.x (box g)
  zero _ _ := by simp [CellScore.row,P.vanish]
  bound g i := CellChannels.main u _ _ _
  rest g i w := CellChannels.rest u _ _ _ _
  pair g k h := (pair P h).trans (CellScore.sym ..)

include u in
theorem bound {C : ℝ} (a : ∀ i x, |P.localTerm i x - P.pure q| ≤ C)
    (g : Tile M q Q n) :
    |cost P g| ≤ (C + BoundaryBudget.mass (v+r)/2) * HullBounds.size (model P q Q n) g := by
  have b := BoundaryBudget.positive (BoundaryBudget.together u.main (CellChannels.short u))
  have c := (abs_nonneg _).trans (a 0 (g.x 0))
  have e : |∑ i ∈ box g, single P q g.x 0 i| ≤ (box g).card*C := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => by simpa [single] using a i (g.x i))
  have d : ((box g).card:ℝ) ≤ HullBounds.size (model P q Q n) g :=
    Nat.cast_le.mpr (card_le_card ((model P q Q n).inside _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ C + BoundaryBudget.mass (v+r)/2))
  unfold cost score
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [e,CellChannels.energy u (box g) g.x]

end Dipolar.CellGas
