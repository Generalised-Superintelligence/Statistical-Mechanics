module

public import Dipolar.LocalFamily

/-!
# Boundary loss in the number of possible anchors
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow Dipolar.CellLabels
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open scoped Classical
open Dipolar.BlockDefect (ground nonempty injective pad ext_pad)
open Dipolar.BlockCount (places density cost rim fits price)
open Dipolar.LocalFamily (Shape)
namespace Dipolar.LocalFrequency

variable {h : ℕ} {t : Bool} {c : Choice h t} {q : Labels h t}
  {D : Finset Site} {a b i : Site} {x : Config}
variable {ι : Type} {F : Config → Site → ι → Config} {k : ι}
variable {P : Site → Prop} {ρ : ℝ}

def eligible (F : Config → Site → ι → Config) (q : Labels h t) (P : Site → Prop) (k : ι)
    (x : Config) := ∃ a, P a ∧ x = F q.val a k

def pick (F : Config → Site → ι → Config) (q : Labels h t) (P : Site → Prop) (k : ι)
    (x : Config) := if v : eligible F q P k x then v.choose else 0

def leaders (F : Config → Site → ι → Config) (c : Choice h t) (q : Labels h t)
    (P : Site → Prop) (D : Finset Site) (k : ι) :=
  univ.filter fun g : Cargo (cells c) q D => eligible F q P k (view g.x)

theorem chosen {g : Cargo (cells c) q D} (v : g ∈ leaders F c q P D k) :
    P (pick F q P k (view g.x)) ∧ view g.x = F q.val (pick F q P k (view g.x)) k := by
  have e := (mem_filter.mp v).2
  simp only [pick,e,↓reduceDIte]
  exact e.choose_spec

variable (s : Shape F)
include s

theorem upper (c : Choice h t) (q : Labels h t) (P : Site → Prop) (D : Finset Site) (k : ι) :
    (leaders F c q P D k).card ≤ (places P D).card := by
  apply card_le_card_of_injOn (fun g => pick F q P k (view g.x))
  · intro g v
    obtain ⟨l,r⟩ := chosen v
    exact mem_filter.mpr ⟨g.domain (LocalFamily.contained s g r),l⟩
  intro g v u y e
  exact injective g u ((chosen v).2.trans
    ((congrArg (fun a => F q.val a k) e).trans (chosen y).2.symm))

theorem lower (c : Choice h t) (q : Labels h t) (P : Site → Prop) (D : Finset Site) (k : ι) :
    (places P D).card ≤ (leaders F c q P D k).card + cost (c.d+s.radius) * perimeter D := by
  have v : (places P D \ rim D (c.d+s.radius)).card ≤ (leaders F c q P D k).card := by
    apply card_le_card_of_surjOn (fun g => pick F q P k (view g.x))
    intro a y
    obtain ⟨z,i⟩ := mem_sdiff.mp y
    obtain ⟨b,m⟩ := mem_filter.mp z
    obtain ⟨g,e⟩ := LocalFamily.realize s c q k (fits b i)
    have l : g ∈ leaders F c q P D k := mem_filter.mpr ⟨mem_univ _,a,m,e⟩
    exact ⟨g,l,(s.unique _ _ _ _ _ ((chosen l).2.symm.trans e)).1⟩
  have e : places P D ⊆ (places P D \ rim D (c.d+s.radius)) ∪ rim D (c.d+s.radius) := by
    intro i x
    exact mem_union.mpr ((em (i ∈ rim D (c.d+s.radius))).symm.imp_left (fun k => mem_sdiff.mpr ⟨x,k⟩))
  exact (card_le_card e).trans ((card_union_le ..).trans (Nat.add_le_add v (price D (c.d+s.radius))))

theorem discrepancy (c : Choice h t) (q : Labels h t) (k : ι) (p : density P ρ) :
    ∃ C : ℝ, ∀ D, |((leaders F c q P D k).card:ℝ) - D.card*ρ| ≤ C * perimeter D := by
  obtain ⟨C,e⟩ := p
  refine ⟨C+cost (c.d+s.radius),fun D => ?_⟩
  have u : ((leaders F c q P D k).card:ℝ) ≤ (places P D).card := by exact_mod_cast upper s c q P D k
  have l : ((places P D).card:ℝ) ≤ (leaders F c q P D k).card + (cost (c.d+s.radius):ℝ) * perimeter D := by
    exact_mod_cast lower s c q P D k
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (e D)).1,l]
  linarith only [(abs_le.mp (e D)).2,u,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (cost (c.d+s.radius))) (Nat.cast_nonneg (α := ℝ) (perimeter D))]

theorem disjoint (c : Choice h t) (q : Labels h t) (P : ι → Site → Prop) (D : Finset Site)
    {l : ι} (v : k ≠ l) : Disjoint (leaders F c q (P k) D k) (leaders F c q (P l) D l) :=
  disjoint_left.mpr fun _ i j => v (s.unique _ _ _ _ _ ((chosen i).2.symm.trans (chosen j).2)).2

end Dipolar.LocalFrequency
