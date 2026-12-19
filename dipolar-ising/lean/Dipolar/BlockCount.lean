module

public import Dipolar.BlockDefect

/-!
# Surface errors in the count of alternating plaquettes
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow Dipolar.CellLabels
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open scoped Classical
open Dipolar.BlockDefect
namespace Dipolar.BlockCount

variable {h : ℕ} {t : Bool} {c : Choice h t} {q : Labels h t}
  {D : Finset Site} {a : Site} {P : Site → Prop} {ρ A γ : ℝ}

def places (P : Site → Prop) (D : Finset Site) := D.filter P
def density (P : Site → Prop) (ρ : ℝ) :=
  ∃ C : ℝ, ∀ D : Finset Site, |((places P D).card:ℝ) - D.card * ρ| ≤ C * perimeter D

def rim (D : Finset Site) (d : ℕ) := (SpinWindow.square (d+1)).biUnion (exits D)
def cost (d : ℕ) := ∑ i ∈ SpinWindow.square (d+1), LatticeDecay.size i

theorem price (D : Finset Site) (d : ℕ) : (rim D d).card ≤ cost d * perimeter D := by
  refine card_biUnion_le.trans ?_
  rw [cost,sum_mul]
  exact sum_le_sum fun i _ => EdgeBoundary.count D i

theorem fits (u : a ∈ D) {d : ℕ} (e : a ∉ rim D d) : pad d a ⊆ D := by
  intro i v
  obtain ⟨j,b,rfl⟩ := mem_image.mp v
  exact Classical.byContradiction (fun k => e (mem_biUnion.mpr ⟨j,b,mem_filter.mpr ⟨u,k⟩⟩))

def eligible (q : Labels h t) (P : Site → Prop) (x : Config) :=
  ∃ a, P a ∧ x = BlockDefect.flip q.val a

def pick (q : Labels h t) (P : Site → Prop) (x : Config) :=
  if v : eligible q P x then v.choose else 0

def leaders (c : Choice h t) (q : Labels h t) (P : Site → Prop) (D : Finset Site) :=
  univ.filter fun g : Cargo (cells c) q D => eligible q P (view g.x)

theorem chosen {g : Cargo (cells c) q D} (v : g ∈ leaders c q P D) :
    P (pick q P (view g.x)) ∧ view g.x = BlockDefect.flip q.val (pick q P (view g.x)) := by
  have e := (mem_filter.mp v).2
  simp only [pick,e,↓reduceDIte]
  exact e.choose_spec

theorem upper (c : Choice h t) (q : Labels h t) (P : Site → Prop) (D : Finset Site) :
    (leaders c q P D).card ≤ (places P D).card := by
  apply card_le_card_of_injOn (fun g => pick q P (view g.x))
  · intro g v
    obtain ⟨l,r⟩ := chosen v
    exact mem_filter.mpr ⟨g.domain (contained g r (anchor _)),l⟩
  intro g v k y e
  exact injective g k ((chosen v).2.trans
    ((congrArg (BlockDefect.flip q.val) e).trans (chosen y).2.symm))

theorem lower (c : Choice h t) (q : Labels h t) (P : Site → Prop) (D : Finset Site) :
    (places P D).card ≤ (leaders c q P D).card + cost c.d * perimeter D := by
  have v : (places P D \ rim D c.d).card ≤ (leaders c q P D).card := by
    apply card_le_card_of_surjOn (fun g => pick q P (view g.x))
    intro a y
    obtain ⟨z,i⟩ := mem_sdiff.mp y
    obtain ⟨b,m⟩ := mem_filter.mp z
    obtain ⟨g,e⟩ := BlockDefect.realize c q (fits b i)
    have l : g ∈ leaders c q P D := mem_filter.mpr ⟨mem_univ _,a,m,e⟩
    exact ⟨g,l,BlockDefect.same ((chosen l).2.symm.trans e)⟩
  have e : places P D ⊆ (places P D \ rim D c.d) ∪ rim D c.d := by
    intro i x
    exact mem_union.mpr ((em (i ∈ rim D c.d)).symm.imp_left (fun k => mem_sdiff.mpr ⟨x,k⟩))
  exact (card_le_card e).trans ((card_union_le ..).trans (Nat.add_le_add v (price D c.d)))

theorem discrepancy (c : Choice h t) (q : Labels h t) (p : density P ρ) :
    ∃ C : ℝ, ∀ D, |((leaders c q P D).card:ℝ) - D.card*ρ| ≤ C * perimeter D := by
  obtain ⟨C,e⟩ := p
  refine ⟨C+cost c.d,fun D => ?_⟩
  have u : ((leaders c q P D).card:ℝ) ≤ (places P D).card := by exact_mod_cast upper c q P D
  have l : ((places P D).card:ℝ) ≤ (leaders c q P D).card + (cost c.d:ℝ) * perimeter D := by
    exact_mod_cast lower c q P D
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (e D)).1,l]
  linarith only [(abs_le.mp (e D)).2,u,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (cost c.d)) (Nat.cast_nonneg (α := ℝ) (perimeter D))]

theorem full : density (fun _ => True) 1 := by
  exact ⟨0,fun D => by simp [places]⟩

theorem move (P Q : Site → Prop) (D : Finset Site) (b : Site)
    (s : ∀ i, P i → Q (i+b)) :
    (places P D).card ≤ (places Q D).card + (exits D b).card := by
  have t : (places P D \ exits D b).card ≤ (places Q D).card := by
    refine card_le_card_of_injOn (fun i => i+b) ?_ (add_left_injective b).injOn
    intro i z
    obtain ⟨v,e⟩ := mem_sdiff.mp z
    obtain ⟨h,y⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨Classical.byContradiction (fun w => e (mem_filter.mpr ⟨h,w⟩)),s i y⟩
  have u : places P D ⊆ (places P D \ exits D b) ∪ exits D b := by
    intro i x
    exact mem_union.mpr ((em (i ∈ exits D b)).symm.imp_left (fun k => mem_sdiff.mpr ⟨x,k⟩))
  exact (card_le_card u).trans ((card_union_le ..).trans (Nat.add_le_add t le_rfl))

def oddColumn (i : Site) := i.1 % 2 = 1

theorem half : density oddColumn (1/2) := by
  refine ⟨1,fun D => ?_⟩
  let Q := fun i => ¬ oddColumn i
  let b : Site := (1,0)
  have x := move oddColumn Q D b (by simp [Q,oddColumn,b]; omega)
  have y := move Q oddColumn D b (by simp [Q,oddColumn,b]; omega)
  have t : (exits D b).card ≤ perimeter D := EdgeBoundary.step D b (Or.inl rfl)
  have e : (places oddColumn D).card + (places Q D).card = D.card :=
    @card_filter_add_card_filter_not _ D oddColumn (fun _ => Classical.propDecidable _)
      (fun _ => Classical.propDecidable _)
  have k : ((places oddColumn D).card:ℝ)*2 ≤ D.card + (perimeter D:ℝ) := by
    exact_mod_cast (show (places oddColumn D).card*2 ≤ D.card + perimeter D by omega)
  have l : (D.card:ℝ) ≤ (places oddColumn D).card*2 + (perimeter D:ℝ) := by
    exact_mod_cast (show D.card ≤ (places oddColumn D).card*2 + perimeter D by omega)
  rw [abs_le]
  constructor <;> linarith only [k,l,Nat.cast_nonneg (α := ℝ) (perimeter D)]

def isolated (J : ℝ) (x : Config) (P : Site → Prop) (A γ : ℝ) :=
  (∀ a, P a → toll J x a = A) ∧
    ∀ D y, Agrees D x y → y ≠ x → (¬ ∃ a, P a ∧ y = BlockDefect.flip x a) →
      A+γ ≤ difference J D x y

theorem level_of_isolated (c : Choice h t) (q : Labels h t) (p : density P ρ)
    (v : isolated (exchange t h) q.val P A γ) :
    level c q A γ ρ := by
  obtain ⟨C,k⟩ := discrepancy c q p
  refine ⟨(SpinWindow.square (c.d+1)).card,C,fun D =>
    ⟨leaders c q P D,k D,fun g i => ?_,fun g i => ?_⟩⟩
  · obtain ⟨b,s⟩ := chosen i
    exact ⟨size_bound g s,(spent g s).trans (v.1 _ b)⟩
  exact v.2 (box g) (view g.x) (ground g) (BlockDefect.nonempty g)
    (fun h => i (mem_filter.mpr ⟨mem_univ _,h⟩))

end Dipolar.BlockCount
