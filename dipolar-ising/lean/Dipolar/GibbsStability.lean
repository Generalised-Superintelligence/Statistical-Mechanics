module

public import Dipolar.Peierls
public import Dipolar.GibbsStripes

/-!
# Positive defect cost for the actual Gibbs weights at every width crossing

This is a deterministic estimate for the energies entering the DLR
kernel. It covers arbitrary exterior phases in either orbit and all
finite volumes, with a single constant for the chosen window and J.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Patterns Thermal.SquareSignal Dipolar.GibbsStripes
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.GibbsEnergy Dipolar.PatternTable
open Dipolar.LinePhase Dipolar.Moments Dipolar.LineRigidity

namespace Dipolar.GibbsStability

variable {h k : ℕ} {J : ℝ} {t : Bool} {Q : Config → Prop} {P : State → Prop}

theorem onto : Function.Surjective config := by
  intro x
  exact ⟨fun i => !x (point i),by ext a; simp [config]⟩

theorem centers (agree : ∀ q, Q (config q) ↔ P q) (S : Finset Plane) (y : State) :
    PeriodizeChange.sites Q (sites S) (config y) = point '' defects P S y := by
  ext b
  obtain ⟨i,rfl⟩ := point.surjective b
  have eq : point i ∈ point '' defects P S y ↔ i ∈ defects P S y := by
    constructor
    · rintro ⟨j,hj,w⟩
      exact point.injective w ▸ hj
    · exact fun hi => ⟨_,hi,rfl⟩
  rw [eq]
  constructor
  · intro w q hq
    obtain ⟨a,ha,ne⟩ := w (config q) ((agree q).mpr hq)
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    exact ⟨j,hj,by simpa [shift_apply,config,← map_add] using ne⟩
  · intro w q hq
    obtain ⟨r,rfl⟩ := onto q
    obtain ⟨a,ha,ne⟩ := w r ((agree r).mp hq)
    exact ⟨point a,mem_map.mpr ⟨_,ha,rfl⟩,by simpa [shift_apply,config,← map_add] using ne⟩

theorem transfer (agree : ∀ q, Q (config q) ↔ P q)
    (cost : PeriodizeChange.Peierls J Q) : Stability J P := by
  intro S
  obtain ⟨c,p,b⟩ := cost (sites S)
  refine ⟨c,p,fun q hq A y same => ?_⟩
  have w := b (config q) ((agree q).mpr hq) (sites A) (config y) (transport same)
  rw [centers agree,Set.ncard_image_of_injective _ point.injective,
    Set.finite_image_iff point.injective.injOn,← difference J same] at w
  exact w

/-- The staggered and ordinary crossings, in order of increasing width. -/
def exchange (t : Bool) (h : ℕ) := crossing (D t) h

theorem side (p : 0 < h) (t : Bool) :
    exchange t h ≠ threshold ∧ decide (exchange t h < threshold) = t := by
  cases t
  · have b : threshold < exchange false h :=
      FirstBand.above.trans_le ((crossing_order false).monotone p)
    exact ⟨b.ne',decide_eq_false b.not_gt⟩
  · have b : exchange true h < threshold :=
      (below_width true p).trans (width_lt h)
    exact ⟨b.ne,decide_eq_true b⟩

theorem widths (p : 0 < h) (t : Bool) :
    band t (exchange t h) k ↔ k = h ∨ k = h+1 := by
  have b : band t (exchange t h) h :=
    ⟨p,Or.inr ((crossing_order t).monotone (Nat.sub_le _ _)),le_rfl⟩
  constructor
  · intro w
    have a : h ≤ k := (crossing_order t).le_iff_le.mp w.2.2
    have u := max_width b w
    omega
  · rintro (rfl|rfl)
    · exact b
    · exact ⟨Nat.succ_pos _,Or.inr le_rfl,(crossing_order t).monotone (Nat.le_succ _)⟩

theorem patterns (p : 0 < h) (t : Bool) (q : State) :
    listed (exchange t h) (config q) ↔ both h t q := by
  rw [listed,(side p t).2]
  constructor
  · rintro ⟨k,b,a⟩
    rcases (widths p t).mp b with rfl|rfl
    · exact Or.inl ((shape p t q).mp a)
    · exact Or.inr ((shape (Nat.succ_pos h) t q).mp a)
  · rintro (a|a)
    · exact ⟨h,(widths p t).mpr (Or.inl rfl),(shape p t q).mpr a⟩
    · exact ⟨h+1,(widths p t).mpr (Or.inr rfl),(shape (Nat.succ_pos h) t q).mpr a⟩

theorem crossing_cost (p : 0 < h) (t : Bool) :
    Stability (exchange t h) (both h t) :=
  transfer (patterns p t) (Peierls.all (side p t).1)

end Dipolar.GibbsStability
