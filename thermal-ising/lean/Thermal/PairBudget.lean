module

public import Thermal.RemoteRows

/-!
# From pairwise bounds to an exterior source

The estimates only use the individual sites, with no factor for
the number or complexity of objects outside the region. This is also
why no hypothesis about their sizes is needed after freezing.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds
open Thermal.HullResponse Thermal.RemoteRows Thermal.Occupancy

namespace Thermal.PairBudget

variable {I Γ : Type*} (G : Model I Γ) (C : I → I → ℝ)

def rows (g : Γ) (i : I) := ∑ j ∈ G.body g, C i j

def controls (f : Γ → Γ → ℝ) :=
  ∀ g k, Disjoint (G.body g) (G.body k) →
    |f g k| ≤ ∑ i ∈ G.body k, rows G C g i

def full (B : ℝ) := ∀ i (S : Finset I), ∑ j ∈ S, C i j ≤ B

def across (D : Finset I) (c : I → ℝ) :=
  ∀ i (S : Finset I), Disjoint S D → ∑ j ∈ S, C i j ≤ c i

variable {G C} {D : Finset I} {B : ℝ} {A : Finset Γ} {t h : Γ → ℝ}
variable [DecidableEq I]

theorem collect (p : Outside G D A t) {c : I → ℝ} (u : across C D c) (i : I) :
    ∑ g ∈ A, rows G C g i ≤ c i := by
  have e : Disjoint (A.biUnion G.body) D := by
    apply disjoint_left.mpr
    intro j b
    obtain ⟨g,a,v⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (p.far g a) v
  unfold rows
  rw [← sum_biUnion p.separate]
  exact u i _ e

theorem bound {f : Γ → Γ → ℝ} (w : controls G C f) (p : Outside G D A t)
    {c : I → ℝ} (u : across C D c) :
    dominated G D (fun k => ∑ g ∈ A, t g * f g k) c := by
  intro k b
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (s := A) (f := fun g => |t g * f g k|)
    (g := fun g => ∑ i ∈ G.body k, rows G C g i) (fun g a => ?_)) ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (p.scale g a)).trans
      (w g k ((p.far g a).mono_right b))
  rw [sum_comm]
  exact sum_le_sum fun i _ => collect p u i

theorem exterior (w : controls G C G.link) (p : valid G D h)
    {c : I → ℝ} (u : across C D c) : dominated G D h c := by
  obtain ⟨A,t,b,e⟩ := p
  intro k a
  rw [e k a]
  exact bound w b u k a

omit [DecidableEq I] in
theorem price (r : full (fun i j => C j i) B) (z : 0 ≤ B) (G : Model I Γ)
    (S : Finset I) (g : Γ) : ∑ i ∈ S, rows G C g i ≤ B * size G g := by
  unfold rows
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => r j S)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (G.inside g))) z

variable [Fintype Γ] [DecidableEq Γ]

def rare (G : Model I Γ) (η : ℝ) :=
  ∀ {D h}, valid G D h → ∀ i ∈ D,
    ∑ g ∈ choices G D i, chance G D h g * size G g ≤ η

theorem dilute (w : controls G C G.link) (v : ∀ i j, 0 ≤ C i j)
    (r : full (fun i j => C j i) B) (z : 0 ≤ B)
    {η : ℝ} (a : 0 ≤ η) (s : (2+3*B)*η ≤ 1) (e : rare G η) :
    Dilute G (valid G) η B := by
  refine ⟨a,z,s,fun {_ _ _} => RemoteRows.restrict,fun {_ _} => RemoteRows.freeze,?_,e⟩
  intro D h _ g _
  refine ⟨rows G C g,fun _ => sum_nonneg fun _ _ => v ..,?_,price r z G _ g⟩
  intro k b
  exact w g k (disjoint_left.mpr fun i m n => (mem_sdiff.mp (b n)).2 (G.inside _ m))

end Thermal.PairBudget
