module

public import Thermal.HullCut

/-!
# Allocating the score of a decorated gas to sites

Each object charges one site in its body for its own log weight and
half of each incident pair score. Only objects meeting both sides of
a cut contribute to the error in this accounting.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Hulls Thermal.HullGas Thermal.HullCut
namespace Thermal.HullScore

variable {I Γ : Type*} (G : Model I Γ)

def influence (O : Finset Γ) (k : Γ) := total (G.link k) O

def amount (A : Finset Γ) (g : Γ) := G.cost g + influence G A g / 2

def anchor (g : Γ) := (G.live g).choose

theorem anchor_mem (g : Γ) : anchor G g ∈ G.body g := (G.live g).choose_spec

theorem pair (A O : Finset Γ) :
    total (influence G A) O = total (influence G O) A := by
  simp only [total,influence]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => G.symmetric ..

theorem single (A : Finset Γ) : total (amount G A) A = score G 0 A := by
  simp [total,amount,influence,score]

variable [DecidableEq Γ] {A O : Finset Γ}

theorem half (u : Disjoint O A) :
    total (amount G (O ∪ A)) A = score G 0 A + total (influence G O) A / 2 := by
  simp only [total,amount,influence,score,Pi.zero_apply,add_zero,sum_union u,sum_div,
    ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [add_comm (∑ g ∈ O, G.link k g),add_div,add_assoc,sum_div,sum_div]

theorem sum (u : Disjoint O A) :
    score G 0 (O ∪ A) = score G 0 O + score G (influence G O) A := by
  have e : score G (influence G O) A = score G 0 A + total (influence G O) A := by
    have v := affine G 0 (influence G O) 1 A
    rwa [show shift 0 (influence G O) 1 = influence G O by ext; simp [shift],one_mul] at v
  have q : total (amount G (O ∪ A)) O =
      score G 0 O + total (influence G O) A / 2 := by
    rw [Finset.union_comm,half G u.symm,pair]
  have r : total (amount G (O ∪ A)) (O ∪ A) =
      total (amount G (O ∪ A)) O + total (amount G (O ∪ A)) A := sum_union u
  rw [single,q,half G u] at r
  linarith only [r,e]

variable [DecidableEq I]

def site (A : Finset Γ) (i : I) :=
  ∑ g ∈ A, if anchor G g = i then amount G A g else 0

def remainder (D : Finset I) (A : Finset Γ) :=
  ∑ g ∈ shared G D A, if anchor G g ∈ D then amount G A g else 0

omit [DecidableEq Γ] in
theorem allocated (A : Finset Γ) (D : Finset I) :
    ∑ i ∈ D, site G A i = total (amount G A) (inner G D A) + remainder G D A := by
  simp only [site,total,inner,remainder,shared,outer,sum_filter]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  by_cases b : G.body g ⊆ D
  · simp [b,b (anchor_mem G g)]
  by_cases m : anchor G g ∈ D
  · have p : (G.body g ∩ D).Nonempty := ⟨_,mem_inter.mpr ⟨anchor_mem G g,m⟩⟩
    simp [p,b,m]
  · simp [m,b]

theorem cut (D : Finset I) (A : Finset Γ) :
    ∑ i ∈ D, site G A i = score G 0 (inner G D A) +
      total (influence G (outer G D A)) (inner G D A) / 2 + remainder G D A := by
  have e := half G (separated G D A)
  rw [parts] at e
  rw [allocated,e]

omit [DecidableEq Γ] in
theorem error (D : Finset I) (A : Finset Γ) {w : Γ → ℝ}
    (b : ∀ g ∈ shared G D A, |amount G A g| ≤ w g) :
    |remainder G D A| ≤ total w (shared G D A) := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun g m => ?_)
  split
  · exact b g m
  · exact (abs_zero.le).trans ((abs_nonneg _).trans (b g m))

end Thermal.HullScore
