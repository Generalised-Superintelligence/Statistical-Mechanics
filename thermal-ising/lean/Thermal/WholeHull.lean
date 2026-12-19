module

public import Thermal.ConditionalCut

/-!
# A contour bound can be checked on its own body

All fillings of a fixed contour have the same body. If another object
blocks even one site of it, the conditional probability is zero.
Otherwise the entire body is available and the only remaining
dependence on the surroundings is the induced source.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut
open Thermal.CutWeights Thermal.ConditionalCut

namespace Thermal.WholeHull

variable {I Γ : Type*} [DecidableEq I] [DecidableEq Γ] [Fintype Γ]
variable {G : Model I Γ} {A O S : Finset Γ} {Q D : Finset I} {g : Γ} {h : Γ → ℝ}

omit [DecidableEq I] [DecidableEq Γ] in
theorem empty (G : Model I Γ) (h : Γ → ℝ) : Z G ∅ h = 1 := by
  classical
  have e : plans G ∅ = {∅} := by
    ext A
    rw [mem_singleton]
    constructor
    · intro a
      refine eq_empty_iff_forall_notMem.mpr fun g t => ?_
      exact (G.live g).ne_empty (subset_empty.mp (((mem G).mp a).1 _ t))
    · rintro rfl; exact HullGas.empty ..
  simp [Z,e,score]

theorem full (u : G.body g = D) (h : Γ → ℝ) :
    chance G D h g = exp (G.cost g+h g) / Z G D h := by
  subst D
  rw [FreezeHull.weight (G := G) (g := g) h (Subset.refl _),FreezeHull.factor,
    sdiff_eq_empty_iff_subset.mpr (G.inside g),empty,mul_one]

def test (S : Finset Γ) (g : Γ) : ℝ := if g ∈ S then 1 else 0

omit [DecidableEq I] in
theorem average (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) (S : Finset Γ) :
    avg G D h (test S) = ∑ g ∈ S, chance G D h g := by
  rw [DistributedTest.formula]
  simp [test,ite_mul]

omit [Fintype Γ] in
theorem read (u : ∀ g ∈ S, G.body g = D) (A : Finset Γ) :
    total (test S) A = total (test S) (inner G D A) := by
  symm
  apply sum_subset (filter_subset ..)
  intro g b c
  exact ite_eq_right (fun m => c (mem_filter.mpr ⟨b,(u _ m).subset⟩))

theorem localize (u : ∀ g ∈ S, G.body g = D) (h : Γ → ℝ)
    {b : ℝ} (z : 0 ≤ b)
    (p : ∀ O, (fiber G Q D O).Nonempty → free G D O = D →
      ∑ g ∈ S, exp (G.cost g + source G h O g) ≤ b * Z G D (source G h O)) :
    ∑ g ∈ S, chance G Q h g ≤ b := by
  by_cases s : D ⊆ Q
  · rw [← average,avg,show total (test S) =
        (fun A => total (test S) (inner G D A)) from funext (read u)]
    apply ConditionalCut.bound h s
    intro O a
    rw [← avg,average]
    by_cases e : free G D O = D
    · rw [e]
      have d := (div_le_iff₀ (positive G D (source G h O))).mpr (p O a e)
      rw [sum_div] at d
      refine le_trans (le_of_eq ?_) d
      exact sum_congr rfl fun g m => full (u g m) _
    have t : ¬D ⊆ free G D O := fun k => e (Subset.antisymm (HullCut.subset ..) k)
    exact (sum_eq_zero fun g m => Occupancy.off G _ _ (by rw [u g m]; exact t)).le.trans z
  exact (sum_eq_zero fun g m => Occupancy.off G _ _ (by rw [u g m]; exact s)).le.trans z

end Thermal.WholeHull
