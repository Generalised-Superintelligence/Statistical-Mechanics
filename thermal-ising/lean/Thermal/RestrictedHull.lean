module

public import Thermal.Catalogue

/-!
# Interior estimates survive exclusions outside

Suppose every object that fits inside F is allowed. The event that
the entire configuration uses allowed objects is then visible from
the exterior of F. This observation removes the need for pressure
estimates in selectively thinned models.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut Thermal.CutWeights
open Thermal.Catalogue Thermal.ConditionalCut

namespace Thermal.RestrictedHull

variable {I Γ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Γ]
variable {G : Model I Γ} {H S : Finset Γ} {D Q : Finset I} {b : ℝ}

omit [Fintype Γ] in
theorem visible (u : ∀ g, G.body g ⊆ D → g ∈ H) (A : Finset Γ) :
    keep H A = keep H (outer G D A) := by
  have e : A ⊆ H ↔ outer G D A ⊆ H := by
    refine ⟨fun t => (filter_subset _ _).trans t,fun t g v => ?_⟩
    by_cases p : G.body g ⊆ D
    · exact u _ p
    exact t (mem_filter.mpr ⟨v,p⟩)
  simp only [keep,e]

theorem bound (h : Γ → ℝ) (s : D ⊆ Q) (u : ∀ g, G.body g ⊆ D → g ∈ H)
    (f : Finset Γ → ℝ)
    (v : ∀ O, (fiber G Q D O).Nonempty →
      HullGas.expect G (free G D O) (source G h O) f ≤ b) :
    numerator G Q h H (fun A => f (inner G D A)) ≤ b * remain G Q h H := by
  let C := (plans G Q).image (outer G D)
  have m : ∀ A ∈ plans G Q, outer G D A ∈ C := fun _ w => mem_image_of_mem _ w
  unfold numerator remain HullGas.expect
  rw [← sum_fiberwise_of_maps_to m,← sum_fiberwise_of_maps_to m (fun A => prob G Q h A * keep H A),
    mul_sum]
  apply sum_le_sum
  intro O c
  obtain ⟨A,r,y⟩ := mem_image.mp c
  have e : (fiber G Q D O).Nonempty := ⟨A,mem_filter.mpr ⟨r,y⟩⟩
  have t (B) (w : B ∈ fiber G Q D O) : keep H B = keep H O :=
    (visible u B).trans (congrArg (keep H) (mem_filter.mp w).2)
  have p := (conditional h s e f).le.trans
    (mul_le_mul_of_nonneg_left (v O e) (div_nonneg
      (mul_nonneg (exp_pos _).le (HullGas.positive ..).le) (HullGas.positive ..).le))
  rw [← probability h s e] at p
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left p (nn H O)).trans ?_)
  · rw [mul_sum]
    exact sum_le_sum fun B w => by dsimp only; rw [t B w,mul_left_comm]
  rw [← mul_assoc,mul_comm _ b]
  apply le_of_eq
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun B w => by rw [t B w,mul_comm]

theorem localize (u : ∀ g ∈ S, G.body g = D) (h : Γ → ℝ)
    (s : D ⊆ Q) (allow : ∀ g, G.body g ⊆ D → g ∈ H) (z : 0 ≤ b)
    (p : ∀ O, (fiber G Q D O).Nonempty → free G D O = D →
      ∑ g ∈ S, chance G D (source G h O) g ≤ b) :
    ∑ g ∈ S, probOf G Q h H g ≤ b := by
  rw [total_prob,div_le_iff₀ (Catalogue.positive ..),
    show total (WholeHull.test S) =
      (fun A => total (WholeHull.test S) (inner G D A)) from funext (WholeHull.read u)]
  apply bound h s allow
  intro O a
  rw [← avg,WholeHull.average]
  by_cases e : free G D O = D
  · rw [e]; exact p O a e
  have t : ¬D ⊆ free G D O := fun k => e (Subset.antisymm (HullCut.subset ..) k)
  exact (sum_eq_zero fun g m => Occupancy.off G _ _ (by rw [u g m]; exact t)).le.trans z

end Thermal.RestrictedHull
