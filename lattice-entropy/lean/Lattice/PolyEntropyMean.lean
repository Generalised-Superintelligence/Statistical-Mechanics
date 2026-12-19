module

public import Lattice.PolyEntropyBad

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical
open Lattice.LocalRule Lattice.SiteChange Lattice.EditWindows Lattice.OrderCost Lattice.TiedLayer
open Lattice.Crystal Lattice.ShiftTrace
open Lattice.WindowMean

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d] [LinearOrder d]
variable {q : Finset (d → ℤ) → ℝ} {A : (d → ℝ) → Finset (d → ℤ)}
variable {B V : Finset (d → ℤ)} {z : d → ℤ} {θ : d → ℝ}
variable {w : (d → ℤ) → ℝ} {κ δ : ℝ}

omit [LinearOrder d] in
private theorem crop_card_le (B V : Finset (d → ℤ)) (z : d → ℤ) :
    (crop B z V).card ≤ B.card := by
  have hsub : crop B z V ⊆ frame B z := fun _ hx => mem_frame.mpr (mem_filter.mp hx).2
  exact (card_le_card hsub).trans card_image_le

omit [LinearOrder d] in
/-- A wrong window is charged its uniform site-change bound. -/
theorem bad_slot (r : Rule q)
    (agree : ∀ u ∈ unitCell, changes (A θ) (A u) V)
    (m : IntegrableOn (fun u => q (crop B z (A u))) unitCell) :
    (∫ u in unitCell, q (crop B z (A u)) - q (crop B z (A θ))) ≤
      B.card*r.K := by
  have i : IntegrableOn (fun u => q (crop B z (A u)) - q (crop B z (A θ))) unitCell :=
    m.sub (integrableOn_const (C:=q (crop B z (A θ))) cell_finite)
  have j := setIntegral_mono_on i (integrableOn_const (C:=(B.card:ℝ)*r.K) cell_finite)
    cell_measurable (by
      intro u hu
      have h := r.lipschitz (restricted (B := B) z (agree u hu))
      rw [abs_sub_comm] at h
      have hcard : ((crop B z V).card:ℝ) ≤ B.card := by exact_mod_cast crop_card_le B V z
      exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hcard r.k0)))
  rwa [cell_const] at j

/-- Summing the good-window comparisons and charging the exceptional
centers individually retains the sharp one-sided layer estimate. -/
theorem summed_except (r : Rule q) (zero : ∀ φ, r.γ (lower φ) = 0)
    (l : Floor r.γ κ) (a : 0 ≤ κ) (b : 0 ≤ δ)
    (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (agree : ∀ u ∈ unitCell, changes (A θ) (A u) V)
    (m : ∀ f : Finset (d → ℤ) → ℝ, IntegrableOn (fun u => f (A u)) unitCell)
    (Bad : Finset (d → ℤ)) (plane : ∀ z ∉ Bad, Planar A B V z θ δ)
    {Z : Finset (d → ℤ)} (cov : covers B Z V) :
    mean (total q B Z) A - total q B Z (A θ) ≤
      2 * (V.card * ∑ i ∈ B, w i) + V.card * (B.card * (κ + δ*r.K)) +
        (Bad.card : ℝ)*(B.card*r.K) := by
  let g := fun z (u : d → ℝ) => q (crop B z (A u)) - q (crop B z (A θ))
  let base := fun z => 2 * (∑ x ∈ crop B z V, w (x-z)) + (crop B z V).card * (κ + δ*r.K)
  let extra := fun z => if z ∈ Bad then (B.card:ℝ)*r.K else 0
  have gi (z : d → ℤ) (_ : z ∈ Z) : Integrable (g z) (volume.restrict unitCell) :=
    (m (fun S => q (crop B z S))).sub
      (integrableOn_const (C:=q (crop B z (A θ))) cell_finite)
  have base_nonneg (z : d → ℤ) : 0 ≤ base z := by
    dsimp [base]
    have h := sum_nonneg (s := crop B z V) (fun x _ => p (x-z))
    positivity [r.k0]
  have bound (z : d → ℤ) : (∫ u in unitCell, g z u) ≤ base z + extra z := by
    by_cases hz : z ∈ Bad
    · have h := bad_slot r agree (m (fun S => q (crop B z S)))
      dsimp [g,extra]
      rw [ite_eq_left hz]
      exact h.trans (le_add_of_nonneg_left (base_nonneg z))
    · dsimp [g,extra]
      rw [ite_eq_right hz,add_zero]
      exact one r zero l a b env p agree (m (fun S => q (crop B z S))) (plane z hz)
  have hsum := sum_le_sum (s := Z) (fun z _ => bound z)
  rw [← integral_finsetSum Z gi] at hsum
  simp only [g,sum_sub_distrib] at hsum
  change (∫ u in unitCell, total q B Z (A u)-total q B Z (A θ)) ≤ _ at hsum
  rw [integral_sub (m (total q B Z)) (integrableOn_const cell_finite),cell_const] at hsum
  have he : ∑ z ∈ Z, extra z ≤ (Bad.card:ℝ)*(B.card*r.K) := by
    unfold extra
    rw [← Finset.sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    have hcard : ((Z.filter fun z => z ∈ Bad).card:ℝ) ≤ Bad.card := by
      exact_mod_cast card_le_card (show Z.filter (fun z => z ∈ Bad) ⊆ Bad from
        fun _ hz => (mem_filter.mp hz).2)
    exact mul_le_mul_of_nonneg_right hcard (by positivity [r.k0])
  have hb : ∑ z ∈ Z, base z =
      2 * (V.card * ∑ i ∈ B, w i) + V.card * (B.card * (κ + δ*r.K)) := by
    unfold base
    rw [sum_add_distrib,← mul_sum,weighted cov]
    have k := weighted cov (fun _ => κ+δ*r.K)
    simp only [sum_const,nsmul_eq_mul] at k
    rw [k]
  rw [sum_add_distrib,hb] at hsum
  exact hsum.trans (add_le_add le_rfl he)

/-- Localize the statistic using translated windows, and allow a finite
set of centers where a planar comparison is unavailable. -/
theorem comparison_except (r : Rule q) (zero : ∀ φ, r.γ (lower φ) = 0)
    (l : Floor r.γ κ) (a : 0 ≤ κ) (b : 0 ≤ δ)
    (env : Controls r.γ B w) (p : ∀ i, 0 ≤ w i)
    (agree : ∀ u ∈ unitCell, changes (A θ) (A u) V)
    (m : ∀ f : Finset (d → ℤ) → ℝ, IntegrableOn (fun u => f (A u)) unitCell)
    (Bad : Finset (d → ℤ)) (plane : ∀ z ∉ Bad, Planar A B V z θ δ)
    {F : Finset (d → ℤ)} (f : ∀ u ∈ unitCell, A u ⊆ F) (t : θ ∈ unitCell)
    (size : 0 < B.card) {ε : ℝ} (small : ∑ i ∈ B, w i ≤ B.card * ε) :
    mean q A - q (A θ) ≤ V.card * (κ + 3*ε + δ*r.K) + Bad.card*r.K := by
  let Z := centers B (F ∪ V)
  have h : covers B Z V := fun x hx => covered B _ _ (mem_union_right F hx)
  have u : covers B Z F := fun x hx => covered B _ _ (mem_union_left V hx)
  have e := summed_except r zero l a b env p agree m Bad plane h
  have g := remainder r env p agree m u f t
  apply le_of_mul_le_mul_left _ (show 0 < (B.card:ℝ) by exact_mod_cast size)
  linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) V.card)]

#print axioms comparison_except

end Lattice.PolyEntropy
