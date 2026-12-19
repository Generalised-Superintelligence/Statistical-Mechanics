module

public import Lattice.Sampling
public import Mathlib.Tactic

/-!
# Long translations control the sign of a sampling error

For a finite sample the number of exiting sites is subadditive in the
translation. Compare a step with a fixed large integral multiple, take the
scaling limit, and then increase the multiple. The possible shortfall is at
most the common sampling error divided by the multiple. No convergence
of the boundary pattern is required.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open Lattice.Crystal Lattice.Sampling
namespace Lattice.Amplification

section Discrete

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem crossings_add (A : Finset G) (h k : G) :
    crossings A (h+k) ≤ crossings A h + crossings A k := by
  let E (v : G) := A.filter fun x => x + v ∉ A
  have incl : E (h+k) ⊆ E h ∪ (E k).image (fun i => i - h) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_union.mpr
    by_cases t : x + h ∈ A
    · exact Or.inr (Finset.mem_image.mpr ⟨x+h, Finset.mem_filter.mpr ⟨t,
        by simpa only [add_assoc] using b⟩, add_sub_cancel_right _ _⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨a,t⟩)
  exact (Finset.card_le_card incl).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

theorem crossings_multiple (A : Finset G) (h : G) (m : ℕ) :
    crossings A (m • h) ≤ m * crossings A h := by
  induction m with
  | zero => simp [crossings]
  | succ m ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact (crossings_add A _ _).trans (Nat.add_le_add_right ih _)

theorem crossings_change (A B : Finset G) (h : G) :
    crossings A h ≤ crossings B h + (A \ B).card + (B \ A).card := by
  let U := (B.filter fun x => x + h ∉ B) ∪ (A \ B)
  have incl : (A.filter fun x => x + h ∉ A) ⊆ U ∪ (B \ A).image (fun x => x - h) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_union.mpr
    by_cases q : x ∈ B
    · by_cases t : x+h ∈ B
      · exact Or.inr (Finset.mem_image.mpr ⟨x+h, Finset.mem_sdiff.mpr ⟨t,b⟩,
          add_sub_cancel_right _ _⟩)
      · exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨q,t⟩)))
    · exact Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨a,q⟩)))
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le))

end Discrete

variable {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α}

/-- With a single displacement-independent error bound, the negative part
goes to zero. The continuum input is just the linear first variation along
the ray through h. -/
theorem negative_part (S : α → Set (ι → ℝ)) (A : α → Finset (ι → ℤ))
    (r : α → ℝ) (hr : ∀ n, 0 ≤ r n) (h : ι → ℤ) {C V : ℝ}
    (bound : ∀ n v, |crossingDefect (S n) (A n) (r n) v| ≤ C)
    (ray : ∀ m : ℕ, 0 < m →
      Tendsto (fun n => r n * volumeLoss (S n) (m • h)) l (𝓝 ((m : ℝ) * V))) :
    Tendsto (fun n => max (-(crossingDefect (S n) (A n) (r n) h)) 0) l (𝓝 0) := by
  have one : Tendsto (fun n => r n * volumeLoss (S n) h) l (𝓝 V) := by
    simpa using ray 1 (by decide)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun n => lt_of_lt_of_le ha (le_max_right _ _)), ?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (C / ε)
  let m := k+1
  have pm : 0 < m := Nat.succ_pos _
  have pm' : 0 < (m : ℝ) := by exact_mod_cast pm
  have large : C < m * ε := (div_lt_iff₀ he).mp
    (hk.trans (by unfold m; push_cast; linarith))
  have zero := (one.const_mul (m : ℝ)).sub (ray m pm)
  rw [sub_self] at zero
  filter_upwards [zero.eventually (gt_mem_nhds (sub_pos.mpr large))] with n hn
  apply max_lt _ he
  have a : (crossings (A n) (m • h) : ℝ) ≤ (m : ℝ) * crossings (A n) h := by
    exact_mod_cast crossings_multiple (A n) h m
  have b := (abs_le.mp (bound n (m • h))).1
  apply lt_of_mul_lt_mul_left _ pm'.le
  unfold crossingDefect at b ⊢
  change m * (r n * volumeLoss (S n) h) - r n * volumeLoss (S n) (m • h) <
      m * ε - C at hn
  linarith only [mul_le_mul_of_nonneg_left a (hr n),b,hn]

/-- The zero-temperature variance criterion. For a fixed projector, the
moving-weight domination and the sign hypotheses follow from a uniform
sampling bound and directional continuum limits. -/
theorem variance_criterion
    (S : α → Set (ι → ℝ)) (hS : ∀ n, MeasurableSet (S n))
    (finiteVolume : ∀ n, volume (S n) < ⊤)
    (A : α → (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ n θ, θ ∈ unitCell → ∀ h, h ∈ A n θ ↔ latticeCast h + θ ∈ S n)
    (p : (ι → ℤ) → ℂ) (sym : ∀ h, p (-h) = star (p h))
    (sq : Summable (weight p)) (proj : (∑' h, weight p h) = (p 0).re)
    (r : α → ℝ) (hr : ∀ n, 0 ≤ r n) (θ : α → ι → ℝ)
    (V : (ι → ℤ) → ℝ) {C : ℝ}
    (bound : ∀ n h, |crossingDefect (S n) (A n (θ n)) (r n) h| ≤ C)
    (ray : ∀ h, ∀ m : ℕ, 0 < m →
      Tendsto (fun n => r n * volumeLoss (S n) (m • h)) l (𝓝 ((m : ℝ) * V h))) :
    Tendsto (fun n => r n * (varianceTrace p (A n (θ n)) - shiftMean p (A n))) l (𝓝 0) ↔
      ∀ h, weight p h ≠ 0 → Tendsto (fun n =>
        r n * (crossings (A n (θ n)) h : ℝ)) l (𝓝 (V h)) := by
  have nn (h : ι → ℤ) : 0 ≤ weight p h := Complex.normSq_nonneg _
  have sign (h : ι → ℤ) := negative_part S (fun n => A n (θ n)) r hr h bound (ray h)
  have weighted (h : ι → ℤ) : Tendsto (fun n =>
      max (-(weight p h * crossingDefect (S n) (A n (θ n)) (r n) h)) 0) l (𝓝 0) := by
    have a := (sign h).const_mul (weight p h)
    simp only [mul_max_of_nonneg _ _ (nn h),mul_neg,mul_zero] at a
    exact a
  have dom (n : α) (h : ι → ℤ) :
      |weight p h * crossingDefect (S n) (A n (θ n)) (r n) h| ≤ weight p h * C := by
    rw [abs_mul,abs_of_nonneg (nn h)]
    exact mul_le_mul_of_nonneg_left (bound n h) (nn h)
  rw [variance_tendsto_shiftMean_iff S hS finiteVolume A sample (fun _ => p) (fun _ => sym)
    (fun _ => sq) (fun _ => proj) r θ (weight p) (fun _ => C) (fun h => weight p h * C)
    (fun _ => tendsto_const_nhds) bound (sq.mul_right C) dom weighted]
  exact forall_congr' fun h => forall_congr' fun _ =>
    crossingDefect_tendsto_zero_iff S (fun n => A n (θ n)) r h (V h)
      (by simpa using ray h 1 (by decide))

end Lattice.Amplification
