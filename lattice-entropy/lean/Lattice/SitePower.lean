module

public import Lattice.SiteMaskFinite
public import Lattice.SiteMaskLimit

@[expose] public section

noncomputable section

open scoped lp NNReal ENNReal InnerProductSpace Classical Topology

namespace Lattice.SitePower

open SiteMask Filter

variable {ι κ : Type*}

def point (x : ι) : Space ι := lp.single 2 x 1

/-- Insertion moment, defined for arbitrary (possibly infinite) sets of sites.
The zeroth power is the constant test, whose insertion contributes one. -/
def moment (M : Space ι →L[ℂ] Space ι) (A : Set ι) (x : ι) (n : ℕ) : ℂ :=
  if n = 0 then 1 else
    ∑ j ∈ Finset.range n, inner ℂ (point x)
      (((M * mask A) ^ (n - 1 - j) * (M * mask (insert x A)) ^ j * M) (point x))

theorem moment_zero (M : Space ι →L[ℂ] Space ι) (A : Set ι) (x : ι) :
    moment M A x 0 = 1 := rfl

theorem moment_pos (M : Space ι →L[ℂ] Space ι) (A : Set ι) (x : ι) {n : ℕ} (hn : n ≠ 0) :
    moment M A x n = ∑ j ∈ Finset.range n, inner ℂ (point x)
      (((M * mask A) ^ (n - 1 - j) * (M * mask (insert x A)) ^ j * M) (point x)) := by
  simp [moment, hn]

private theorem apply_limit {M : κ → Space ι →L[ℂ] Space ι} {N : Space ι →L[ℂ] Space ι}
    {u : κ → Space ι} {v : Space ι} {l : Filter κ} (hu : Tendsto u l (𝓝 v))
    (hN : ∀ w, Tendsto (fun k ↦ M k w) l (𝓝 (N w)))
    (hb : ∀ k, ‖M k‖ ≤ 1) : Tendsto (fun k ↦ M k (u k)) l (𝓝 (N v)) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  have h1 := hu (ε / 2) (by positivity)
  have h2 := Metric.tendsto_nhds.mp (hN v) (ε / 2) (by positivity)
  filter_upwards [h1, h2] with k hk hk'
  have h3 : dist (M k (u k)) (M k v) ≤ dist (u k) v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((M k).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hb k) (norm_nonneg (u k - v)))
  exact (dist_triangle _ (M k v) _).trans_lt (by linarith)

private theorem strong_mul {M N : κ → Space ι →L[ℂ] Space ι}
    {P Q : Space ι →L[ℂ] Space ι} {l : Filter κ}
    (hM : ∀ w, Tendsto (fun k ↦ M k w) l (𝓝 (P w)))
    (hN : ∀ w, Tendsto (fun k ↦ N k w) l (𝓝 (Q w)))
    (hb : ∀ k, ‖M k‖ ≤ 1) (w : Space ι) :
    Tendsto (fun k ↦ (M k * N k) w) l (𝓝 ((P * Q) w)) :=
  apply_limit (M := M) (N := P) (u := fun k ↦ N k w) (v := Q w) (hN w) hM hb

private theorem strong_pow {M : κ → Space ι →L[ℂ] Space ι}
    {P : Space ι →L[ℂ] Space ι} {l : Filter κ}
    (hM : ∀ w, Tendsto (fun k ↦ M k w) l (𝓝 (P w)))
    (hb : ∀ k, ‖M k‖ ≤ 1) (n : ℕ) (w : Space ι) :
    Tendsto (fun k ↦ (M k ^ n) w) l (𝓝 ((P ^ n) w)) := by
  induction n generalizing w with
  | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : κ ↦ w) l (𝓝 w))
  | succ n ih =>
    simp only [pow_succ']
    exact strong_mul hM ih hb w

private theorem pow_contract (M : Space ι →L[ℂ] Space ι) (hM : ‖M‖ ≤ 1) (n : ℕ) :
    ‖M ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ‖ContinuousLinearMap.id ℂ (Space ι)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul ih hM (norm_nonneg _) zero_le_one)

/-- The insertion moments are continuous under strong convergence of
uniformly contractive operators and pointwise eventual agreement of sites. -/
theorem tendsto_moment {M : κ → Space ι →L[ℂ] Space ι}
    {N : Space ι →L[ℂ] Space ι} {A : κ → Set ι} {B : Set ι} {l : Filter κ}
    (hM : ∀ w, Tendsto (fun k ↦ M k w) l (𝓝 (N w)))
    (hb : ∀ k, ‖M k‖ ≤ 1) (hA : ∀ i, ∀ᶠ k in l, i ∈ A k ↔ i ∈ B)
    (x : ι) (n : ℕ) : Tendsto (fun k ↦ moment (M k) (A k) x n) l (𝓝 (moment N B x n)) := by
  by_cases hn : n = 0
  · simpa [hn, moment_zero] using (tendsto_const_nhds : Tendsto (fun _ : κ ↦ (1 : ℂ)) l (𝓝 1))
  have hA' (i : ι) : ∀ᶠ k in l, i ∈ insert x (A k) ↔ i ∈ insert x B := by
    filter_upwards [hA i] with k hk
    simp [Set.mem_insert_iff, hk]
  have hp := strong_mul hM (tendsto_mask A B l hA) hb
  have hr := strong_mul hM (tendsto_mask (fun k ↦ insert x (A k)) (insert x B) l hA') hb
  have bp (k : κ) : ‖M k * mask (A k)‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul (hb k) (norm_mask_le (A k)) (norm_nonneg _) zero_le_one)
  have br (k : κ) : ‖M k * mask (insert x (A k))‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul (hb k) (norm_mask_le (insert x (A k))) (norm_nonneg _) zero_le_one)
  simp only [moment_pos _ _ _ hn]
  apply tendsto_finsetSum
  intro j _
  apply tendsto_const_nhds.inner
  have h := apply_limit (M := fun k ↦ (M k * mask (insert x (A k))) ^ j)
    (N := (N * mask (insert x B)) ^ j) (hM (point x)) (strong_pow hr br j)
    (fun k ↦ pow_contract _ (br k) j)
  have h' := apply_limit (M := fun k ↦ (M k * mask (A k)) ^ (n - 1 - j))
    (N := (N * mask B) ^ (n - 1 - j)) h (strong_pow hp bp (n - 1 - j))
    (fun k ↦ pow_contract _ (bp k) _)
  change Tendsto (fun k ↦ ((M k * mask (A k)) ^ (n - 1 - j))
      (((M k * mask (insert x (A k))) ^ j) (M k (point x)))) l
    (𝓝 (((N * mask B) ^ (n - 1 - j)) (((N * mask (insert x B)) ^ j) (N (point x)))))
  exact h'

end Lattice.SitePower
