module

public import Lattice.ColdOscillationJump

/-!
# Summing the smooth and discontinuous parts of one coefficient block
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.ConvexSample
open Lattice.ColdRank
namespace Lattice.ColdOscillation

variable {d : Type*} [Fintype d] {N : ℕ} {r : ℝ} {U : Set (d → ℝ)}

def diffEntry (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded U)
    (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ)) (a : d → Fin N)
    (θ φ : d → ℝ) (z : Index V) : ℝ :=
  ‖ColdSurface.entry b p bnd L V (ColdGrid.offset a θ) z -
    ColdSurface.entry b p bnd L V (ColdGrid.offset a φ) z‖

theorem jump_sum (A B F : Finset (d → ℤ)) (w : ℝ) :
    (∑ m : F, if ¬ (m.val ∈ A ↔ m.val ∈ B) then w else 0) =
      ((jumpSites A B F).card:ℝ)*w := by
  rw [jumpSites,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem row_bound (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded U)
    (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ)) (hN : 0 < N)
    {θ φ : d → ℝ} (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell)
    {w : (d → ℤ) → ℝ} (wn : ∀ h, 0 ≤ w h)
    (bounds : ∀ t ∈ unitCell, ∀ h, ‖ColdDecay.c b p t h‖ ≤ w h)
    (lip : ∀ t ∈ unitCell, ∀ u ∈ unitCell, ∀ h,
      ‖ColdDecay.c b p t h-ColdDecay.c b p u h‖ ≤
        w h*‖(WithLp.toLp 2 (t-u) : EuclideanSpace ℝ d)‖)
    (a : d → Fin N) (h k : d → ℤ) :
    (∑ m : V h, diffEntry b p bnd L V a θ φ ⟨(h,k),m⟩) ≤
      (((V h).card:ℝ)*(2*(ActiveTube.reach d/(N:ℝ))) +
        ((jumpSites (sites bnd L (ColdGrid.offset a θ))
          (sites bnd L (ColdGrid.offset a φ)) (V h)).card:ℝ))*w h*w k := by
  let t := ColdGrid.offset a θ
  let u := ColdGrid.offset a φ
  let δ := ActiveTube.reach d/(N:ℝ)
  have ht := ColdGrid.offset_mem hN a hθ
  have hu := ColdGrid.offset_mem hN a hφ
  have j : 0 ≤ δ := by unfold δ; positivity [ActiveTube.reach_pos d]
  have g (m : d → ℤ) : ‖ColdDecay.c b p t m-ColdDecay.c b p u m‖ ≤ w m*δ :=
    (lip t ht u hu m).trans (mul_le_mul_of_nonneg_left (grid_distance hN a hθ hφ) (wn m))
  calc
    _ ≤ ∑ m : V h, (2*δ*w h*w k +
        (if ¬ (m.val ∈ sites bnd L t ↔ m.val ∈ sites bnd L u) then w h*w k else 0)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact entry_difference b p bnd L V wn j (bounds t ht) (bounds u hu) g ⟨(h,k),m⟩
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        jump_sum]
      ring

theorem pair_sum_bound (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded U)
    (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ)) (hN : 0 < N)
    {θ φ : d → ℝ} (hθ : θ ∈ unitCell) (hφ : φ ∈ unitCell)
    {w : (d → ℤ) → ℝ} (wn : ∀ h, 0 ≤ w h)
    (bounds : ∀ t ∈ unitCell, ∀ h, ‖ColdDecay.c b p t h‖ ≤ w h)
    (lip : ∀ t ∈ unitCell, ∀ u ∈ unitCell, ∀ h,
      ‖ColdDecay.c b p t h-ColdDecay.c b p u h‖ ≤
        w h*‖(WithLp.toLp 2 (t-u) : EuclideanSpace ℝ d)‖)
    (W : Finset (d → ℤ)) (active : ∀ m, ActiveTube.unstable (((N:ℝ)*L) • U) m → m ∈ W)
    (h k : d → ℤ) :
    (∑ m : V h, ∑ a : d → Fin N, diffEntry b p bnd L V a θ φ ⟨(h,k),m⟩) ≤
      ((N:ℝ)^Fintype.card d*((V h).card:ℝ)*(2*(ActiveTube.reach d/(N:ℝ))) +
        (W.card:ℝ))*w h*w k := by
  let δ := ActiveTube.reach d/(N:ℝ)
  let J := fun a : d → Fin N => jumpSites (sites bnd L (ColdGrid.offset a θ))
    (sites bnd L (ColdGrid.offset a φ)) (V h)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun a _ => row_bound b p bnd L V hN hθ hφ wn bounds lip a h k)).trans ?_
  change (∑ a : d → Fin N, (((V h).card:ℝ)*(2*δ)+(J a).card)*w h*w k) ≤ _
  rw [← Finset.sum_mul,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,ColdGrid.cardinal,nsmul_eq_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (wn k)
  apply mul_le_mul_of_nonneg_right _ (wn h)
  rw [← mul_assoc]
  exact add_le_add le_rfl (jump_count bnd L hN hθ hφ (V h) W active)

end Lattice.ColdOscillation
