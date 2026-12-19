module

public import Lattice.ColdOscillationBlocks

/-!
# Area-normalized summability and first-order grid oscillation
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ColdRank
namespace Lattice.ColdOscillation

variable {d : Type*} [Fintype d] {r : ℝ} {U : Set (d → ℝ)}

private theorem scale_factor (L n : ℝ) (p : 0 < L) (q : 0 < n) :
    areaInv d L*(n^Fintype.card d)⁻¹ = areaInv d (n*L)/n := by
  unfold areaInv
  rw [mul_pow]
  field_simp

theorem uniform (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded U)
    (smooth : Continuum.GraphWindow.Smooth (Lattice.Atoms.region U)) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ V : (d → ℤ) → Finset (d → ℤ),
      (∀ h, areaInv d L*((V h).card:ℝ) ≤ C*(2+‖latticeCast h‖)) →
      ∀ N : ℕ, 0 < N → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
        areaInv d L*((N:ℝ)^Fintype.card d)⁻¹ *
          (∑ a : d → Fin N, ∑' z : Index V, diffEntry b p bnd L V a θ φ z) ≤ M/N := by
  obtain ⟨w,env,bounds,lip⟩ := ColdDecay.uniform b p (q:=1) zero_lt_one
  obtain ⟨B,hB,active⟩ := ActiveTube.common_exact U bnd smooth
  let K := 2*C*ActiveTube.reach d+B
  have k0 : 0 ≤ K := by unfold K; positivity [ActiveTube.reach_pos d]
  refine ⟨K*price w 1,mul_nonneg k0 (price_nn env),?_⟩
  intro L hL V card N hN θ hθ φ hφ
  have pL := zero_lt_one.trans_le hL
  have pN : 0 < (N:ℝ) := by exact_mod_cast hN
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
  have pNL : 1 ≤ (N:ℝ)*L := one_le_mul_of_one_le_of_one_le n1 hL
  have parea : 0 < areaInv d L := by unfold areaInv; positivity
  obtain ⟨W,_,wbound,_,_,_,wa⟩ := active ((N:ℝ)*L) pNL
  have wactive (m : d → ℤ) : ActiveTube.unstable (((N:ℝ)*L) • U) m → m ∈ W :=
    (wa m).mpr
  let n := (N:ℝ)^Fintype.card d
  have np : 0 < n := pow_pos pN _
  let s := areaInv d L*n⁻¹
  have sn : 0 ≤ s := mul_nonneg parea.le (inv_nonneg.mpr np.le)
  let δ := ActiveTube.reach d/(N:ℝ)
  have dn : 0 ≤ δ := by unfold δ; positivity [ActiveTube.reach_pos d]
  have E (h : d → ℤ) : ((V h).card:ℝ) ≤ (C/areaInv d L)*(2+‖latticeCast h‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ parea,mul_comm]
    exact card h
  obtain ⟨ws,_⟩ := summable_blocks env E
  simp only [Real.rpow_one] at ws
  let F := fun (a : d → Fin N) (z : Index V) => diffEntry b p bnd L V a θ φ z
  have Fbound (a : d → Fin N) (z : Index V) : F a z ≤ 2*(w z.1.1*w z.1.2) := by
    have h := ColdSurface.entry_bound b p bnd L V (bounds _ (ColdGrid.offset_mem hN a hθ)) z
    have j := ColdSurface.entry_bound b p bnd L V (bounds _ (ColdGrid.offset_mem hN a hφ)) z
    exact (norm_sub_le _ _).trans ((add_le_add h j).trans_eq (by ring))
  have Fs (a : d → Fin N) : Summable (F a) :=
    (ws.mul_left 2).of_nonneg_of_le (fun z => norm_nonneg _) (Fbound a)
  have totalS : Summable (fun z : Index V => ∑ a : d → Fin N, F a z) := by
    refine (ws.mul_left (2*n)).of_nonneg_of_le
      (fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) ?_
    intro z
    calc
      _ ≤ ∑ _a : d → Fin N, 2*(w z.1.1*w z.1.2) :=
        Finset.sum_le_sum (fun a _ => Fbound a z)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,ColdGrid.cardinal,nsmul_eq_mul,Nat.cast_pow]
        unfold n
        ring
  have fiberS := ((summable_sigma_of_nonneg
    (fun z : Index V => Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mp totalS).2
  have scaledS := fiberS.mul_left s
  have wp : Summable (fun hk : (d → ℤ) × (d → ℤ) =>
      (K/N)*((2+‖latticeCast hk.1‖)*w hk.1*w hk.2)) := by
    simpa only [Real.rpow_one] using (summable_price env).mul_left (K/N)
  change s*(∑ a : d → Fin N, ∑' z : Index V, F a z) ≤ _
  rw [← Summable.tsum_finsetSum (fun a _ => Fs a),totalS.tsum_sigma,← tsum_mul_left]
  refine (scaledS.tsum_le_tsum ?_ wp).trans_eq ?_
  · intro hk
    obtain ⟨h,k⟩ := hk
    have H := pair_sum_bound b p bnd L V hN hθ hφ env.1 bounds lip W wactive h k
    rw [tsum_fintype]
    refine (mul_le_mul_of_nonneg_left H sn).trans ?_
    change s*((n*((V h).card:ℝ)*(2*δ)+(W.card:ℝ))*w h*w k) ≤ _
    have H₁ : s*(n*((V h).card:ℝ)*(2*δ)) ≤ C*(2+‖latticeCast h‖)*(2*δ) := by
      have e : s*(n*((V h).card:ℝ)*(2*δ)) = (areaInv d L*((V h).card:ℝ))*(2*δ) := by
        unfold s
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (card h) (by positivity)
    have H₂ : s*(W.card:ℝ) ≤ B/N := by
      unfold s n
      rw [scale_factor L N pL pN,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right wbound pN.le
    have H₃ : s*(n*((V h).card:ℝ)*(2*δ)+(W.card:ℝ)) ≤ (K/N)*(2+‖latticeCast h‖) := by
      rw [mul_add]
      refine (add_le_add H₁ H₂).trans ?_
      have v := mul_le_mul_of_nonneg_left
        (show 1 ≤ 2+‖latticeCast h‖ by linarith [norm_nonneg (latticeCast h)])
        (div_nonneg hB pN.le)
      unfold K δ
      rw [add_div,add_mul]
      calc
        _ = (2*C*ActiveTube.reach d/(N:ℝ))*(2+‖latticeCast h‖)+B/N := by ring
        _ ≤ _ := add_le_add le_rfl (by simpa only [mul_one] using v)
    calc
      _ = (s*(n*((V h).card:ℝ)*(2*δ)+(W.card:ℝ)))*w h*w k := by ring
      _ ≤ ((K/N)*(2+‖latticeCast h‖))*w h*w k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H₃ (env.1 h)) (env.1 k)
      _ = _ := by ring
  rw [tsum_mul_left,price]
  simp only [Real.rpow_one]
  ring

theorem uniform_cover (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded U)
    (smooth : Continuum.GraphWindow.Smooth (Lattice.Atoms.region U)) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ V : (d → ℤ) → Finset (d → ℤ), ColdSurface.Cover bnd L V C →
      ∀ N : ℕ, 0 < N → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
        areaInv d L*((N:ℝ)^Fintype.card d)⁻¹ *
          (∑ a : d → Fin N, ∑' z : Index V,
            ‖ColdSurface.entry b p bnd L V (ColdGrid.offset a θ) z-
              ColdSurface.entry b p bnd L V (ColdGrid.offset a φ) z‖) ≤ M/N := by
  obtain ⟨M,m,g⟩ := uniform b p bnd smooth C hC
  refine ⟨M,m,?_⟩
  intro L hL V cover N hN θ hθ φ hφ
  have pL := zero_lt_one.trans_le hL
  have a : 0 < areaInv d L := by unfold areaInv; positivity
  have K (h : d → ℤ) : areaInv d L*((V h).card:ℝ) ≤ C*(2+‖latticeCast h‖) := by
    have j := cover.small h
    rwa [div_mul_eq_mul_div,le_div_iff₀ a,mul_comm] at j
  exact g L hL V K N hN θ hθ φ hφ

end Lattice.ColdOscillation
