module

public import Lattice.PatternSectionGeometry
public import Lattice.PatternExits
public import Lattice.PatternChord

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Metric Real
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.TubeCounting (point cellDiameter)
open Lattice.PatternExits
namespace Lattice.PatternSection

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

omit [Fintype d] in
theorem nsmul_inj {y : d → ℤ} (hy : y ≠ 0) :
    Function.Injective (fun i : ℕ => i • y) := by
  have h : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨j,hj⟩ := h
  intro m n hm
  have e : (m:ℤ)*y j = (n:ℤ)*y j := by
    have e := congrFun hm j
    simpa only [Pi.smul_apply,nsmul_eq_mul] using e
  exact_mod_cast mul_right_cancel₀ hj e

theorem spread_card {N : ℕ} (hN : SectionBound D N)
    (bnd : Bornology.IsBounded D) {L : ℝ} (hL : 0 < L) (θ : d → ℝ) (hθ : θ ∈ unitCell)
    (y : d → ℤ) (hy : y ≠ 0) (k : ℕ) :
    k*(bad (sites bnd L θ) y k).card ≤ N*(spread (sites bnd L θ) y k).card := by
  apply spread_count_starts _ _ _ _ (nsmul_inj hy)
  intro p
  apply exit_multiplicity hN bnd hL θ hθ p y
  · intro x hx
    exact (mem_bad.mp (Finset.mem_filter.mp hx).1).1
  · intro x hx
    obtain ⟨j,_,hj⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨j,hj⟩

/-- Finite line sections pay for all overcounted short exits through a
single spread lying in the thin boundary tube. -/
theorem uniform_amplification {N : ℕ} (hN : SectionBound D N)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (L : ℝ), 1 ≤ L → ∀ θ ∈ unitCell, ∀ (y : d → ℤ) (k : ℕ),
      0 < k → ‖chordDirection L y k‖^2 ≤ 4/L →
      (k:ℝ)*(areaInv d L*(crossings (sites bnd L θ) y:ℝ)) ≤
        areaInv d L*(crossings (sites bnd L θ) (k • y):ℝ)+J := by
  obtain ⟨C,hC,hgeo⟩ := PatternChord.uniform_alternating (Atoms.bounded bnd) smooth
  have hG : AlternatingChord (region D) C := hgeo
  obtain ⟨B,hB,hcount⟩ := cardinal_near_frontier D bnd smooth (B := 4*C) (by positivity)
  refine ⟨(N:ℝ)*B,by positivity,fun L hL θ hθ y k hk hlen => ?_⟩
  have pos := zero_lt_one.trans_le hL
  have harea : 0 ≤ areaInv d L := by unfold areaInv; positivity
  by_cases hy : y = 0
  · subst y
    have hz : crossings (sites bnd L θ) 0 = 0 := by
      unfold crossings
      rw [show (sites bnd L θ).filter (fun x => x+0 ∉ sites bnd L θ) = ∅ by ext; simp]
      rfl
    rw [nsmul_zero,hz]
    simpa using (mul_nonneg (Nat.cast_nonneg N) hB)
  · let A := sites bnd L θ
    have hspread : areaInv d L*((spread A y k).card:ℝ) ≤ B := by
      apply hcount L hL θ hθ (spread A y k)
      intro n hn
      obtain ⟨x,hx,j,hj,rfl⟩ := mem_spread.mp hn
      have hb := mem_bad.mp hx
      obtain ⟨z,hz,hd⟩ := bad_point_near hG bnd pos θ hθ x y hk hj hb.1.1 hb.1.2 hb.2
      refine ⟨z,hz,hd.trans ?_⟩
      calc
        _ ≤ C*(4/L) := mul_le_mul_of_nonneg_left hlen hC
        _ = _ := by ring
    have hcountNat := spread_card hN bnd pos θ hθ y hy k
    have hcounts := (exits_bound A y k).trans (Nat.add_le_add_left hcountNat _)
    have hreal : (k:ℝ)*(crossings A y:ℝ) ≤ (crossings A (k • y):ℝ) +
        (N:ℝ)*((spread A y k).card:ℝ) := by exact_mod_cast hcounts
    have e := mul_le_mul_of_nonneg_left hreal harea
    have hB' := mul_le_mul_of_nonneg_left hspread (Nat.cast_nonneg N)
    change (k:ℝ)*(areaInv d L*(crossings A y:ℝ)) ≤ _
    nlinarith [e,hB']

end Lattice.PatternSection
