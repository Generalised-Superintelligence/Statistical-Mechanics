module

public import Lattice.PatternSectionTube

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Metric Real
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.TubeCounting (point cellDiameter)
namespace Lattice.PatternSection

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

def chordDirection (L : ℝ) (y : d → ℤ) (k : ℕ) : EuclideanSpace ℝ d :=
  (k:ℝ) • (L⁻¹ • vec y)

omit [Fintype d] in
theorem point_step (L : ℝ) (x y : d → ℤ) (θ : d → ℝ) (i : ℕ) :
    point L (x+i • y) θ = point L x θ + (i:ℝ) • (L⁻¹ • vec y) := by
  unfold point vec
  rw [map_add,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  ext j
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype d] in
theorem point_back (L : ℝ) (x y : d → ℤ) (θ : d → ℝ) (i : ℕ) :
    point L (x-i • y) θ = point L x θ - (i:ℝ) • (L⁻¹ • vec y) := by
  unfold point vec
  rw [map_sub,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  ext j
  simp only [WithLp.ofLp_sub,WithLp.ofLp_smul,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype d] in
theorem point_step_scaled (L : ℝ) (x y : d → ℤ) (θ : d → ℝ) (i k : ℕ) (hk : 0 < k) :
    point L (x+i • y) θ =
      point L x θ + ((i:ℝ)/(k:ℝ)) • chordDirection L y k := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  simp only [point_step,chordDirection,smul_smul]
  rw [← mul_assoc,div_mul_cancel₀ _ hk']

omit [Fintype d] in
theorem point_back_scaled (L : ℝ) (x y : d → ℤ) (θ : d → ℝ) (i k : ℕ) (hk : 0 < k) :
    point L (x-i • y) θ =
      point L x θ + (-(i:ℝ)/(k:ℝ)) • chordDirection L y k := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  simp only [point_back,chordDirection,smul_smul]
  rw [← mul_assoc,div_mul_cancel₀ _ hk',neg_mul,neg_smul,sub_eq_add_neg]

def AlternatingChord (U : Set (EuclideanSpace ℝ d)) (C : ℝ) : Prop :=
  ∀ x u : EuclideanSpace ℝ d, ∀ a b c t : ℝ,
    a < b → b < c → a ∈ Icc (-1:ℝ) 1 → b ∈ Icc (-1:ℝ) 1 →
    c ∈ Icc (-1:ℝ) 1 → t ∈ Icc (-1:ℝ) 1 →
    ((x+a • u ∈ U ∧ x+b • u ∉ U ∧ x+c • u ∈ U) ∨
      (x+a • u ∉ U ∧ x+b • u ∈ U ∧ x+c • u ∉ U)) →
    ∃ z ∈ frontier U, dist (x+t • u) z ≤ C*‖u‖^2

/-- An exit with a missing preceding site or a subsequent re-entry
yields a triple of alternating memberships on a short chord. -/
theorem bad_point_near {C : ℝ} (hC : AlternatingChord (region D) C)
    (bnd : Bornology.IsBounded D) {L : ℝ} (hL : 0 < L)
    (θ : d → ℝ) (hθ : θ ∈ unitCell) (x y : d → ℤ) {k j : ℕ}
    (hk : 0 < k) (hj : j < k)
    (hi : x ∈ sites bnd L θ) (ho : x+y ∉ sites bnd L θ)
    (hbad : (∃ i : ℕ, i < k ∧ x-i • y ∉ sites bnd L θ) ∨
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x+i • y ∈ sites bnd L θ)) :
    ∃ z ∈ frontier (region D), dist (point L (x+j • y) θ) z ≤ C*‖chordDirection L y k‖^2 := by
  let p := point L x θ
  let u := chordDirection L y k
  let t := (j:ℝ)/(k:ℝ)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have jt : t ∈ Icc (-1:ℝ) 1 := by
    refine ⟨by dsimp [t]; linarith only [div_nonneg (Nat.cast_nonneg j) kp.le], ?_⟩
    exact (div_le_one kp).mpr (by exact_mod_cast hj.le)
  have sample (n : d → ℤ) : point L n θ ∈ region D ↔ n ∈ sites bnd L θ :=
    (TubeCounting.point_mem hL n θ).trans (sampled bnd L θ hθ n).symm
  have h0 : p+(0:ℝ) • u ∈ region D := by simp [p,(sample x).mpr hi]
  have h1 : p+((1:ℝ)/(k:ℝ)) • u ∉ region D := by
    intro h
    have e := point_step_scaled L x y θ 1 k hk
    simp only [one_nsmul,Nat.cast_one] at e
    exact ho ((sample (x+y)).mp (e ▸ h))
  have e := point_step_scaled L x y θ j k hk
  change point L (x+j • y) θ = p+t • u at e
  rw [e]
  rcases hbad with ⟨i,hik,hiout⟩ | ⟨i,hi1,hik,hiin⟩
  · have hip : 0 < i := by
      by_contra h
      have : i = 0 := by omega
      simp [this,hi] at hiout
    have ip : 0 < (i:ℝ) := by exact_mod_cast hip
    have hleft : p+(-(i:ℝ)/(k:ℝ)) • u ∉ region D := by
      intro h
      have e := point_back_scaled L x y θ i k hk
      exact hiout ((sample _).mp (e ▸ h))
    have ai : -(i:ℝ)/(k:ℝ) ∈ Icc (-1:ℝ) 1 := by
      refine ⟨(le_div_iff₀ kp).mpr (by nlinarith [show (i:ℝ) ≤ k by exact_mod_cast hik.le]),
        (div_le_iff₀ kp).mpr (by linarith)⟩
    have ci : (1:ℝ)/(k:ℝ) ∈ Icc (-1:ℝ) 1 :=
      ⟨by linarith only [div_nonneg zero_le_one kp.le],(div_le_one kp).mpr k1⟩
    exact hC p u _ 0 _ t (div_neg_of_neg_of_pos (neg_neg_of_pos ip) kp)
      (div_pos zero_lt_one kp) ai (by norm_num) ci jt (Or.inr ⟨hleft,h0,h1⟩)
  · have hi2 : 1 < i := by
      by_contra h
      have : i = 1 := by omega
      simp [this,ho] at hiin
    have ip : (1:ℝ) < i := by exact_mod_cast hi2
    have hright : p+((i:ℝ)/(k:ℝ)) • u ∈ region D := by
      have e := point_step_scaled L x y θ i k hk
      exact e ▸ (sample _).mpr hiin
    have bi : (1:ℝ)/(k:ℝ) ∈ Icc (-1:ℝ) 1 :=
      ⟨by linarith only [div_nonneg zero_le_one kp.le],(div_le_one kp).mpr k1⟩
    have ci : (i:ℝ)/(k:ℝ) ∈ Icc (-1:ℝ) 1 :=
      ⟨by linarith only [div_nonneg (Nat.cast_nonneg i) kp.le],
        (div_le_one kp).mpr (by exact_mod_cast hik)⟩
    exact hC p u 0 _ _ t (div_pos zero_lt_one kp) ((div_lt_div_iff_of_pos_right kp).mpr ip)
      (by norm_num) bi ci jt (Or.inl ⟨h0,h1,hright⟩)

end Lattice.PatternSection
