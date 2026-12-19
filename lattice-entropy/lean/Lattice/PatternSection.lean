module

public import Lattice.PatternSectionCount

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Continuum.Directions Continuum.SpectralBody
namespace Lattice.PatternSection

variable {d : Type*} [Fintype d]

theorem amplified_positive (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M H J L : ℝ} (model : Models (angular (region D)) σ M) (p : 1 ≤ L)
    (A : Finset (d → ℤ)) (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) A (areaInv d L) h| ≤ H)
    (h : d → ℤ) {m : ℕ} (hm : 0 < m)
    (longBound : (m:ℝ)*(areaInv d L*(crossings A h:ℝ)) ≤
      areaInv d L*(crossings A (m • h):ℝ)+J) :
    crossingDefect (L • D) A (areaInv d L) h ≤
      (H+J)/(m:ℝ)+(M/L)*((m:ℝ)+1)*‖vec h‖^2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have sb := (abs_le.mp (sampleBound (m • h))).2
  unfold crossingDefect at sb
  rw [mul_sub] at sb
  have one := (abs_le.mp (TubeAbsolute.normalized_loss_bound D op bnd σ model
    (zero_lt_one.trans_le p) h)).1
  have many := (abs_le.mp (TubeAbsolute.normalized_loss_bound D op bnd σ model
    (zero_lt_one.trans_le p) (m • h))).2
  rw [TubeCounting.direction_scale m h,Continuum.Directions.scale σ (vec h) mp.le,
    norm_smul_of_nonneg mp.le] at many
  have product := mul_le_mul_of_nonneg_left one mp.le
  rw [mul_sub] at product
  apply (mul_le_mul_iff_right₀ mp).mp
  unfold crossingDefect
  have e : (m:ℝ)*((H+J)/(m:ℝ)+(M/L)*((m:ℝ)+1)*‖vec h‖^2) =
      H+J+(M/L)*((m:ℝ)*‖vec h‖)^2+(m:ℝ)*((M/L)*‖vec h‖^2) := by
    rw [mul_comm (m:ℝ),add_mul,div_mul_cancel₀ _ mp.ne']
    ring
  rw [e]
  have lhs : (m:ℝ)*(areaInv d L*((crossings A h:ℝ)-volumeLoss (L • D) h)) =
      (m:ℝ)*(areaInv d L*(crossings A h:ℝ)) -
      (m:ℝ)*(areaInv d L*volumeLoss (L • D) h) := by ring
  rw [lhs]
  linarith only [longBound,sb,many,product]

/-- Quantitative two-sided short-displacement discrepancy using the
amplification bound, evaluated at the fourth-root scale.-/
theorem short_discrepancy_of_bound (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ]
    {M H J L : ℝ} (model : Models (angular (region D)) σ M)
    (Hpos : 0 ≤ H) (Jpos : 0 ≤ J) (p : 1 ≤ L)
    (A : Finset (d → ℤ)) (sampleBound : ∀ h : d → ℤ,
      |crossingDefect (L • D) A (areaInv d L) h| ≤ H)
    (h : d → ℤ) (short : ‖vec h‖ ≤ L^(1/4:ℝ))
    (longBound : ∀ (m : ℕ), 0 < m → ‖chordDirection L h m‖^2 ≤ 4/L →
      (m:ℝ)*(areaInv d L*(crossings A h:ℝ)) ≤
        areaInv d L*(crossings A (m • h):ℝ)+J) :
    |crossingDefect (L • D) A (areaInv d L) h| ≤ (H+J+3*M)/L^(1/4:ℝ) := by
  let t := L^(1/4:ℝ)
  have t1 : 1 ≤ t := Real.one_le_rpow p (by positivity)
  have tp := zero_lt_one.trans_le t1
  have lp := zero_lt_one.trans_le p
  have hpow : t^4 = L := by
    unfold t
    rw [← Real.rpow_natCast,← Real.rpow_mul lp.le]
    norm_num
  let m := ⌈t⌉₊
  have mt : t ≤ (m:ℝ) := Nat.le_ceil _
  have mp : 0 < (m:ℝ) := tp.trans_le mt
  have hm : 0 < m := by exact_mod_cast mp
  have m2 : (m:ℝ) ≤ 2*t := by linarith [(Nat.ceil_lt_add_one tp.le).le]
  have m3 : (m:ℝ)+1 ≤ 3*t := by linarith
  have len : ‖chordDirection L h m‖^2 ≤ 4/L := by
    unfold chordDirection
    rw [norm_smul_of_nonneg mp.le,norm_smul_of_nonneg (inv_nonneg.mpr lp.le)]
    have h : (m:ℝ)*(L⁻¹*‖vec h‖) ≤ (2*t)*(L⁻¹*t) :=
      mul_le_mul m2 (mul_le_mul_of_nonneg_left short (inv_nonneg.mpr lp.le))
        (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
    rw [← hpow]
    field_simp
    norm_num
  have hupper := amplified_positive D op bnd σ model p A sampleBound h hm (longBound m hm len)
  have hnegative := TubeAbsolute.short_negative D op bnd σ model Hpos p A sampleBound h short
  have one : (H+J)/(m:ℝ) ≤ (H+J)/t := div_le_div_of_nonneg_left (add_nonneg Hpos Jpos) tp mt
  have Mpos := model.nonneg
  have two : (M/L)*((m:ℝ)+1)*‖vec h‖^2 ≤ 3*M/t := by
    have q : (M/L)*((m:ℝ)+1)*‖vec h‖^2 ≤ (M/L)*(3*t)*t^2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left m3 (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) short _) (sq_nonneg _) (by positivity)
    refine q.trans_eq ?_
    rw [← hpow]
    field_simp
  apply abs_le.mpr
  constructor
  · have hnum : H+3*M ≤ H+J+3*M := by linarith
    have hneg := hnegative.trans (div_le_div_of_nonneg_right hnum tp.le)
    linarith
  · exact hupper.trans ((add_le_add one two).trans_eq (by rw [← add_div]))

/-- The short-direction normalized exit discrepancy is uniformly
O(L^(-1/4)) for a smooth bounded open sample whose line sections
contain at most N convex intervals. -/
theorem uniform_short_discrepancy [Nonempty d] (D : Set (d → ℝ))
    (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D))
    {N : ℕ} (hN : SectionBound D N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ h : d → ℤ,
      ‖vec h‖ ≤ L^(1/4:ℝ) →
        |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤ C/L^(1/4:ℝ) := by
  obtain ⟨H,hH⟩ := TubeCounting.smooth_bound D op bnd smooth
  obtain ⟨J,Jpos,hJ⟩ := uniform_amplification hN bnd smooth
  obtain ⟨σ,hσ,M,model⟩ := TubeExpansion.smooth_model op bnd smooth
  let := hσ
  let H' := max H 0
  have Hpos : 0 ≤ H' := le_max_right _ _
  have Mpos := model.nonneg
  refine ⟨H'+J+3*M,by positivity,fun L p θ hθ h hs => ?_⟩
  exact short_discrepancy_of_bound D op bnd σ model Hpos Jpos p (sites bnd L θ)
    (fun h => (hH L p θ hθ h).trans (le_max_left _ _)) h hs (hJ L p θ hθ h)

end Lattice.PatternSection
