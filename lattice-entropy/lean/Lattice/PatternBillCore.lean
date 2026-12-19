module

public import Lattice.PatternCompare
public import Lattice.PatternCube
public import Lattice.TubeAbsolute

/-!
# Quantitative estimates for the loss of sorted lattice patterns
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Classical BigOperators Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Continuum.Directions Continuum.SpectralBody Continuum.Cosine Continuum.Dilation
namespace Lattice.PatternBill

variable {d : Type*} [Fintype d]
variable {D : Set (d → ℝ)} {ν : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure ν]
variable {M H L : ℝ}

omit [IsFiniteMeasure ν] in
theorem continuum_linear (op : IsOpen D) (bd : Bornology.IsBounded D)
    (model : Models (angular (region D)) ν M) (hL : 0 < L) (e : d → ℤ) :
    areaInv d L * volumeLoss (L • D) e ≤ M*‖vec e‖ := by
  have eq : areaInv d L * volumeLoss (L • D) e = L * loss volume (region D) (L⁻¹ • vec e) := by
    rw [areaInv,div_mul_eq_mul_div,mul_div_assoc,normalized_loss D hL e]
    congr 1
    symm
    exact Atoms.losses op.measurableSet (L⁻¹ • vec e)
  have hf : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bd.measure_lt_top
  have hs := model.shift 0 (L⁻¹ • vec e)
  rw [zero_add,Continuum.Cosine.zero,sub_zero,norm_smul_of_nonneg (inv_nonneg.mpr hL.le)] at hs
  rw [eq,← deficit_eq (Atoms.opened op).measurableSet hf]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hL.le).trans_eq ?_
  field_simp

omit [IsFiniteMeasure ν] in
theorem crossing_linear (op : IsOpen D) (bd : Bornology.IsBounded D)
    (model : Models (angular (region D)) ν M) (hL : 0 < L) (A : Finset (d → ℤ))
    (sampleBound : ∀ e, |crossingDefect (L • D) A (areaInv d L) e| ≤ H) (e : d → ℤ) :
    areaInv d L * (crossings A e:ℝ) ≤ H+M*‖vec e‖ := by
  have h := (abs_le.mp (sampleBound e)).2
  unfold crossingDefect at h
  rw [mul_sub] at h
  linarith [continuum_linear op bd model hL e]

theorem amplified_difference (op : IsOpen D) (bd : Bornology.IsBounded D)
    (model : Models (angular (region D)) ν M) (hL : 0 < L) (A : Finset (d → ℤ))
    (sampleBound : ∀ e, |crossingDefect (L • D) A (areaInv d L) e| ≤ H)
    (y : d → ℤ) (k : ℕ) (hk : 1 ≤ k) :
    areaInv d L*(crossings A y:ℝ)-areaInv d L*(crossings A (k • y):ℝ)/(k:ℝ) ≤
      crossingDefect (L • D) A (areaInv d L) y+H/(k:ℝ)+(M/L)*((k:ℝ)+1)*‖vec y‖^2 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hsmall := (abs_le.mp (TubeAbsolute.normalized_loss_bound D op bd ν model hL y)).2
  have hlarge := (abs_le.mp (TubeAbsolute.normalized_loss_bound D op bd ν model hL (k • y))).1
  rw [TubeCounting.direction_scale k y,Continuum.Directions.scale ν (vec y) hk'.le,
    norm_smul_of_nonneg hk'.le] at hlarge
  have hs := (abs_le.mp (sampleBound (k • y))).1
  unfold crossingDefect at hs
  rw [mul_sub] at hs
  have hc : width ν (vec y)-H/(k:ℝ)-(M/L)*(k:ℝ)*‖vec y‖^2 ≤
      areaInv d L*(crossings A (k • y):ℝ)/(k:ℝ) := by
    apply (le_div_iff₀ hk').mpr
    have he : (width ν (vec y)-H/(k:ℝ)-(M/L)*(k:ℝ)*‖vec y‖^2)*(k:ℝ) =
      (k:ℝ)*width ν (vec y)-H-(M/L)*((k:ℝ)*‖vec y‖)^2 := by
      field_simp [hk'.ne']
    rw [he]
    linarith only [hlarge,hs]
  unfold crossingDefect
  rw [mul_sub]
  have he : (M/L)*((k:ℝ)+1)*‖vec y‖^2 = (M/L)*(k:ℝ)*‖vec y‖^2+(M/L)*‖vec y‖^2 := by ring
  rw [he]
  linarith only [hsmall,hc]

theorem bill_bound (op : IsOpen D) (bd : Bornology.IsBounded D)
    (model : Models (angular (region D)) ν M) (hL : 0 < L) (W A : Finset (d → ℤ))
    (hW : W.Nonempty) (sampleBound : ∀ e, |crossingDefect (L • D) A (areaInv d L) e| ≤ H)
    {R : ℝ} (radius : ∀ e ∈ W, ‖vec e‖ ≤ R) (y : d → ℤ) (k : ℕ) (hk : 1 ≤ k) :
    areaInv d L * PatternCompare.bill W A y/(W.card:ℝ) ≤
      2*crossingDefect (L • D) A (areaInv d L) y + 2*H/(k:ℝ) +
        2*(M/L)*((k:ℝ)+1)*‖vec y‖^2 + 4*(H+M*R)/(k:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hW' : 0 < (W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hW
  have hA : 0 ≤ areaInv d L := by unfold areaInv; positivity
  have hn : 0 ≤ M := model.nonneg
  have hs : (∑ e ∈ W, areaInv d L * (crossings A e:ℝ)) ≤ W.card*(H+M*R) := by
    calc
      _ ≤ ∑ e ∈ W, (H+M*R) := Finset.sum_le_sum fun e he =>
        (crossing_linear op bd model hL A sampleBound e).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (radius e he) hn))
      _ = _ := by simp; ring
  have h := mul_le_mul_of_nonneg_left (PatternLoss.loss_bound W A y k hk) (div_nonneg hA hW'.le)
  have h1 : areaInv d L * PatternCompare.bill W A y/(W.card:ℝ) ≤
      2*(areaInv d L * (crossings A y:ℝ)-areaInv d L * (crossings A (k • y):ℝ)/(k:ℝ)) +
      4*(∑ e ∈ W, areaInv d L * (crossings A e:ℝ))/((W.card:ℝ)*(k:ℝ)) := by
    unfold PatternCompare.bill
    rw [← Finset.mul_sum]
    convert h using 1
    · field_simp [hk'.ne',hW'.ne']
    · field_simp [hk'.ne',hW'.ne']; ring
  have h2 := amplified_difference op bd model hL A sampleBound y k hk
  have h3 : 4*(∑ e ∈ W, areaInv d L * (crossings A e:ℝ))/((W.card:ℝ)*(k:ℝ)) ≤ 4*(H+M*R)/(k:ℝ) := by
    calc
      _ ≤ 4*((W.card:ℝ)*(H+M*R))/((W.card:ℝ)*(k:ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
      _ = _ := by field_simp [hk'.ne',hW'.ne']
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)) h3).trans_eq ?_)
  ring

end Lattice.PatternBill
