module

public import Lattice.PatternBillCore

/-!
# Uniform pattern-loss estimate at the intermediate pooling scale
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Classical BigOperators Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Continuum.Directions Continuum.SpectralBody
namespace Lattice.PatternBill

def poolBox (d : Type*) [Fintype d] (L : ℝ) : Finset (d → ℤ) :=
  FejerSymbol.box d ⌊L^(1/4:ℝ)⌋₊

variable {d : Type*} [Fintype d]

theorem pool_nonempty (L : ℝ) : (poolBox d L).Nonempty := FejerSymbol.box_nonempty _

theorem pool_radius {L : ℝ} (hL : 1 ≤ L) {e : d → ℤ} (he : e ∈ poolBox d L) :
    ‖vec e‖ ≤ (Fintype.card d:ℝ)*L^(1/4:ℝ) := by
  have hn : (⌊L^(1/4:ℝ)⌋₊:ℝ) ≤ L^(1/4:ℝ) := Nat.floor_le (rpow_nonneg (zero_le_one.trans hL) _)
  exact (PatternCube.box_norm_bound he).trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))

theorem uniform (D : Set (d → ℝ)) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ν : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure ν] {M H : ℝ}
    (model : Models (angular (region D)) ν M)
    (hH : ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ y,
      |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ θ ∈ unitCell, ∀ y : d → ℤ,
      areaInv d L * PatternCompare.bill (poolBox d L) (sites bd L θ) y/((poolBox d L).card:ℝ) ≤
        2*crossingDefect (L • D) (sites bd L θ) (areaInv d L) y + C*(1+‖vec y‖)^2/L^(1/4:ℝ) := by
  have hz : (0:d→ℝ) ∈ unitCell := by intro i _; simp
  have Hpos : 0 ≤ H := (abs_nonneg _).trans (hH 1 le_rfl 0 hz 0)
  have Mpos : 0 ≤ M := model.nonneg
  let C := 12*H+8*M*(Fintype.card d:ℝ)+4*M
  have Cpos : 0 ≤ C := by unfold C; positivity
  refine ⟨C,Cpos,?_⟩
  intro L hL θ hθ y
  let r := L^(1/4:ℝ)
  let k := ⌊L^(1/2:ℝ)⌋₊
  have Lpos : 0 < L := zero_lt_one.trans_le hL
  have r1 : 1 ≤ r := one_le_rpow hL (by norm_num)
  have rpos : 0 < r := zero_lt_one.trans_le r1
  have rpow : r^4 = L := by
    unfold r
    rw [← Real.rpow_natCast,← Real.rpow_mul Lpos.le]
    norm_num
  have rtwo : r^2 = L^(1/2:ℝ) := by
    unfold r
    rw [← Real.rpow_natCast,← Real.rpow_mul Lpos.le]
    norm_num
  have rle : r ≤ r^2 := by nlinarith
  have rsq1 : 1 ≤ r^2 := r1.trans rle
  have hk : 1 ≤ k := (Nat.one_le_floor_iff _).mpr (one_le_rpow hL (by norm_num))
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have kpos : 0 < (k:ℝ) := zero_lt_one.trans_le hk1
  have klo : r^2 ≤ 2*(k:ℝ) := by
    rw [rtwo]
    have h := Nat.lt_floor_add_one (L^(1/2:ℝ))
    change L^(1/2:ℝ) < (k:ℝ)+1 at h
    linarith
  have khi : (k:ℝ)+1 ≤ 2*r^2 := by
    have h := Nat.floor_le (rpow_nonneg Lpos.le (1/2:ℝ))
    change (k:ℝ) ≤ L^(1/2:ℝ) at h
    rw [← rtwo] at h
    linarith
  have h1 : 2*H/(k:ℝ) ≤ 4*H/r := by
    apply (div_le_div_iff₀ kpos rpos).mpr
    have h := mul_le_mul_of_nonneg_left (rle.trans klo) (show 0 ≤ 2*H by positivity)
    linarith only [h]
  let v := ‖vec y‖
  have vpos : 0 ≤ v := norm_nonneg _
  have h2 : 2*(M/L)*((k:ℝ)+1)*v^2 ≤ 4*M*v^2/r := by
    calc
      _ ≤ 2*(M/L)*(2*r^2)*v^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left khi (by positivity)) (sq_nonneg _)
      _ = (4*M*v^2)/r^2 := by rw [← rpow]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) rpos rle
  have h3 : 4*(H+M*((Fintype.card d:ℝ)*r))/(k:ℝ) ≤ (8*H+8*M*(Fintype.card d:ℝ))/r := by
    apply (div_le_div_iff₀ kpos rpos).mpr
    have h : H+M*((Fintype.card d:ℝ)*r) ≤ (H+M*(Fintype.card d:ℝ))*r := by
      nlinarith [mul_le_mul_of_nonneg_left r1 Hpos]
    calc
      _ ≤ 4*((H+M*(Fintype.card d:ℝ))*r)*r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by norm_num)) rpos.le
      _ = (4*(H+M*(Fintype.card d:ℝ)))*r^2 := by ring
      _ ≤ (4*(H+M*(Fintype.card d:ℝ)))*(2*(k:ℝ)) := mul_le_mul_of_nonneg_left klo (by positivity)
      _ = _ := by ring
  have h4 : 12*H+8*M*(Fintype.card d:ℝ)+4*M*v^2 ≤ C*(1+v)^2 := by
    have hv1 : 1 ≤ (1+v)^2 := by nlinarith [sq_nonneg v]
    have hvs : v^2 ≤ (1+v)^2 := by nlinarith
    calc
      _ ≤ (12*H+8*M*(Fintype.card d:ℝ))*(1+v)^2+4*M*(1+v)^2 :=
        add_le_add (le_mul_of_one_le_right (by positivity) hv1) (mul_le_mul_of_nonneg_left hvs (by positivity))
      _ = _ := by unfold C; ring
  have h := bill_bound op bd model Lpos (poolBox d L) (sites bd L θ) (pool_nonempty L)
    (hH L hL θ hθ) (fun _ he => pool_radius hL he) y k hk
  change _ ≤ 2*crossingDefect (L • D) (sites bd L θ) (areaInv d L) y + C*(1+v)^2/r
  refine h.trans ?_
  change 2*crossingDefect (L • D) (sites bd L θ) (areaInv d L) y+2*H/(k:ℝ)+
    2*(M/L)*((k:ℝ)+1)*v^2+4*(H+M*((Fintype.card d:ℝ)*r))/(k:ℝ) ≤ _
  calc
    _ ≤ 2*crossingDefect (L • D) (sites bd L θ) (areaInv d L) y +
      4*H/r+4*M*v^2/r+(8*H+8*M*(Fintype.card d:ℝ))/r :=
      add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3
    _ = 2*crossingDefect (L • D) (sites bd L θ) (areaInv d L) y +
      (12*H+8*M*(Fintype.card d:ℝ)+4*M*v^2)/r := by ring
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right h4 rpos.le)

#print axioms uniform

end Lattice.PatternBill
