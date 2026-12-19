module

public import Lattice.WarmWalkLimit
public import Lattice.WarmGainCountBase

/-! Exterior monomial excess as a sum over closed walks. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical BigOperators
open Lattice.Crystal Lattice.Symbol Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
namespace Lattice.WarmOuterMean

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}

def exteriorExcess (a : UnitAddTorus d → ℝ) (n : ℕ)
    (E : Finset (d → ℤ)) : ℝ :=
  -(∑' z : Fin n → d → ℤ, ColdMean.closedMass (coeff a) z *
    (WarmGainCount.gainCount E z (WarmWalk.blocks n):ℂ)).re

theorem gainCount_bound {ι G : Type*} [AddCommGroup G] (A : Finset G)
    (z : ι → G) (l : List (Finset ι)) :
    |WarmGainCount.gainCount A z l| ≤ (l.length+1) * (A.card:ℝ) := by
  rw [abs_of_nonneg (WarmGainCount.gainCount_nonneg _ _ _), WarmGainCount.gainCount]
  have H : (WarmGainCount.gained A z l).card ≤ (l.length+1)*A.card := by
    refine (Finset.card_le_card (Finset.sdiff_subset ..)).trans ?_
    refine (Finset.card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ v ∈ ColdLoss.offsets z l, A.card :=
        Finset.sum_le_sum fun v _ => Finset.card_image_le
      _ = (ColdLoss.offsets z l).card * A.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (ColdLoss.offsets_card _ _)
  exact_mod_cast H

theorem gain_summable (hc : Summable (fun h => ‖coeff a h‖))
    (A : Finset (d → ℤ)) (n : ℕ) :
    Summable (fun z : Fin n → d → ℤ => ColdMean.closedMass (coeff a) z *
    (WarmGainCount.gainCount A z (WarmWalk.blocks n):ℂ)) := by
  apply Summable.of_norm
  apply ((ColdMean.closedMass_summable (ι:=Fin n) hc).mul_right
    (((n:ℝ)+1)*A.card)).of_norm_bounded
  intro z
  rw [norm_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [WarmWalk.blocks_length,Nat.cast_add,Nat.cast_one] using
    (gainCount_bound A z (WarmWalk.blocks n))

theorem mean_excess_gain (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (hc : Summable (fun h => ‖coeff a h‖)) (n : ℕ)
    {L : ℝ} (p : 0<L) :
    areaInv d L * (∫ θ in unitCell, exteriorExcess a n (sites bnd L θ)) =
      -(∑' z : Fin n → d → ℤ, if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
        (areaInv d L * WarmGainCount.avgGain bnd L z (WarmWalk.blocks n):ℂ) else 0).re := by
  let q (E : Finset (d → ℤ)) := ∑' z : Fin n → d → ℤ, ColdMean.closedMass (coeff a) z *
      (WarmGainCount.gainCount E z (WarmWalk.blocks n):ℂ)
  have hi := WarmWalk.sites_integrable_complex op bnd p q
  change areaInv d L * (∫ θ in unitCell, -(q (sites bnd L θ)).re) = _
  have hre : (∫ θ in unitCell, (q (sites bnd L θ)).re) =
      (∫ θ in unitCell, q (sites bnd L θ)).re := integral_re hi
  rw [integral_neg,hre,mul_neg]
  have hscale (x : ℂ) : areaInv d L * x.re = (Complex.ofReal (areaInv d L)*x).re := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hscale]
  have h := ColdMean.integrate_mass_count op bnd p (ColdMean.closedMass (ι:=Fin n) (coeff a))
    (ColdMean.closedMass_summable hc) (fun E z => WarmGainCount.gainCount E z (WarmWalk.blocks n)) (C:=(n:ℝ)+1)
    (fun E z => by simpa only [WarmWalk.blocks_length,Nat.cast_add,Nat.cast_one] using
      gainCount_bound E z (WarmWalk.blocks n))
  change -(Complex.ofReal (areaInv d L) * (∫ θ in unitCell, q (sites bnd L θ))).re = _
  dsimp only [q]
  rw [h,← tsum_mul_left]
  congr 2
  apply tsum_congr; intro z
  unfold ColdMean.closedMass WarmGainCount.avgGain
  by_cases hz : (∑ i, z i)=0
  · rw [ite_eq_left hz,ite_eq_left hz,integral_complex_ofReal]
    ring
  · simp [hz]

#print axioms mean_excess_gain

end Lattice.WarmOuterMean
