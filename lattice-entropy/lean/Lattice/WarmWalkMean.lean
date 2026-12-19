module

public import Lattice.WarmWalkGeometry
public import Lattice.ColdLoss

/-!
# Exact bulk subtraction and averaging of monomial walks

The closed-walk mass is the zeroth Fourier coefficient of the symbol
power. Removing the bulk contribution therefore leaves exactly the
sum of lost origins for each closed walk.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical BigOperators
open Lattice.Crystal Lattice.Symbol Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
open Continuum.BlockRotation
namespace Lattice.WarmWalk

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem retained_term {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (c : G → ℂ) (A : Finset G) (z : ι → G) (l : List (Finset ι))
    (hl : l ∈ partitions (Finset.univ : Finset ι)) :
    (if (∑ i,z i)=0 then ColdWalk.traceTerm c A l z else 0) =
      ColdMean.closedMass c z * ((ColdLoss.retained A z l).card:ℂ) := by
  unfold ColdMean.closedMass
  by_cases h : (∑ i, z i)=0
  · rw [ite_eq_left h,ite_eq_left h,ColdWalk.traceTerm,ColdWalk.count,← ColdLoss.retained_path A z _ hl h]
  · rw [ite_eq_right h,ite_eq_right h,zero_mul]

theorem trace_product_retained {G ι : Type*} [AddCommGroup G] [Fintype ι]
    {c : G → ℂ} (hc : Summable (fun h => ‖c h‖))
    (A : Finset G) (l : List (Finset ι)) (hl : l ∈ partitions (Finset.univ : Finset ι)) :
    Matrix.trace (ColdWalk.matrixProduct c A l) =
      ∑' z : ι → G, ColdMean.closedMass c z * ((ColdLoss.retained A z l).card:ℂ) := by
  rw [ColdWalk.trace_expansion_closed hc A l hl]
  exact tsum_congr (fun z => retained_term c A z l hl)

theorem trace_retained (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (A : Finset (d → ℤ)) (n : ℕ) :
    Matrix.trace ((compression (coeff a) A)^n) =
      ∑' z : Fin n → d → ℤ, ColdMean.closedMass (coeff a) z * ((ColdLoss.retained A z (blocks n)).card:ℂ) := by
  have hp : @partitions (Fin n) (Classical.decEq _) Finset.univ =
      @partitions (Fin n) (instDecidableEqFin n) Finset.univ :=
    congrArg (fun e => @partitions (Fin n) e Finset.univ) (Subsingleton.elim _ _)
  have hl : blocks n ∈ @partitions (Fin n) (Classical.decEq _) Finset.univ := by
    rw [hp]
    exact blocks_partition n
  calc
    _ = Matrix.trace (ColdWalk.matrixProduct (coeff a) A (blocks n)) := congrArg Matrix.trace (matrixProduct_blocks ha hc A n).symm
    _ = _ := trace_product_retained (ι := Fin n) (G := d → ℤ) hc A (blocks n) hl

theorem summable_retained (hc : Summable (fun h => ‖coeff a h‖)) (A : Finset (d → ℤ)) (n : ℕ) :
    Summable (fun z : Fin n → d → ℤ => ColdMean.closedMass (coeff a) z * ((ColdLoss.retained A z (blocks n)).card:ℂ)) := by
  apply Summable.of_norm
  refine ((ColdMean.closedMass_summable (ι:=Fin n) hc).mul_right (A.card:ℝ)).of_norm_bounded ?_
  intro z
  rw [norm_norm,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hn := ColdLoss.lossCount_nonneg A z (blocks n)
  exact sub_nonneg.mp hn

def complexExcess (a : UnitAddTorus d → ℝ) (n : ℕ) (A : Finset (d → ℤ)) : ℂ :=
  Matrix.trace ((compression (coeff a) A)^n) - (A.card:ℂ)*Complex.ofReal (∫ t, a t^n)

theorem complex_excess_loss (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (A : Finset (d → ℤ)) (n : ℕ) : complexExcess a n A =
      -(∑' z : Fin n → d → ℤ, ColdMean.closedMass (coeff a) z * (ColdLoss.lossCount A z (blocks n):ℂ)) := by
  have hR := summable_retained hc A n
  have hM := (ColdMean.closedMass_summable (ι:=Fin n) hc).of_norm.mul_right (A.card:ℂ)
  rw [complexExcess,trace_retained ha hc A n,← closed_mass_bulk ha hc n,mul_comm (A.card:ℂ),← tsum_mul_right,
    ← Summable.tsum_sub hR hM,← tsum_neg]
  apply tsum_congr; intro z
  rw [ColdLoss.lossCount,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast]
  ring

theorem real_excess (ha : Occupation a) (n : ℕ) (A : Finset (d → ℤ)) :
    SiteTrace.excess ha (fun t => t^n) A = (complexExcess a n A).re := by
  rw [SiteTrace.excess,SiteTrace.trace_pow,complexExcess,Complex.sub_re,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem sites_integrable_complex {D : Set (d → ℝ)} (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0<L) (q : Finset (d → ℤ) → ℂ) :
    IntegrableOn (fun θ => q (sites bnd L θ)) unitCell := by
  have hr := ShiftTrace.sites_integrable op bnd p (fun A => (q A).re)
  have hi := ShiftTrace.sites_integrable op bnd p (fun A => (q A).im)
  refine (hr.ofReal.add (hi.ofReal.mul_const Complex.I)).congr ?_
  exact ae_of_all _ fun θ => Complex.re_add_im _

theorem mean_excess_loss {D : Set (d → ℝ)} (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖)) (n : ℕ)
    {L : ℝ} (p : 0<L) :
    areaInv d L * (∫ θ in unitCell, SiteTrace.excess ha (fun t => t^n) (sites bnd L θ)) =
      -(∑' z : Fin n → d → ℤ, if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
        (areaInv d L * ColdLoss.avgLoss bnd L z (blocks n):ℂ) else 0).re := by
  have hi := sites_integrable_complex op bnd p (complexExcess a n)
  simp_rw [real_excess ha n]
  have hre : (∫ θ in unitCell, (complexExcess a n (sites bnd L θ)).re) =
      (∫ θ in unitCell, complexExcess a n (sites bnd L θ)).re := by
    exact integral_re hi
  rw [hre]
  have hscale (x : ℂ) : areaInv d L * x.re = (Complex.ofReal (areaInv d L)*x).re := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hscale]
  have h := ColdMean.integrate_mass_count op bnd p (ColdMean.closedMass (ι:=Fin n) (coeff a))
    (ColdMean.closedMass_summable hc) (fun A z => ColdLoss.lossCount A z (blocks n)) (C:=1)
    (fun A z => by rw [abs_of_nonneg (ColdLoss.lossCount_nonneg A z _),one_mul]; exact ColdMean.lossCount_le A z _)
  simp_rw [complex_excess_loss ha hc]
  rw [integral_neg,h,mul_neg,Complex.neg_re,← tsum_mul_left]
  congr 2
  apply tsum_congr; intro z
  unfold ColdMean.closedMass ColdLoss.avgLoss
  by_cases hz : (∑ i, z i)=0
  · rw [ite_eq_left hz,ite_eq_left hz,integral_complex_ofReal]
    ring
  · simp [hz]

end Lattice.WarmWalk
