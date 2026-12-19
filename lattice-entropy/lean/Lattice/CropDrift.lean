module

public import Lattice.CropBalance
public import Lattice.CropLocalRate
public import Lattice.CropLocalizationUniform

/-!
# From a local estimate to drift and fluctuation bounds
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.ConvexSample Lattice.Rescale Lattice.CropBox
namespace Lattice.CropDrift

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
    {bd : Bornology.IsBounded D} {q p : Finset (Grid d) → ℝ} {L A B : ℝ}

def mean (bd : Bornology.IsBounded D) (q : Finset (Grid d) → ℝ) (L : ℝ) :=
  areaInv d L * ShiftTrace.mean q (sites bd L)

def avgError (bd : Bornology.IsBounded D) (q : Finset (Grid d) → ℝ) (L a : ℝ) :=
  ∫ θ in unitCell, |areaInv d L*q (sites bd L θ)-a|

def localize (q : Finset (Grid d) → ℝ) (n : ℕ) := fun U => estimate q U n

theorem constants (d : Type*) [Fintype d] (a : ℝ) :
    IntegrableOn (fun _ : d → ℝ => a) unitCell :=
  integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)

theorem abs_integrable (op : IsOpen D) (bd : Bornology.IsBounded D) (h : 1 ≤ L)
    (q : Finset (Grid d) → ℝ) (a : ℝ) :
    IntegrableOn (fun θ => |areaInv d L*q (sites bd L θ)-a|) unitCell :=
  ShiftTrace.sites_integrable op bd (zero_lt_one.trans_le h) (fun U => |areaInv d L*q U-a|)

theorem close (op : IsOpen D) (h : 1 ≤ L)
    (e : ∀ θ ∈ unitCell, |areaInv d L*(q (sites bd L θ)-p (sites bd L θ))| ≤ A) :
    |mean bd q L-mean bd p L| ≤ A := by
  have pos := zero_lt_one.trans_le h
  rw [mean,mean,← mul_sub,← ShiftTrace.mean_sub q p _ (ShiftTrace.sites_integrable op bd pos q)
    (ShiftTrace.sites_integrable op bd pos p),ShiftTrace.mean,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (constants d A) ?_).trans_eq (ShiftTrace.cell_const A)
  filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with θ ht
  simpa only [Real.norm_eq_abs] using e θ ht

theorem three {x y a b : ℝ} (h : |x-y| ≤ A) (g : |a-b| ≤ A) (i : |y-b| ≤ B) :
    |x-a| ≤ 2*A+B := by
  exact (abs_sub_le x y a).trans ((add_le_add h
    ((abs_sub_le y b a).trans (add_le_add i ((abs_sub_comm ..).le.trans g)))).trans_eq (by ring))

theorem fluctuation (op : IsOpen D) (h : 1 ≤ L)
    (e : ∀ θ ∈ unitCell, |areaInv d L*(q (sites bd L θ)-p (sites bd L θ))| ≤ A)
    (b : (∫ θ in unitCell, |areaInv d L*(p (sites bd L θ)-ShiftTrace.mean p (sites bd L))|) ≤ B) :
    avgError bd q L (mean bd q L) ≤ 2*A+B := by
  have j := abs_integrable op bd h p (mean bd p L)
  have u := constants d (2*A)
  have k := close op h e
  refine (setIntegral_mono_on (abs_integrable op bd h q (mean bd q L))
    (u.add j) ShiftTrace.cell_measurable ?_).trans ?_
  · intro θ ht
    exact three (by rw [← mul_sub];exact e θ ht) k le_rfl
  · simp only [Pi.add_apply]
    rw [integral_add u j,ShiftTrace.cell_const]
    simp_rw [mean,← mul_sub]
    exact add_le_add le_rfl b

theorem uncenter (op : IsOpen D) (bd : Bornology.IsBounded D) (h : 1 ≤ L)
    (q : Finset (Grid d) → ℝ) (a : ℝ) :
    avgError bd q L a ≤ |mean bd q L-a| + avgError bd q L (mean bd q L) := by
  have j := abs_integrable op bd h q (mean bd q L)
  have u := constants d |mean bd q L-a|
  refine (setIntegral_mono_on (abs_integrable op bd h q a)
    (u.add j) ShiftTrace.cell_measurable ?_).trans_eq ?_
  · intro θ _
    exact (abs_sub_le _ (mean bd q L) _).trans_eq (add_comm ..)
  · simp only [Pi.add_apply]
    rw [integral_add u j,ShiftTrace.cell_const]
    rfl

theorem double (op : IsOpen D) (h : 1 ≤ L)
    (e : ∀ l : ℝ, 1 ≤ l → ∀ θ ∈ unitCell, |areaInv d l*(q (sites bd l θ)-p (sites bd l θ))| ≤ A)
    (b : |mean bd p (2*L)-mean bd p L| ≤ B) :
    |mean bd q (2*L)-mean bd q L| ≤ 2*A+B :=
  three (close op (by linarith) (e (2*L) (by linarith))) (close op h (e L h)) b

#print axioms double
#print axioms fluctuation

end Lattice.CropDrift
