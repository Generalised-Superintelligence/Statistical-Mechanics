module

public import Dipolar.Stationary

/-!
# An invariant law from a single finite square

A square of side n+1 is copied periodically and shifted by a uniformly
chosen origin. The resulting law is exactly stationary for every n.
No hypothesis on the configuration outside the square is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.PlaneKernel Dipolar.SpectralLaw Dipolar.Stationary

namespace Dipolar.TiledSquare

def wrap (n : ℕ) (a : Site) : Site := (a.1 % (n+1:ℤ),a.2 % (n+1:ℤ))
def tile (n : ℕ) (x : Config) : Config := x ∘ wrap n
def area (n : ℕ) : ℝ := (box n).card
def law (n : ℕ) (x : Config) : Measure Config :=
  ((box n).card:ENNReal)⁻¹ • ∑ i ∈ box n, Measure.dirac (shift i (tile n x))

theorem area_pos (n : ℕ) : 0 < area n := by
  unfold area
  exact_mod_cast (point n).card_pos

theorem mem (n : ℕ) (a : Site) : wrap n a ∈ box n := by
  have p : 0 < (n:ℤ)+1 := by omega
  have f (z : ℤ) : 0 ≤ z % (n+1:ℤ) ∧ z % (n+1:ℤ) ≤ n :=
    ⟨Int.emod_nonneg _ p.ne',by have h := Int.emod_lt_of_pos z p; omega⟩
  simpa only [wrap,box,interval,Finset.mem_product,Finset.mem_Icc]
    using And.intro (f a.1) (f a.2)

theorem fixed {n : ℕ} {a : Site} (h : a ∈ box n) : wrap n a = a := by
  simp only [box,interval,Finset.mem_product,Finset.mem_Icc] at h
  exact Prod.ext (Int.emod_eq_of_lt h.1.1 (by omega)) (Int.emod_eq_of_lt h.2.1 (by omega))

theorem wrap_add (n : ℕ) (a b : Site) : wrap n (a + wrap n b) = wrap n (a+b) := by
  simp [wrap,Int.add_emod_emod]

theorem periodic (n : ℕ) (x : Config) (a : Site) : shift (wrap n a) (tile n x) =
    shift a (tile n x) := by
  ext b
  simp only [shift_apply,tile,comp_apply,wrap_add]

theorem reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (a : Site) (f : Site → M) :
    ∑ i ∈ box n, f (wrap n (a+i)) = ∑ i ∈ box n, f i := by
  refine Finset.sum_bij' (fun i _ => wrap n (a+i)) (fun j _ => wrap n (-a+j))
    (fun _ _ => mem _ _) (fun _ _ => mem _ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi; rw [wrap_add,neg_add_cancel_left,fixed hi]
  · intro i hi; rw [wrap_add,add_neg_cancel_left,fixed hi]

instance probability (n : ℕ) (x : Config) : IsProbabilityMeasure (law n x) := by
  have p : ((box n).card:ENNReal) ≠ 0 := by exact_mod_cast (point n).card_pos.ne'
  constructor
  rw [law,smul_apply,sum_apply]
  simpa only [Measure.dirac_apply_of_mem (mem_univ _),Finset.sum_const,nsmul_eq_mul,
    mul_one,smul_eq_mul] using ENNReal.inv_mul_cancel p (ENNReal.natCast_ne_top _)

theorem invariant (n : ℕ) (x : Config) : Invariant (law n x) := by
  intro a
  refine ⟨(shift a).measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (shift a).measurable hs,law,smul_apply,smul_apply,
    sum_apply,sum_apply]
  have h := reindex n a (fun i => Measure.dirac (shift i (tile n x)) s)
  have e (i : Site) : Measure.dirac (shift i (tile n x)) (shift a ⁻¹' s) =
      Measure.dirac (shift (a+i) (tile n x)) s := by
    by_cases u : shift (a+i) (tile n x) ∈ s <;>
      simp [Measure.dirac_apply,Set.indicator,shift_add,u]
  simpa only [periodic,e] using
    congrArg (fun z : ENNReal => ((box n).card:ENNReal)⁻¹ • z) h

theorem integrate (n : ℕ) (x : Config) (f : Config → ℝ) :
    (∫ y, f y ∂law n x) = (∑ i ∈ box n, f (shift i (tile n x))) / area n := by
  rw [law,integral_smul_measure,integral_finsetSum_measure
    (fun _ _ => integrable_dirac (by simp)),area]
  simp [div_eq_mul_inv,mul_comm]

theorem inside {n : ℕ} (x : Config) {i : Site} (hi : i ∈ box n) :
    spin i (tile n x) = spin i x := by simp [spin,tile,fixed hi]

def sampleMean (n : ℕ) (x : Config) := (∑ i ∈ box n, spin i x) / area n

theorem mean_eq (n : ℕ) (x : Config) : magnetization (law n x) = sampleMean n x := by
  rw [magnetization,integrate,sampleMean]
  congr 1
  exact Finset.sum_congr rfl fun _ h => by rw [spin_shift,zero_add,inside x h]

theorem pair_eq (n : ℕ) (x : Config) (a : Site) :
    pair (law n x) a = (∑ i ∈ box n, spin i x * spin (a+i) (tile n x)) / area n := by
  rw [pair,integrate]
  congr 1
  exact Finset.sum_congr rfl fun _ h => by rw [spin_shift,spin_shift,zero_add,inside x h]

end Dipolar.TiledSquare
