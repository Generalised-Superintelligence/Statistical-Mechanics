module

public import Dipolar.FiniteChange
public import Dipolar.MeanSquare

/-!
# Energy cost of implanting a square patch

For a patch occupying a whole box, the open-square energy difference
misses exactly the incoming and outgoing boundary bonds. After dividing
by the area the two contributions together cost at most four times the
usual boundary error. This estimate needs no first moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.SpectralLaw Dipolar.TiledSquare Dipolar.FiniteChange
open Dipolar.OpenHamiltonian Dipolar.OpenPairs Dipolar.BoundaryError

namespace Dipolar.PatchBoundary

def paste (n : ℕ) (x y : Config) : Config := fun i => if i ∈ box n then y i else x i

def sumAlong (n : ℕ) (f : Site → ℝ) := (∑ i ∈ box n, f i) / area n

def inside (n : ℕ) (a : Site) (f : Site → ℝ) :=
  (∑ i ∈ box n, if a+i ∈ box n then f i else 0) / area n

theorem agrees (n : ℕ) (x y : Config) : Agrees (box n) x (paste n x y) :=
  fun _ h => ite_eq_right h

theorem equals {n : ℕ} {i : Site} (h : i ∈ box n) (x y : Config) :
    spin i (paste n x y) = spin i y := by simp [spin,paste,h]

theorem reverse (n : ℕ) (a : Site) (f : Site → ℝ) :
    inside n (-a) f = inside n a (fun i => f (a+i)) := by
  unfold inside
  rw [← sum_filter,← sum_filter]
  congr 1
  refine sum_bij' (fun i _ => -a+i) (fun j _ => a+j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_filter,add_neg_cancel_left]
    exact (mem_filter.mp hi).symm
  · intro j hj
    rw [mem_filter,neg_add_cancel_left]
    exact (mem_filter.mp hj).symm
  · exact fun _ _ => add_neg_cancel_left _ _
  · exact fun _ _ => neg_add_cancel_left _ _
  · intro i _
    rw [add_neg_cancel_left]

theorem neglect (n : ℕ) (a : Site) (f : Site → ℝ) (h : ∀ i, ‖f i‖ ≤ 2) :
    ‖sumAlong n f - inside n a f‖ ≤ 2 * missing n a := by
  rw [sumAlong,inside,← sub_div,norm_div,Real.norm_of_nonneg (area_pos n).le,← sum_sub_distrib]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (area_pos n).le).trans
  have u (i : Site) : ‖f i - (if a+i ∈ box n then f i else 0)‖ ≤
      2 - (if a+i ∈ box n then (2:ℝ) else 0) := by
    split
    · simp
    · simpa using h i
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => u i)) (area_pos n).le).trans
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,missing]
  change (area n * 2 - _ * 2)/area n ≤ _
  have p := area_pos n
  unfold SpectralDensity.pairs
  field_simp
  linarith

theorem missing_neg (n : ℕ) (a : Site) : missing n (-a) = missing n a := by
  simp [missing,pairs_eq]

theorem displacement (n : ℕ) (x y : Config) (a : Site) :
    ‖loss (box n) x (paste n x y) a / area n -
      (openPair n y a - openPair n x a)‖ ≤ 4 * missing n a := by
  let s := paste n x y
  let f (i : Site) := (spin i y - spin i x) * spin (a+i) s
  let g (i : Site) := (spin i y - spin i x) * spin (-a+i) x
  have m (i j : Site) (z : Config) : ‖(spin i y-spin i x)*spin j z‖ ≤ 2 := by
    rw [norm_mul,spin_norm,mul_one]
    exact (norm_sub_le _ _).trans (by rw [spin_norm,spin_norm]; norm_num)
  have u := neglect n a f (fun i => m _ _ _)
  have v := neglect n (-a) g (fun i => m _ _ _)
  rw [missing_neg] at v
  have t : loss (box n) x (paste n x y) a / area n = sumAlong n f + sumAlong n g := by
    rw [sumAlong,sumAlong,← add_div,← sum_add_distrib,loss]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [term,equals hi,mul_add]
  have b : openPair n y a - openPair n x a = inside n a f + inside n (-a) g := by
    rw [reverse,openPair,openPair,inside,inside,← add_div,← sub_div,
      ← sum_add_distrib,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i hi
      unfold f g s
      rw [equals hi,neg_add_cancel_left]
      ring
    · simp
  rw [t,b,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add u v).trans_eq (by ring))

theorem estimate (J : ℝ) (n : ℕ) (x y : Config) :
    difference J (box n) x (paste n x y) / area n ≤
      density n y J 0 - density n x J 0 + 4 * error J n := by
  have r := (FiniteChange.converges J (box n) x (paste n x y)).div_const (area n)
  have f (v : Config) := weighted (coupling_sum J) (OpenPairs.bounded n v)
  have b : Summable (fun a => ‖coupling J a‖ * missing n a) :=
    (coupling_sum J).norm.of_norm_bounded (BoundaryError.envelope J n)
  have p := r.sub ((f y).sub (f x))
  have d (a : Site) : ‖coupling J a * loss (box n) x (paste n x y) a / area n -
      (coupling J a * openPair n y a - coupling J a * openPair n x a)‖ ≤
      4 * (‖coupling J a‖ * missing n a) := by
    rw [mul_div_assoc,← mul_sub,← mul_sub,norm_mul,mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (displacement n x y a) (norm_nonneg _)
  have e := le_trans (norm_tsum_le_tsum_norm p.norm)
    (p.norm.tsum_le_tsum d (b.mul_left 4))
  rw [r.tsum_sub ((f y).sub (f x)),(f y).tsum_sub (f x),tsum_div_const,tsum_mul_left,
    Real.norm_eq_abs] at e
  rw [difference,div_right_comm,open_series,open_series,error]
  linarith only [(le_abs_self _).trans e]

end Dipolar.PatchBoundary
