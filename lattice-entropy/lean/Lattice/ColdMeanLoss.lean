module

public import Lattice.ColdMeanIntegral
public import Lattice.ColdLossWalk

/-! Signed geometric losses and the constant-term cancellation. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology Finset
open Continuum.BlockRotation
open Lattice.ColdCumulant
open Lattice.Crystal Lattice.ConvexSample
namespace Lattice.ColdMean

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

def lossBound (ι : Type*) [Fintype ι] : ℝ :=
  ∑ l ∈ partitions (univ : Finset ι), |coefficient l|

def signedLoss (A : Finset G) (z : ι → G) : ℝ :=
  ∑ l ∈ partitions (univ : Finset ι), coefficient l * ColdLoss.lossCount A z l

def closedMass (c : G → ℂ) (z : ι → G) : ℂ :=
  if (∑ i, z i) = 0 then ColdWalk.mass c z else 0

theorem closedMass_summable {c : G → ℂ} (h : Summable (fun v => ‖c v‖)) :
    Summable (fun z : ι → G => ‖closedMass c z‖) := by
  apply (ColdWalk.summable_mass_norm h).of_norm_bounded
  intro z
  unfold closedMass
  split <;> simp [norm_nonneg]

theorem lossBound_nonneg (ι : Type*) [Fintype ι] : 0 ≤ lossBound ι :=
  sum_nonneg (fun _ _ => abs_nonneg _)

omit [Fintype ι] in
theorem lossCount_le (A : Finset G) (z : ι → G) (l : List (Finset ι)) :
    ColdLoss.lossCount A z l ≤ A.card := by
  unfold ColdLoss.lossCount
  exact sub_le_self _ (Nat.cast_nonneg _)

theorem signedLoss_bound (A : Finset G) (z : ι → G) :
    |signedLoss A z| ≤ lossBound ι * A.card := by
  unfold signedLoss lossBound
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun l _ => by
    rw [abs_mul,abs_of_nonneg (ColdLoss.lossCount_nonneg A z l)]
    exact mul_le_mul_of_nonneg_left (lossCount_le A z l) (abs_nonneg _)

theorem signed_retained (A : Finset G) (z : ι → G) (hι : 2 ≤ Fintype.card ι) :
    ∑ l ∈ partitions (univ : Finset ι), coefficient l * ((ColdLoss.retained A z l).card:ℝ)
      = -signedLoss A z := by
  have h := coefficient_cancel (univ : Finset ι) (by simpa using hι)
  have eq : (∑ l ∈ partitions (univ : Finset ι), coefficient l * (A.card:ℝ)) = 0 := by
    rw [← sum_mul,h,zero_mul]
  unfold signedLoss ColdLoss.lossCount
  simp_rw [mul_sub,Finset.sum_sub_distrib,eq,zero_sub,neg_neg]

theorem path_empty_of_not_closed (A : Finset G) (z : ι → G) (l : List (Finset ι))
    (hl : l ∈ partitions (univ : Finset ι)) (hz : (∑ i, z i) ≠ 0) :
    A.filter (fun x => ColdWalk.path A z l x x) = ∅ := by
  ext x
  simp only [mem_filter,Finset.notMem_empty,iff_false]
  intro h
  have e := (ColdLoss.path_iff A z l x x).mp h
  rw [ColdLoss.total_partition z l hl] at e
  exact hz (add_left_cancel (by simpa only [add_zero] using e.2.symm :
    x + (∑ i, z i) = x + 0))

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

theorem mean_signedLoss (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) (z : ι → (d → ℤ)) :
    (∫ θ in unitCell, signedLoss (sites bnd L θ) z) =
      ∑ l ∈ partitions (univ : Finset ι),
        coefficient l * (∫ θ in unitCell, ColdLoss.lossCount (sites bnd L θ) z l) := by
  unfold signedLoss
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro l _
    exact (ShiftTrace.sites_integrable op bnd p (fun A => ColdLoss.lossCount A z l)).const_mul _

#print axioms signed_retained
#print axioms mean_signedLoss

end Lattice.ColdMean
