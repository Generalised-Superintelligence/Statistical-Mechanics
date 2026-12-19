module

public import Lattice.ColdMeanLoss
public import Lattice.ColdWalk

/-! Taking the finite partition sum before summing the increments. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology Finset
open Continuum.BlockRotation Lattice.ColdCumulant
namespace Lattice.ColdMean

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

theorem signed_walk_sum (c : G → ℂ) (A : Finset G) (z : ι → G) (hι : 2 ≤ Fintype.card ι) :
    (∑ l ∈ partitions (univ : Finset ι), (coefficient l : ℂ) *
      ColdWalk.traceTerm c A l z) =
      closedMass c z * ((-signedLoss A z : ℝ) : ℂ) := by
  by_cases hz : (∑ i, z i) = 0
  · rw [closedMass,ite_eq_left hz]
    calc
      _ = ColdWalk.mass c z *
          Complex.ofReal (∑ l ∈ partitions (univ : Finset ι), coefficient l * ((ColdLoss.retained A z l).card:ℝ)) := by
        rw [Complex.ofReal_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        unfold ColdWalk.traceTerm ColdWalk.count
        rw [← ColdLoss.retained_path A z l hl hz,Complex.ofReal_mul,Complex.ofReal_natCast]
        ring
      _ = _ := by rw [signed_retained A z hι]
  · rw [closedMass,ite_eq_right hz,zero_mul]
    exact sum_eq_zero fun l hl => by
      unfold ColdWalk.traceTerm
      rw [ColdWalk.count_zero_of_not_closed A z l hl hz,Nat.cast_zero,mul_zero,mul_zero]

/-- The constant bulk term cancels before the limit is taken, leaving only
the signed loss of closed walks. -/
theorem signed_trace {c : G → ℂ} (h : Summable (fun v => ‖c v‖))
    (A : Finset G) (hι : 2 ≤ Fintype.card ι) :
    (∑ l ∈ partitions (univ : Finset ι), (coefficient l : ℂ) * Matrix.trace (ColdWalk.matrixProduct c A l)) =
      ∑' z : ι → G, closedMass c z * ((-signedLoss A z : ℝ) : ℂ) := by
  calc
    _ = ∑ l ∈ partitions (univ : Finset ι), ∑' z : ι → G, (coefficient l : ℂ) *
        ColdWalk.traceTerm c A l z := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [ColdWalk.trace_expansion h A l hl,tsum_mul_left]
    _ = ∑' z : ι → G, ∑ l ∈ partitions (univ : Finset ι), (coefficient l : ℂ) *
        ColdWalk.traceTerm c A l z :=
      (Summable.tsum_finsetSum (fun l _ => (ColdWalk.summable_traceTerm_norm h A l).of_norm.mul_left (coefficient l : ℂ))).symm
    _ = _ := tsum_congr (fun z => signed_walk_sum c A z hι)

#print axioms signed_trace

end Lattice.ColdMean
