module

public import Lattice.OuterTraceRule
public import Lattice.TraceLimit
public import Lattice.SiteTraceMatrix

/-!
# Exact exterior variance identity

For a finite set and a larger finite sample, the symmetric variance
trace counts only hopping weights between the two parts. Absolute
summability lets the larger sample exhaust the lattice. The result is
the surface variance, with the thermal bulk exactly cancelled.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate
open Lattice.Symbol Lattice.Sampling Lattice.Crystal Lattice.LayerTransfer
namespace Lattice.OuterVariance

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def varianceRule (ha : Occupation a) : LocalRule.Rule (SiteTrace.trace ha variance) :=
  TraceLimit.trace_rule ha variance_primitive variance_zero

def qM (ha : Occupation a) : Finset (d → ℤ) → ℝ := OuterTrace.qM (varianceRule ha)

theorem weight_symmetric (a : UnitAddTorus d → ℝ) (i j : d → ℤ) :
    weight (coeff a) (j-i) = weight (coeff a) (i-j) := by
  change Complex.normSq (coeff a (j-i)) = Complex.normSq (coeff a (i-j))
  rw [show i-j = -(j-i) by abel,hermitian]
  exact (Complex.normSq_conj (coeff a (j-i))).symm

theorem trace_rows (ha : Occupation a) (S : Finset (d → ℤ)) :
    SiteTrace.trace ha variance S =
      ∑ i ∈ S, ((coeff a 0).re - ∑ j ∈ S, weight (coeff a) (j-i)) := by
  change SiteTrace.trace ha (fun x => x*(1-x)) S = _
  rw [SiteTrace.trace_variance,varianceTrace,varianceTrace_eq _ _ (hermitian a)]
  rfl

theorem pair_sdiff (a : UnitAddTorus d → ℝ) {S U : Finset (d → ℤ)} (hS : S ⊆ U) :
    (∑ i ∈ U, ∑ j ∈ U, weight (coeff a) (j-i)) =
      (∑ i ∈ S, ∑ j ∈ S, weight (coeff a) (j-i)) +
        (∑ i ∈ U\S, ∑ j ∈ U\S, weight (coeff a) (j-i)) +
        2*(∑ i ∈ S, ∑ j ∈ U\S, weight (coeff a) (j-i)) := by
  have row (i : d → ℤ) : (∑ j ∈ U, weight (coeff a) (j-i)) =
      (∑ j ∈ U\S, weight (coeff a) (j-i))+(∑ j ∈ S, weight (coeff a) (j-i)) :=
    (Finset.sum_sdiff hS).symm
  rw [← Finset.sum_sdiff (f := fun i => ∑ j ∈ U, weight (coeff a) (j-i)) hS]
  simp_rw [row,Finset.sum_add_distrib]
  have cross : (∑ i ∈ U\S, ∑ j ∈ S, weight (coeff a) (j-i)) =
      ∑ i ∈ S, ∑ j ∈ U\S, weight (coeff a) (j-i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => weight_symmetric a j i
  rw [cross]
  ring

/-- Half the three finite variance traces is the cross-interface sum. -/
theorem finite_identity (ha : Occupation a) {S U : Finset (d → ℤ)} (hS : S ⊆ U) :
    (SiteTrace.trace ha variance S+SiteTrace.trace ha variance (U\S)-SiteTrace.trace ha variance U)/2 =
      ∑ i ∈ S, ∑ j ∈ U\S, weight (coeff a) (j-i) := by
  simp only [trace_rows,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [pair_sdiff a hS]
  have card : (((U\S).card:ℕ):ℝ)+(S.card:ℝ) = (U.card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hS
  rw [← card]
  ring

theorem bulk_identity (ha : Occupation a) :
    bulk a = (coeff a 0).re - ∑' h, weight (coeff a) h := by
  rw [Symbol.diagonal,(parseval ha).tsum_eq,← integral_sub ha.integral ha.square]
  unfold bulk
  apply integral_congr_ae
  exact ae_of_all _ fun t => by ring

theorem surface_rows (ha : Occupation a) (S : Finset (d → ℤ)) :
    Surface.excess a S =
      ∑ i ∈ S, ((∑' h, weight (coeff a) h) - ∑ j ∈ S, weight (coeff a) (j-i)) := by
  rw [Surface.excess,varianceTrace,varianceTrace_eq _ _ (hermitian a),bulk_identity ha]
  change (∑ i ∈ S, ((coeff a 0).re - ∑ j ∈ S, weight (coeff a) (j-i))) -
    (S.card:ℝ)*((coeff a 0).re-∑' h, weight (coeff a) h) = _
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem row_limit (ha : Occupation a) {U : ℕ → Finset (d → ℤ)} (hU : OuterTrace.Exhausts U)
    (S : Finset (d → ℤ)) (i : d → ℤ) :
    Tendsto (fun n => ∑ j ∈ U n\S, weight (coeff a) (j-i)) atTop
      (𝓝 ((∑' h, weight (coeff a) h)-∑ j ∈ S, weight (coeff a) (j-i))) := by
  have hsum : Summable (fun j : d → ℤ => weight (coeff a) (j-i)) :=
    (Equiv.subRight i).summable_iff.mpr (parseval ha).summable
  have exhaust : Tendsto U atTop atTop := tendsto_atTop.mpr fun s =>
    (Finset.eventually_all s).mpr fun j _ => hU j
  have hfin : Tendsto (fun n : ℕ => ∑ j ∈ U n, weight (coeff a) (j-i)) atTop
      (𝓝 (∑' h, weight (coeff a) h)) := by
    have h := hsum.hasSum.comp exhaust
    rw [show (∑' j : d → ℤ, weight (coeff a) (j-i)) = ∑' h, weight (coeff a) h from
      (Equiv.subRight i).tsum_eq (weight (coeff a))] at h
    exact h
  refine (hfin.sub tendsto_const_nhds).congr' ?_
  filter_upwards [(Finset.eventually_all S).mpr fun j _ => hU j] with n hn
  have he := Finset.sum_sdiff (f := fun j => weight (coeff a) (j-i)) (show S ⊆ U n from hn)
  change (∑ j ∈ U n, weight (coeff a) (j-i))-(∑ j ∈ S, weight (coeff a) (j-i)) = _
  linarith

/-- The limiting half-mutual variance exists for any exhaustion and equals
the surface variance, with no zero-temperature assumption. -/
theorem variance_tendsto (ha : Occupation a) {U : ℕ → Finset (d → ℤ)}
    (hU : OuterTrace.Exhausts U) (S : Finset (d → ℤ)) :
    Tendsto (fun n => (SiteTrace.trace ha variance S +
      SiteTrace.trace ha variance (U n\S) - SiteTrace.trace ha variance (U n))/2)
      atTop (𝓝 (Surface.excess a S)) := by
  rw [surface_rows ha]
  refine (tendsto_finsetSum S (fun i _ => row_limit ha hU S i)).congr' ?_
  filter_upwards [(Finset.eventually_all S).mpr fun j _ => hU j] with n hn
  exact (finite_identity ha (show S ⊆ U n from hn)).symm

/-- Half the mutual-information variance is the bulk-subtracted variance. -/
theorem qM_eq (ha : Occupation a) (S : Finset (d → ℤ)) : qM ha S = Surface.excess a S := by
  let U := InsertionLimit.exhaust (d → ℤ)
  have hU : OuterTrace.Exhausts U := fun j => InsertionLimit.exhaust_eventually j
  exact tendsto_nhds_unique (OuterTrace.qM_tendsto (varianceRule ha) hU S) (variance_tendsto ha hU S)

theorem qM_crossings (ha : Occupation a) (S : Finset (d → ℤ)) :
    qM ha S = ∑' h, weight (coeff a) h * (crossings S h : ℝ) := by
  rw [qM_eq,Surface.excess,Symbol.variance ha]

end Lattice.OuterVariance
