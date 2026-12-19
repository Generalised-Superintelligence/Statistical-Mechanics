module

public import Lattice.ColdCumulantPeak

/-! Zero-temperature limit of the independent logistic minimum formula. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset
open scoped BigOperators Classical
open Continuum.MarkedMinimum Continuum.MarkedPartitions
open Continuum.ThresholdMinimum
namespace Lattice.ColdCumulant

variable {ι : Type*}

def noise {α : Type*} [Fintype α] (x : α → ℝ) : ℝ := ∑ i, |x i|

theorem noise_integrable {α : Type*} [Fintype α] :
    Integrable (noise (α := α)) (iid α) := by
  apply integrable_finsetSum
  intro i _
  exact (((measurePreserving_eval (fun _ : α => Continuum.LogisticLaw.law) i).integrable_comp
    (g := fun x : ℝ => x) (by fun_prop)).mpr Continuum.ThresholdMinimum.integrable).abs

theorem scaled_expected_bound {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    |expected (fun i => t*v i) + t*(Finset.univ.sup' Finset.univ_nonempty v)| ≤
      ∫ x, noise x ∂iid α := by
  let P := Finset.univ.sup' Finset.univ_nonempty v
  have lb (x : α → ℝ) : -t*P - noise x ≤ lowest (fun i => t*v i) x := by
    simp only [lowest,Finset.inf'_apply]
    apply Finset.le_inf'
    intro i _
    have a := mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ i)) ht
    have b : |x i| ≤ noise x := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    change t*v i ≤ t*P at a
    linarith [neg_le_abs (x i)]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have ub (x : α → ℝ) : lowest (fun i => t*v i) x ≤ -t*P + noise x := by
    have a : lowest (fun j => t*v j) x ≤ x i-t*v i :=
      by unfold lowest; rw [Finset.inf'_apply]; exact Finset.inf'_le _ (Finset.mem_univ i)
    have b : |x i| ≤ noise x := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    change P = v i at hi
    rw [← hi] at a
    linarith [le_abs_self (x i)]
  have k : ∀ᵐ x ∂iid α, ‖lowest (fun i => t*v i) x + t*P‖ ≤ noise x := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [lb x,ub x]
  have e := norm_integral_le_of_norm_le (noise_integrable (α := α)) k
  rw [integral_add (Continuum.ThresholdMinimum.finite _) (integrable_const (t*P)),
    integral_const,probReal_univ,one_smul,Real.norm_eq_abs] at e
  exact e

theorem value_scaled_bound (u : ι → ℝ) (l : List (Finset ι)) (t : ℝ) (ht : 0 ≤ t) :
    |value (fun j => t*u j) l + t*peak u l| ≤
      ∫ x, noise x ∂iid (Fin (l.length+1)) := by
  rw [value,peak_eq_vertex]
  change |expected (vertex (fun j => t*u j) l) + t*(Finset.univ.sup' Finset.univ_nonempty (vertex u l))| ≤ _
  have eq : vertex (fun j => t*u j) l = fun i => t*vertex u l i := funext (vertex_scale u t l)
  rw [eq]
  exact scaled_expected_bound (vertex u l) t ht

theorem value_scaled_tendsto (u : ι → ℝ) (l : List (Finset ι)) :
    Tendsto (fun t : ℝ => value (fun j => t*u j) l / t) atTop (𝓝 (-peak u l)) := by
  let C := ∫ x, noise x ∂iid (Fin (l.length+1))
  have hC : Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul C
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℝ), hC.eventually (gt_mem_nhds he)] with t ht hu
  rw [Real.dist_eq,show value (fun j => t*u j) l / t - -peak u l =
      (value (fun j => t*u j) l + t*peak u l)/t by field_simp; ring,
    abs_div,abs_of_pos ht]
  exact (div_le_div_of_nonneg_right (value_scaled_bound u l t ht.le) ht.le).trans_lt hu

variable [DecidableEq ι]

/-- The signed sum of maximal partial sums over all disjoint-block chains
vanishes as soon as there are at least two available labels. -/
theorem signed_chain_peak (s : Finset ι) (u : ι → ℝ) (hs : 2 ≤ s.card) :
    ∑ l ∈ chains s, sign l * peak u l = 0 := by
  have lim : Tendsto (fun t : ℝ => ∑ l ∈ chains s, sign l *
      (value (fun j => t*u j) l / t)) atTop (𝓝 (∑ l ∈ chains s, sign l * (-peak u l))) :=
    tendsto_finsetSum _ (fun l _ => (value_scaled_tendsto u l).const_mul (sign l))
  have z (t : ℝ) : (∑ l ∈ chains s, sign l * (value (fun j => t*u j) l / t)) = 0 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← Continuum.MarkedMinimum.total, Continuum.MarkedMinimum.higher _ _ hs,zero_div]
  have eq := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (z t).symm))
  simpa only [mul_neg,Finset.sum_neg_distrib,neg_eq_zero] using eq

#print axioms signed_chain_peak

end Lattice.ColdCumulant
