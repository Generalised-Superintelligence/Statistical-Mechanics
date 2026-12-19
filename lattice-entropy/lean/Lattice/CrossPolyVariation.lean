module

public import Lattice.CrossPolyError

/-!
# Uniform polyhedral first variation and global linear control
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph foot)
open Continuum.Directions (Sphere)
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {U : Set (E d)} (C : Cover U)

def faceTest (V : Finset (E d)) (inside : Bool) (u : Sphere (E d)) : ℝ :=
  if inside then MultiLoss.peak V u else MultiLoss.peak (V.image Neg.neg) u

theorem faceTest_continuous (V : Finset (E d)) (inside : Bool) :
    Continuous (faceTest V inside) := by
  cases inside
  · exact MultiLoss.peak_continuous _
  · exact MultiLoss.peak_continuous _

def firstTerm (V : Finset (E d)) (inside : Bool) : ℝ :=
  ∫ u, faceTest V inside u ∂area C

theorem prism_sum (op : IsOpen U) (bnd : Bornology.IsBounded U) (V : Finset (E d))
    {t : ℝ} (ht : 0 ≤ t) (inside : Bool) :
    (∑ i : Orientation C, volume.real (slab C i V t inside)) = t*firstTerm C V inside := by
  rw [firstTerm,area_formula C op bnd (faceTest_continuous V inside),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slab_volume C op bnd i V ht inside]
  have e : peakWidth C i V inside = faceTest V inside (direction C i) := rfl
  rw [e]
  ring

/-- Finite displacements of bounded radius have a common quadratic
remainder for both interior loss and exterior gain. -/
theorem uniform (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ V : Finset (E d), (∀ v ∈ V, ‖v‖ ≤ R) → ∀ inside : Bool,
        |volume.real (MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) -
          t*firstTerm C V inside| ≤ K*t^2 := by
  obtain ⟨A,hA⟩ := bnd.closure.exists_norm_le
  obtain ⟨K,hK,k⟩ := edges_quadratic C.F C.unit C.distinct (A+R)
  let m : ℝ := 1+(Fintype.card (Orientation C):ℝ)
  refine ⟨m*K*(2*R)^2,by dsimp [m]; positivity,?_⟩
  intro t ht ht' V hV inside
  have e := error_integral C op bnd regular V ht ht' hR hV hA inside
  rw [prism_sum C op bnd V ht.le inside] at e
  have q := mul_le_mul_of_nonneg_left (k (2*(t*R)) (by positivity)) (show 0 ≤ m by dsimp [m]; positivity)
  exact e.trans (q.trans_eq (by ring))

theorem uniform_loss (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ V : Finset (E d), (∀ v ∈ V, ‖v‖ ≤ R) →
        |MultiLoss.loss U (V.image (fun v => t • v)) -
          t*(∫ u, MultiLoss.peak V u ∂area C)| ≤ K*t^2 := by
  obtain ⟨K,hK,h⟩ := uniform C op bnd regular hR
  exact ⟨K,hK,fun t ht ht' V hV => h t ht ht' V hV true⟩

theorem uniform_gain (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ V : Finset (E d), (∀ v ∈ V, ‖v‖ ≤ R) →
        |WarmGain.gain U (V.image (fun v => t • v)) -
          t*(∫ u, MultiLoss.peak (V.image Neg.neg) u ∂area C)| ≤ K*t^2 := by
  obtain ⟨K,hK,h⟩ := uniform C op bnd regular hR
  exact ⟨K,hK,fun t ht ht' V hV => h t ht ht' V hV false⟩

theorem first_variation (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) (V : Finset (E d)) (inside : Bool) :
    Tendsto (fun t : ℝ => volume.real (MultiLoss.exit (cut U inside)
      (V.image (fun v => t • v)))/t) (𝓝[>] 0) (𝓝 (firstTerm C V inside)) := by
  let R := 1+∑ v ∈ V, ‖v‖
  have pR : 0 < R := by dsimp [R]; positivity
  have hV (v : E d) (hv : v ∈ V) : ‖v‖ ≤ R :=
    (Finset.single_le_sum (fun v _ => norm_nonneg v) hv).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨K,hK,h⟩ := uniform C op bnd regular pR
  have b : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (by norm_num))
  have w : Tendsto (fun t : ℝ => K*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_right nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul K)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,b,w.eventually (gt_mem_nhds hε)] with t ht ht' hsmall
  change 0 < t at ht
  rw [Real.dist_eq,div_sub' ht.ne',abs_div,abs_of_pos ht]
  have hbound := (div_le_div_of_nonneg_right (h t ht ht' V hV inside) ht.le)
  have e : K*t^2/t = K*t := by field_simp
  rw [e] at hbound
  simpa only [mul_comm (firstTerm C V inside)] using hbound.trans_lt hsmall

theorem loss_first_variation (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) (V : Finset (E d)) :
    Tendsto (fun t : ℝ => MultiLoss.loss U (V.image (fun v => t • v))/t)
      (𝓝[>] 0) (𝓝 (∫ u, MultiLoss.peak V u ∂area C)) :=
  first_variation C op bnd regular V true

theorem gain_first_variation (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) (V : Finset (E d)) :
    Tendsto (fun t : ℝ => WarmGain.gain U (V.image (fun v => t • v))/t)
      (𝓝[>] 0) (𝓝 (∫ u, MultiLoss.peak (V.image Neg.neg) u ∂area C)) :=
  first_variation C op bnd regular V false

theorem one_linear_bound (bnd : Bornology.IsBounded U) (flat : FlatBoundary U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : E d,
      Continuum.Dilation.loss volume U v ≤ K*‖v‖ := by
  obtain ⟨R,hR⟩ := bnd.exists_norm_le
  obtain ⟨K,h⟩ := flat.thin R
  refine ⟨K,h.1,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,Continuum.Dilation.loss,Continuum.Dilation.leave]
  have hp := norm_pos_iff.mpr hv
  apply (measureReal_mono _ (Continuum.GraphTube.finite U R ‖v‖)).trans (h.2 _ hp)
  intro x hx
  apply Continuum.TubeVariation.crossing (y:=v+x) hx.1 hx.2 (hR x hx.1)
  rw [dist_eq_norm,add_sub_cancel_right]

theorem scaled_exit_union (D : Set (E d)) (V : Finset (E d)) (t : ℝ) :
    MultiLoss.exit D (V.image (fun v => t • v)) =
      ⋃ v ∈ V, Continuum.Dilation.leave D (t • v) := by
  ext x
  rw [mem_scaled V t x]
  simp only [mem_iUnion,Continuum.Dilation.leave,Set.mem_sdiff,mem_preimage]
  constructor
  · rintro ⟨a,v,b,c⟩
    exact ⟨v,b,a,by rwa [add_comm]⟩
  rintro ⟨v,b,a,c⟩
  exact ⟨a,v,b,by rwa [add_comm]⟩

theorem linear_bound (_op : IsOpen U) (bnd : Bornology.IsBounded U) (flat : FlatBoundary U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ V : Finset (E d), ∀ t : ℝ, 0 ≤ t →
      MultiLoss.loss U (V.image (fun v => t • v)) ≤ K*t*(∑ v ∈ V, ‖v‖) ∧
      WarmGain.gain U (V.image (fun v => t • v)) ≤ K*t*(∑ v ∈ V, ‖v‖) := by
  obtain ⟨K,hK,h⟩ := one_linear_bound bnd flat
  refine ⟨K,hK,fun V t ht => ?_⟩
  constructor
  · rw [MultiLoss.loss,scaled_exit_union]
    refine (measureReal_biUnion_finset_le V _).trans ?_
    calc
      _ ≤ ∑ v ∈ V, K*t*‖v‖ := by
        apply Finset.sum_le_sum
        intro v _
        exact (h (t • v)).trans_eq (by rw [norm_smul_of_nonneg ht]; ring)
      _ = _ := by rw [Finset.mul_sum]
  · rw [WarmGain.gain,scaled_exit_union]
    refine (measureReal_biUnion_finset_le V _).trans ?_
    calc
      _ ≤ ∑ v ∈ V, K*t*‖v‖ := by
        apply Finset.sum_le_sum
        intro v _
        rw [WarmGain.entry_preimage,Measure.real,measure_preimage_add_right,
          ← Measure.real,← Continuum.Dilation.loss]
        exact (h (-(t • v))).trans_eq (by rw [norm_neg,norm_smul_of_nonneg ht]; ring)
      _ = _ := by rw [Finset.mul_sum]

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.uniform
#print axioms Lattice.CrossPoly.loss_first_variation
#print axioms Lattice.CrossPoly.gain_first_variation
#print axioms Lattice.CrossPoly.linear_bound
