module

public import Lattice.CrossPolyMatch
public import Lattice.WarmGain

/-!
# Uniform integration error supported on the quadratic edge tube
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

def actual (V : Finset (E d)) (t : ℝ) (inside : Bool) : E d → ℝ :=
  MultiLoss.mark (cut U inside) (V.image (fun v => t • v))

def counted (V : Finset (E d)) (t : ℝ) (inside : Bool) (x : E d) : ℝ :=
  ∑ i : Orientation C, (slab C i V t inside).indicator (fun _ => 1) x

theorem exit_norm (V : Finset (E d)) {t R A : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hR : 0 ≤ R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) (hA : ∀ z ∈ closure U, ‖z‖ ≤ A)
    {x : E d} {inside : Bool}
    (hx : x ∈ MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) : ‖x‖ ≤ A+R := by
  obtain ⟨h,v,hv,hout⟩ := (mem_scaled V t x).mp hx
  cases inside
  · have yU : x+t • v ∈ U := by simpa [cut] using hout
    have h₁ := hA _ (subset_closure yU)
    have h₂ : ‖t • v‖ ≤ R := by
      rw [norm_smul_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hV v hv) ht).trans (by nlinarith)
    calc
      _ = ‖(x+t • v)-t • v‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  · exact (hA _ (subset_closure (show x ∈ U from h))).trans (le_add_of_nonneg_right hR)

theorem slab_norm (op : IsOpen U) (V : Finset (E d)) {t R A : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hR : 0 ≤ R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) (hA : ∀ z ∈ closure U, ‖z‖ ≤ A)
    {x : E d} {inside : Bool} {i : Orientation C} (hx : x ∈ slab C i V t inside) :
    ‖x‖ ≤ A+R := by
  have h₁ : ‖foot (graph C i) x‖ ≤ A :=
    hA _ (frontier_subset_closure (face_frontier C op i hx.1))
  have h₂ : |(graph C i).g x| ≤ R :=
    (heights_bound C i V ht hR hV hx.2).trans (by nlinarith)
  have e : x = foot (graph C i) x + (graph C i).g x • (graph C i).e := by
    rw [foot,add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero]
  calc
    _ = ‖foot (graph C i) x + (graph C i).g x • (graph C i).e‖ := congrArg norm e
    _ ≤ ‖foot (graph C i) x‖+‖(graph C i).g x • (graph C i).e‖ := norm_add_le _ _
    _ = ‖foot (graph C i) x‖+|(graph C i).g x| := by
      rw [norm_smul,Real.norm_eq_abs,(graph C i).unit,mul_one]
    _ ≤ _ := add_le_add h₁ h₂

theorem equality_off_edges (op : IsOpen U) (regular : interior (closure U) = U)
    (V : Finset (E d)) {t R A : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hR : 0 < R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) (hA : ∀ z ∈ closure U, ‖z‖ ≤ A)
    (inside : Bool) (x : E d) (he : x ∉ edges C.F (A+R) (2*(t*R))) :
    actual (U:=U) V t inside x = counted C V t inside x := by
  let B := MultiLoss.exit (cut U inside) (V.image (fun v => t • v))
  by_cases hn : ‖x‖ ≤ A+R
  · by_cases hx : x ∈ B
    · obtain ⟨i,hi⟩ := exit_to_slab C op regular V ht hR hV hn he hx
      change B.indicator (fun _ => (1:ℝ)) x = _
      rw [indicator_of_mem hx,counted,Finset.sum_eq_single i]
      · exact (indicator_of_mem hi (fun _ : E d => (1:ℝ))).symm
      · intro j _ hj
        exact indicator_of_notMem
          (fun hm => hj (slab_unique C op regular V ht hR hV hn he hm hi)) (fun _ : E d => (1:ℝ))
      · intro h
        exact (h (Finset.mem_univ i)).elim
    · change B.indicator (fun _ => (1:ℝ)) x = _
      rw [indicator_of_notMem hx,counted]
      symm
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hm => hx (slab_to_exit C op regular V ht hR hV hn he hm)) _
  · have hnorm : x ∉ B := fun h => hn (exit_norm V ht.le ht' hR.le hV hA (inside:=inside) h)
    change B.indicator (fun _ => (1:ℝ)) x = _
    rw [indicator_of_notMem hnorm,counted]
    symm
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
      (fun hm => hn (slab_norm C op V ht.le ht' hR.le hV hA hm)) _

theorem point_error (op : IsOpen U) (regular : interior (closure U) = U)
    (V : Finset (E d)) {t R A : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hR : 0 < R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) (hA : ∀ z ∈ closure U, ‖z‖ ≤ A)
    (inside : Bool) (x : E d) :
    |actual (U:=U) V t inside x-counted C V t inside x| ≤
      (edges C.F (A+R) (2*(t*R))).indicator
        (fun _ => (1+(Fintype.card (Orientation C):ℝ))) x := by
  by_cases he : x ∈ edges C.F (A+R) (2*(t*R))
  · rw [indicator_of_mem he]
    have ht₁ : |actual (U:=U) V t inside x| ≤ 1 := by
      unfold actual MultiLoss.mark
      by_cases h : x ∈ MultiLoss.exit (cut U inside) (V.image (fun v => t • v)) <;> simp [h]
    have ht₂ : |counted C V t inside x| ≤ Fintype.card (Orientation C) := by
      unfold counted
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j : Orientation C, (1:ℝ) :=
          Finset.sum_le_sum fun j _ => by by_cases h : x ∈ slab C j V t inside <;> simp [h]
        _ = _ := by simp
    exact (abs_sub _ _).trans (add_le_add ht₁ ht₂)
  · rw [indicator_of_notMem he,equality_off_edges C op regular V ht ht' hR hV hA inside x he,
      sub_self,abs_zero]

theorem actual_measured (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (V : Finset (E d)) (t : ℝ) (inside : Bool) :
    MeasurableSet (MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) := by
  let D : Continuum.Band.Window (E d) := ⟨U,op.measurableSet,bnd⟩
  cases inside
  · exact WarmGain.measured D _
  · exact MultiLoss.measured D _

theorem actual_finite (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (V : Finset (E d)) (t : ℝ) (inside : Bool) :
    volume (MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) < ⊤ := by
  let D : Continuum.Band.Window (E d) := ⟨U,op.measurableSet,bnd⟩
  cases inside
  · exact WarmGain.gain_finite D _
  · exact (measure_mono (MultiLoss.exit_subset U _)).trans_lt (Continuum.Band.finite D)

theorem error_integral (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) (V : Finset (E d)) {t R A : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hR : 0 < R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) (hA : ∀ z ∈ closure U, ‖z‖ ≤ A)
    (inside : Bool) :
    |volume.real (MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) -
      (∑ i : Orientation C, volume.real (slab C i V t inside))| ≤
      (1+(Fintype.card (Orientation C):ℝ))*volume.real (edges C.F (A+R) (2*(t*R))) := by
  have m := actual_measured op bnd V t inside
  have ia : Integrable (actual (U:=U) V t inside) :=
    (integrable_indicator_iff m).mpr (integrableOn_const (actual_finite op bnd V t inside).ne)
  have ib (i : Orientation C) : Integrable ((slab C i V t inside).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff (slab_measurable C i V t inside)).mpr
      (integrableOn_const (slab_finite C op bnd i V t inside).ne)
  have ic : Integrable (counted C V t inside) := integrable_finsetSum Finset.univ (fun i _ => ib i)
  have edgeM := edges_measurable C.F (A+R) (2*(t*R))
  let k : ℝ := 1+(Fintype.card (Orientation C):ℝ)
  have e : Integrable ((edges C.F (A+R) (2*(t*R))).indicator (fun _ => k)) :=
    (integrable_indicator_iff edgeM).mpr
      (integrableOn_const (edges_finite C.F (A+R) (2*(t*R))))
  have actual_eq : (∫ x, actual (U:=U) V t inside x) =
      volume.real (MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) :=
    integral_indicator_one m
  have counted_eq : (∫ x, counted C V t inside x) =
      ∑ i : Orientation C, volume.real (slab C i V t inside) := by
    change (∫ x, ∑ i : Orientation C, (slab C i V t inside).indicator (fun _ => (1:ℝ)) x) = _
    rw [integral_finsetSum Finset.univ (fun i _ => ib i)]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (slab_measurable C i V t inside)
  rw [← actual_eq,← counted_eq,← integral_sub ia ic]
  have q := norm_integral_le_of_norm_le e (f := fun x => actual (U:=U) V t inside x-counted C V t inside x)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact point_error C op regular V ht ht' hR hV hA inside x)
  rw [integral_indicator_const k edgeM,smul_eq_mul,Real.norm_eq_abs,mul_comm] at q
  exact q

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.error_integral
