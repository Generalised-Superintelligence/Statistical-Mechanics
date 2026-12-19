module

public import Thermal.UniformMode
public import Mathlib.Analysis.PSeries
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The missing mass at the boundary of a cube

For any summable nonnegative kernel the average row sum on the open
cube approaches the full mass. The proof needs no first moment.
-/

@[expose] public section
open Finset Filter Topology
noncomputable section
namespace Thermal.Grid

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Box (d L : ℕ) := Fin d → Fin L
variable {d L : ℕ}

def loc (i : Box d L) : Site d := fun u => (i u).val
def matrix (f : Site d → ℝ) (L : ℕ) (i j : Box d L) := f (loc i - loc j)
def boundary (f : Site d → ℝ) (L : ℕ) :=
  Replica.shortfall (matrix f L) (∑' z, f z) / Fintype.card (Box d L)

lemma count (L : ℕ) : (Fintype.card (Box d L) : ℝ) = (L : ℝ)^d := by
  simp [Box]

lemma injective : Function.Injective (@loc d L) := by
  intro x y h
  funext u
  exact Fin.ext (Int.ofNat_inj.mp (congrFun h u))

def displacements (i : Box d L) : Finset (Site d) := univ.image (fun j : Box d L => loc i - loc j)

lemma row_sum (f : Site d → ℝ) (i : Box d L) :
    (∑ j, matrix f L i j) = ∑ z ∈ displacements i, f z := by
  symm
  apply sum_image
  intro x _ y _ h
  exact injective (sub_right_inj.mp h)

lemma row_le {f : Site d → ℝ} (pos : ∀ z, 0 ≤ f z)
    (summ : Summable f) (i : Box d L) : ∑ j, matrix f L i j ≤ ∑' z, f z := by
  rw [row_sum]
  exact summ.sum_le_tsum _ (fun z _ => pos z)

private def core {m : ℕ} (ok : 2*m ≤ L) (i : Box d (L-2*m)) : Box d L :=
  fun u => ⟨(i u).val + m, by have := (i u).isLt; omega⟩

private lemma core_inj {m : ℕ} (ok : 2*m ≤ L) : Function.Injective (core (d := d) ok) := by
  intro i j h
  funext u
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h u)))

def width (z : Site d) := univ.sup fun i => (z i).natAbs

private lemma core_mem {z : Site d} {m : ℕ} (hz : width z ≤ m) (ok : 2*m ≤ L)
    (i : Box d (L-2*m)) : z ∈ displacements (core ok i) := by
  have h (u : Fin d) : (z u).natAbs ≤ m :=
    (Finset.le_sup (f := fun k => (z k).natAbs) (mem_univ u)).trans hz
  let j : Box d L := fun u => ⟨(↑(i u).val + (m:ℤ) - z u).toNat, by
    have := h u
    have := (i u).isLt
    omega⟩
  refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
  funext u
  have := h u
  simp [loc, core, j]
  omega

private lemma core_lower {f : Site d → ℝ} (pos : ∀ z, 0 ≤ f z)
    (s : Finset (Site d)) (m : ℕ) (cut : ∀ z ∈ s, width z ≤ m)
    (ok : 2*m ≤ L) :
    ((L - 2*m : ℕ) : ℝ)^d * (∑ z ∈ s, f z) ≤ ∑ i, ∑ j, matrix f L i j := by
  let row := fun i => ∑ j, matrix f L i j
  calc
    _ = ∑ _i : Box d (L-2*m), ∑ z ∈ s, f z := by
      simp only [sum_const, card_univ, nsmul_eq_mul, count]
    _ ≤ ∑ i : Box d (L-2*m), row (core ok i) := by
      refine sum_le_sum fun i _ => ?_
      unfold row
      rw [row_sum]
      exact sum_le_sum_of_subset_of_nonneg
        (fun z hz => core_mem (cut z hz) ok i) (fun z _ _ => pos z)
    _ = ∑ i ∈ univ.image (core ok), row i := (sum_image (core_inj (d := d) ok).injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => pos _

private lemma ratio (m : ℕ) :
    Tendsto (fun L : ℕ => ((L-2*m : ℕ) : ℝ)^d / (L:ℝ)^d) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := ((2*m : ℕ) : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop)).pow d
  rw [sub_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2*m), eventually_gt_atTop 0] with L hL hpos
  rw [Nat.cast_sub hL]
  have pos : 0 < (L : ℝ) := by positivity
  rw [← div_pow]
  congr 1
  field_simp

theorem boundary_limit {f : Site d → ℝ} (pos : ∀ z, 0 ≤ f z)
    (summ : Summable f) : Tendsto (boundary f) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    apply Eventually.of_forall
    intro L
    exact hc.trans_le (div_nonneg (sum_nonneg (fun i _ => sub_nonneg.mpr
      (row_le pos summ i))) (by positivity))
  intro ε p
  let A := ∑' z, f z
  obtain ⟨s, hs⟩ : ∃ s : Finset (Site d), A-ε < ∑ z ∈ s, f z :=
    (summ.hasSum.eventually (lt_mem_nhds (sub_lt_self A p))).exists
  let m := s.sup width
  have ht := (ratio (d := d) m).mul_const (∑ z ∈ s, f z)
  rw [one_mul] at ht
  filter_upwards [eventually_ge_atTop (2*m), eventually_gt_atTop 0,
    ht.eventually (lt_mem_nhds hs)] with L hL hpos h
  have low := core_lower pos s m (fun _ hz => le_sup hz) hL
  have lp : 0 < (L:ℝ)^d := by positivity
  change A - ε < _ / _ * _ at h
  rw [div_mul_eq_mul_div, lt_div_iff₀ lp] at h
  unfold boundary Replica.shortfall
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, count, div_lt_iff₀ lp]
  unfold A at h
  linarith only [low, h]

end Thermal.Grid
#print axioms Thermal.Grid.boundary_limit
