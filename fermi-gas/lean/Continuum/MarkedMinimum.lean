module

public import Continuum.MarkedPartitions
public import Continuum.ThresholdMinimum

/-!
# The marked partition formula at all frequencies

Every ordered partition with the marked label in its last block gives
one expected minimum of independent logistic thresholds. The integral
of the signed sum vanishes, including at zero and at repeated shifts.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.OrderedBlocks Continuum.LogisticLaw
open Continuum.ThresholdMinimum Continuum.MarkedPartitions
namespace Continuum.MarkedMinimum

variable {ι : Type*} (u : ι → ℝ) (l : List (Finset ι))

/-- The first endpoint, zero, is also the terminal value of a closed walk. -/
def vertex (i : Fin (l.length+1)) : ℝ :=
  (l.take i.val).foldl (fun p b => shift u b p) 0

theorem fold (p : ℝ) :
    l.foldl (fun x b => shift u b x) p =
      p + (l.map fun b => ∑ i ∈ b, u i).sum := by
  induction l generalizing p with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, shift, add_assoc]

theorem vertex_eq (i : Fin (l.length+1)) :
    vertex u l i = ((l.take i.val).map fun b => ∑ j ∈ b, u j).sum := by
  rw [vertex,fold,zero_add]

theorem continuous_vertices : Continuous (fun v : ι → ℝ => vertex v l) := by
  apply continuous_pi
  intro i
  simp_rw [vertex_eq]
  generalize l.take i.val = t
  induction t with
  | nil => simp; fun_prop
  | cons b t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (continuous_finsetSum _ fun j _ => continuous_apply j).add ih

theorem levels_eq (p : ℝ) :
    levels u p l = List.ofFn (fun i : Fin (l.length+1) => p+vertex u l i) := by
  apply List.ext_getElem
  · simp [levels]
  intro i a b
  simp only [levels,List.getElem_scanl,List.getElem_ofFn,fold,vertex_eq]

theorem weight_eq (p : ℝ) :
    weight u p l = ∏ i, occupation (p+vertex u l i) := by
  rw [weight,levels_eq,List.map_ofFn,List.prod_ofFn]
  rfl

def value := expected (vertex u l)

theorem one :
    Integrable (fun p => weight u p l - occupation p) ∧
    (∫ p, weight u p l - occupation p) = value u l - ∫ x, x ∂law := by
  simp_rw [weight_eq]
  exact centered (vertex u l)

variable [DecidableEq ι] (s : Finset ι)

def total (s : Finset ι) (u : ι → ℝ) := ∑ l ∈ chains s, sign l * value u l

theorem reduce (h : s.Nonempty) :
    total s u = ∫ p, response u s p := by
  simp_rw [← signed_difference s u _ h]
  rw [integral_finsetSum _ (fun l _ => (one u l).1.const_mul (sign l))]
  simp_rw [integral_const_mul,fun l => (one u l).2,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,signed_count,ite_eq_right h.ne_empty,zero_mul,sub_zero]
  rfl

theorem continuous_total : Continuous (total s) := by
  exact continuous_finsetSum (chains s) fun l _ =>
    continuous_const.mul (ThresholdMinimum.continuous.comp (continuous_vertices l))

theorem higher (h : 2 ≤ s.card) : total s u = 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have e (v : ι → ℝ) (q : v i ≠ 0) : total s v = 0 := by
    rw [reduce v s ⟨i,hi⟩,EdgeCancellation.higher v s h ⟨i,hi,q⟩]
  by_cases q : u i = 0
  · let v (x : ℝ) (j : ι) := u j+x
    have w : Continuous v := continuous_pi fun j => continuous_const.add continuous_id
    have k : Tendsto (fun x => total s (v x)) (𝓝[>] (0:ℝ)) (𝓝 (total s u)) := by
      have L := ((continuous_total s).comp w).continuousWithinAt (x := 0) (s := Set.Ioi 0)
      simpa [ContinuousWithinAt,Function.comp_def,v] using L
    apply tendsto_nhds_unique k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have z : 0 < x := hx
    exact (e (v x) (by simp [v,q,z.ne'])).symm
  exact e u q

end Continuum.MarkedMinimum
