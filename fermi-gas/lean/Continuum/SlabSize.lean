module

public import Continuum.TangentTiles

/-!
# Packing parallel translates of a slab inside a ball
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric InnerProductSpace
open scoped Classical ENNReal InnerProductSpace
namespace Continuum.SlabSize

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ν : E} {r s t : ℝ}

def slab (ν : E) (s t r : ℝ) := {x : E | ‖x‖ ≤ r ∧ |⟪ν,x⟫_ℝ - s| ≤ t}

def shift (ν : E) (t : ℝ) (i : ℕ) := (3*(i:ℝ)*t) • ν

omit [FiniteDimensional ℝ E] in
theorem measurable (ν : E) (s t r : ℝ) : MeasurableSet (slab ν s t r) :=
  by
    change MeasurableSet ({x : E | ‖x‖ ≤ r} ∩ {x : E | |⟪ν,x⟫_ℝ - s| ≤ t})
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)

theorem finite (ν : E) (s t r : ℝ) : volume (slab ν s t r) < ∞ := by
  refine lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := (0:E)) (r := r))
  exact fun x p => mem_closedBall.mpr ((dist_zero_right x).le.trans p.1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem separate (p : ‖ν‖ = 1) (q : 0 < t) {x : E} {i j : ℕ}
    (a : x + shift ν t i ∈ slab ν s t r) (b : x + shift ν t j ∈ slab ν s t r) :
    i = j := by
  obtain ⟨u,v⟩ := abs_le.mp a.2
  obtain ⟨w,z⟩ := abs_le.mp b.2
  simp only [shift,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    p,one_pow,mul_one] at u v w z
  rcases lt_trichotomy i j with l|l|l
  · have o : (i:ℝ)+1 ≤ j := by exact_mod_cast l
    nlinarith
  · exact l
  have o : (j:ℝ)+1 ≤ i := by exact_mod_cast l
  nlinarith

theorem copies (p : ‖ν‖ = 1) (q : 0 < t) (s : ℝ) (n : ℕ)
    (h : ∀ i ∈ Finset.range n, 3*(i:ℝ)*t ≤ r) :
    (n:ℝ) * volume.real (slab ν s t r) ≤ volume.real (closedBall (0:E) (2*r)) := by
  let U := slab ν s t r
  let A (i : ℕ) := (fun x => x + shift ν t i) ⁻¹' U
  have m (i) : MeasurableSet (A i) := (measurable ν s t r).preimage (by fun_prop)
  have z (i) : volume (A i) = volume U := measure_preimage_add_right _ _ _
  have w : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ e
    exact disjoint_left.mpr fun _ u v => e (separate p q u v)
  have k : (⋃ i ∈ Finset.range n, A i) ⊆ closedBall (0:E) (2*r) := by
    intro x t'
    obtain ⟨i,g,f⟩ := mem_iUnion₂.mp t'
    have l : x + shift ν t i ∈ U := f
    have b : ‖shift ν t i‖ ≤ r := by
      rw [shift,norm_smul,p,mul_one,Real.norm_of_nonneg (by positivity)]
      exact h i g
    rw [mem_closedBall,dist_zero_right]
    have a := norm_sub_le (x+shift ν t i) (shift ν t i)
    rw [add_sub_cancel_right] at a
    linarith [l.1]
  have e := measureReal_mono (μ := volume) k measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset w (fun i _ => m i)
    (fun i _ => (z i).trans_ne (finite _ _ _ _).ne)] at e
  simpa only [Measure.real,z,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using e

theorem bound (p : ‖ν‖ = 1) (q : 0 < t) (d : 1 ≤ r) (s : ℝ) :
    volume.real (slab ν s t r) ≤
      3*t * ((2*r)^Module.finrank ℝ E * volume.real (ball (0:E) 1)) := by
  let n := ⌊r/(3*t)⌋₊
  have u : 0 < r := zero_lt_one.trans_le d
  have h (i) (j : i ∈ Finset.range (n+1)) : 3*(i:ℝ)*t ≤ r := by
    have l : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp j)
    have k := (le_div_iff₀ (by positivity : 0 < 3*t)).mp (l.trans (Nat.floor_le (by positivity)))
    linarith
  have w : r < ((n:ℝ)+1)*(3*t) :=
    (div_lt_iff₀ (by positivity : 0 < 3*t)).mp (Nat.lt_floor_add_one _)
  have e := copies p q s (n+1) h
  rw [Measure.addHaar_real_closedBall _ _ (by positivity),Nat.cast_add,Nat.cast_one] at e
  calc
    _ ≤ ((n:ℝ)+1)*(3*t)*volume.real (slab ν s t r) :=
      le_mul_of_one_le_left measureReal_nonneg (d.trans w.le)
    _ = 3*t*(((n:ℝ)+1)*volume.real (slab ν s t r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

end Continuum.SlabSize
