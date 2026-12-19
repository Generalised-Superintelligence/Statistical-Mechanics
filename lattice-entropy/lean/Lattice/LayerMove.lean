module

public import Lattice.RootCost

/-!
# Changing the root of a boundary pattern
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.LocalRule (view)
open Lattice.RootBits Lattice.RootMix Lattice.RootMark Lattice.RootLayer
open Lattice.RootNormal (height)
attribute [local instance] Lattice.RootLimit.state_borel
namespace Lattice.LayerMove

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}

def move (h : d → ℤ) (z : Layer d) : Layer d := (z.1,fun i => z.2 (h+i))

def live (h : d → ℤ) : Set (State X d) := {z | h ∈ bits z.2.2.2}

omit [Fintype d] in
theorem move_cont (h : d → ℤ) : Continuous (move h) := by
  exact continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_apply _).comp continuous_snd)

omit [Fintype d] [BorelSpace X] [CompactSpace X] [MetricSpace X] in
theorem live_meas (h : d → ℤ) : MeasurableSet (live (X := X) h) :=
  measurableSet_eq_fun ((measurable_pi_apply h).comp
    ((measurable_snd.comp measurable_snd).comp measurable_snd)) measurable_const

omit [Fintype d] [BorelSpace X] [MeasurableSpace X] [CompactSpace X] in
theorem test_cont {g : Layer d → ℝ} (c : Continuous g) (cp : Continuous p)
    (h : d → ℤ) : Continuous ((live (X := X) h).indicator (g ∘ proj p)) := by
  have base := c.comp (cp.comp continuous_fst |>.prodMk
    (continuous_fst.comp (continuous_snd : Continuous (Prod.snd : State X d → _))))
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases b : z ∈ live h
  · rw [ContinuousAt,indicator_of_mem b]
    refine (base.tendsto z).congr' ?_
    filter_upwards [read (P := fun z : State X d => z.2.2.2) (by fun_prop) z h] with y hy
    exact (indicator_of_mem (show y ∈ live h from hy.trans b) _).symm
  · rw [ContinuousAt,indicator_of_notMem b]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [read (P := fun z : State X d => z.2.2.2) (by fun_prop) z h] with y hy
    exact indicator_of_notMem (show y ∉ live h from fun k => b (hy.symm.trans k)) _

omit [Fintype d] in
theorem view_move (E : Finset (d → ℤ)) (m h : d → ℤ) (x : d → ℝ) :
    move h (x,encode (view m E)) = (x,encode (view (m+h) E)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  change (h+i ∈ bits (encode (view m E))) ↔ (i ∈ bits (encode (view (m+h) E)))
  rw [decode,decode]
  simp [view,add_assoc]

theorem biject (V : Finset (d → ℤ)) (h : d → ℤ) (G : (d → ℤ) → ℝ) :
    (∑ m ∈ V, if m + -h ∈ V then G m else 0) =
      ∑ m ∈ V, if m+h ∈ V then G (m+h) else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  apply Finset.sum_bij' (fun m _ => m + -h) (fun m _ => m+h)
  · intro m hm
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨b,by simpa using a⟩
  · intro m hm
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨b,by simpa using a⟩
  · intros; simp
  · intros; simp
  · intros; simp

open Lattice.ConvexSample (sites)
open Lattice.Rescale Lattice.Crystal

/-- For a finite sample the prescribed pattern is independent of the
auxiliary uniform shift. Only pairs of active roots enter the sum. -/
theorem tally (b : Frame bnd X) (op : IsOpen D) (cp : Continuous p)
    {g : Layer d → ℝ} (c : Continuous g) (h : d → ℤ) :
    (∫ z, (live h).indicator (g ∘ proj p) z ∂(mix b : Measure (State X d))) =
      areaInv d b.L * ∑ m ∈ b.V, if m+h ∈ b.V then
        g (p (b.mark m),encode (view m (sites bnd b.L b.θ))) else 0 := by
  rw [integrate b op (test_cont c cp h)]
  congr 1
  have eval (m : d → ℤ) (u : d → ℝ) :
      (live h).indicator (g ∘ proj p) (atom b m u) =
        if m+h ∈ b.V then g (p (b.mark m),encode (view m (sites bnd b.L b.θ))) else 0 := by
    have w : atom b m u ∈ live h ↔ m+h ∈ b.V := by
      simp [live,atom,encode,view]
    by_cases q : m+h ∈ b.V
    · rw [ite_eq_left q,indicator_of_mem (w.mpr q)]; rfl
    rw [ite_eq_right q,indicator_of_notMem (mt w.mp q)]
  simp_rw [eval]
  rw [integral_const,probReal_univ,one_smul]

theorem estimate (b : Frame bnd X) (op : IsOpen D) (cp : Continuous p)
    {g : Layer d → ℝ} (c : Continuous g) (h : d → ℤ)
    {ε : ℝ} (e : 0 < ε)
    (small : ∀ m ∈ b.V, m+h ∈ b.V → ∀ P : Pattern d,
      |g (p (b.mark (m+h)),P) - g (p (b.mark m),P)| ≤ ε) :
    |(∫ z, (live (-h)).indicator (g ∘ proj p) z ∂(mix b : Measure (State X d))) -
      ∫ z, (live h).indicator ((g ∘ move h) ∘ proj p) z ∂(mix b : Measure (State X d))| ≤
        areaInv d b.L * b.V.card * ε := by
  rw [tally b op cp c,tally b op cp (c.comp (move_cont h)),biject,
    ← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_nonneg (ShiftTrace.area_nonnegative b.large),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ShiftTrace.area_nonnegative b.large)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (show ∑ _m ∈ b.V, ε ≤ (b.V.card:ℝ) * ε by simp)
  apply Finset.sum_le_sum
  intro m hm
  by_cases k : m+h ∈ b.V
  · simp only [ite_eq_left k,Function.comp_apply,view_move]
    exact small m hm k _
  · simp [k,e.le]

theorem balance (l : Limit a p ν C) {g : Layer d → ℝ}
    (c : Continuous g) (h : d → ℤ) :
    (∫ z, (live (-h)).indicator (g ∘ proj p) z ∂(ν : Measure (State X d))) =
      ∫ z, (live h).indicator ((g ∘ move h) ∘ proj p) z ∂(ν : Measure (State X d)) := by
  have cp := l.iso.continuous
  have lim := ((RootCompact.weak l.weak (test_cont c cp (-h))).sub
    (RootCompact.weak l.weak (test_cont (c.comp (move_cont h)) cp h))).abs
  let w : C(X × Pattern d,ℝ) := ⟨fun z => g (p z.1,z.2),c.comp
    ((cp.comp continuous_fst).prodMk continuous_snd)⟩
  apply sub_eq_zero.mp
  apply RootBorel.tiny (C := C)
  intro ε he
  obtain ⟨δ,hδ,k⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w.curry.continuous) ε he
  apply le_of_tendsto lim
  filter_upwards [slow l.toPositioned h δ hδ] with i hi
  refine (estimate _ l.op cp c h he ?_).trans (mul_le_mul_of_nonneg_right (l.card i) he.le)
  intro m hm hm' P
  have t := (ContinuousMap.dist_apply_le_dist P).trans (k (hi m hm hm')).le
  rw [dist_comm,Real.dist_eq] at t
  exact t

#print axioms balance

/-- Count oriented pairs first by their heads, then by their tails.
Translation becomes exact in the weak limit. -/
theorem transport (l : Limit a p ν C) (h : d → ℤ) :
    ((ν : Measure (State X d)).restrict (live (-h))).map (proj p) =
      (((ν : Measure (State X d)).restrict (live h)).map (proj p)).map (move h) := by
  have m := proj_meas l.iso.continuous.measurable
  have n := (move_cont h).measurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [Measure.map_map n m,integral_map m.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (n.comp m).aemeasurable g.continuous.aestronglyMeasurable,
    ← integral_indicator (live_meas (-h)),← integral_indicator (live_meas h)]
  exact balance l g.continuous h

#print axioms transport

end Lattice.LayerMove
