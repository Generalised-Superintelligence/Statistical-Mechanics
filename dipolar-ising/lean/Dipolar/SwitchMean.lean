module

public import Dipolar.WallSwitch
public import Dipolar.LineSeries

/-!
# Charging a switch to a stationary line

The wall process uses the unnormalized restriction of the spin law.
Adding two adjacent inequalities leaves the potential at the first
and third wall. Those integrals agree, even if the wall density is zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.WallShift Dipolar.LineRigidity Dipolar.WallSwitch Dipolar.SpinEnergy

namespace Dipolar.SwitchMean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  {W : Set Ω} {s : Ω → Bool} {q : ℝ}

theorem measurable_event (t : Measurable T) (w : MeasurableSet W) (H : ℕ) :
    MeasurableSet (event T W H) := by
  have h (i : ℕ) : MeasurableSet (returnPiece T W i) := by
    rw [show returnPiece T W i = returnTime T W ⁻¹' {i+1} by ext; exact piece_iff]
    exact measurable_returnTime t w (measurableSet_singleton _)
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (h i).inter ((h i).preimage (t.iterate _)).compl

theorem shift_mean {f : Ω → ℝ} (p : MeasurePreserving T μ μ) (g : Integrable f μ) :
    Integrable (fun x => f (T x)) μ ∧ (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  have l : Integrable f (Measure.map T μ) := by rwa [p.map_eq]
  refine ⟨(integrable_map_measure l.aestronglyMeasurable p.measurable.aemeasurable).mp l,?_⟩
  rw [← integral_map p.measurable.aemeasurable l.aestronglyMeasurable,p.map_eq]

theorem uniform {f : Ω → ℝ} [IsFiniteMeasure μ] (m : Measurable f)
    (u : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ := by
  refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (u x).1]
  exact (u x).2

theorem average {f g : Ω → ℝ} [IsFiniteMeasure μ] (τ : Ω → Ω)
    (u : MeasurePreserving τ μ μ) (a : Integrable f μ) (b : Integrable g μ)
    (v : MeasurableSet W) (c : ℝ)
    (e : ∀ᵐ x ∂μ, W.indicator (fun _ => c) x ≤
      32 * (f x + f (τ x) - (g (τ (τ x)) - g x))) :
    μ.real W * c ≤ 64 * ∫ x, f x ∂μ := by
  obtain ⟨i,r⟩ := shift_mean u a
  obtain ⟨j,t⟩ := shift_mean (u.comp u) b
  have y := integral_mono_ae ((integrable_const c).indicator v)
    (((a.add i).sub (j.sub b)).const_mul 32) e
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] at y
  have m : Integrable (fun x => f x + f (τ x)) μ := a.add i
  have n : Integrable (fun x => g (τ (τ x)) - g x) μ := j.sub b
  change Integrable (fun x => g (τ (τ x))) μ at j
  rw [integral_indicator_const _ v,smul_eq_mul,integral_const_mul,
    integral_sub m n,integral_add a i,integral_sub j b,r] at y
  simp only [Function.comp_apply] at t
  linarith only [y,t]

def z (T : Ω → Ω) (s : Ω → Bool) (q : ℝ) (x : Ω) := agreement T s q (T x)

omit [MeasurableSpace Ω] in
theorem bounded (p : 0 < q) (w : q < 1) (T : Ω → Ω) (s : Ω → Bool) (x : Ω) :
    0 ≤ z T s q x ∧ z T s q x ≤ 1 := agreement_bounds p w _

theorem measurable_z (ht : Measurable T) (hs : Measurable s) (q : ℝ) :
    Measurable (z T s q) := by
  have r : Measurable (agreement T s q) := by
    unfold agreement
    refine measurable_const.mul (Measurable.tsum fun n => measurable_const.mul ?_)
    exact measurable_const.piecewise (measurableSet_eq_fun hs (hs.comp (ht.iterate n)))
      measurable_const
  exact r.comp ht

omit [MeasurableSpace Ω] in
theorem recurrence {x : Ω} (p : 0 < q) (w : q < 1) (e : 0 < returnTime T (wall T s) x) :
    z T s q x = 1 - q ^ returnTime T (wall T s) x * z T s q (nextWall T (wall T s) x) := by
  obtain ⟨_,l⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  exact on_piece p w (piece_iff.mpr l)

theorem reference_int [IsFiniteMeasure μ] {h : Ω → ℕ} (m : Measurable h) (p : 0 < q) :
    Integrable (fun x => 1 / (1+q^h x)) μ := by
  apply uniform (by fun_prop)
  intro x
  exact ⟨by positivity,div_le_self zero_le_one (by linarith only [pow_nonneg p.le (h x)])⟩

theorem z_int [IsFiniteMeasure μ] (t : Measurable T) (a : Measurable s)
    (p : 0 < q) (w : q < 1) : Integrable (z T s q) μ :=
  uniform (measurable_z t a q) (bounded p w _ _)

theorem cost_bound [IsFiniteMeasure μ] (t : MeasurePreserving T μ μ)
    (b : MeasurableEmbedding T) (a : Measurable s) (p : 0 < q) (w : q < 1) (H : ℕ) :
    let h := returnTime T (wall T s)
    μ.real (event T (wall T s) H) * ((1-q)*(q^(2*H)*(1-q)^2)) ≤
      64 * ∫ x in wall T s, (1/(1+q^h x) - z T s q x) ∂μ := by
  intro h
  let ν := μ.restrict (wall T s)
  let τ := nextWall T (wall T s)
  let g := z T s q
  have hw : MeasurableSet (wall T s) := (measurableSet_eq_fun a (a.comp t.measurable)).compl
  have hv := measurable_event t.measurable hw H
  have l : event T (wall T s) H ⊆ wall T s := fun _ e => (WallSwitch.read e).1
  have c : ν.real (event T (wall T s) H) = μ.real (event T (wall T s) H) := by
    rw [Measure.real,show ν = μ.restrict (wall T s) from rfl,Measure.restrict_apply hv,
      inter_eq_left.mpr l]
    rfl
  have zt : Integrable (fun x => wallPotential (g x)) ν := by
    have mg : Measurable g := measurable_z t.measurable a q
    apply uniform (by unfold wallPotential; fun_prop)
    intro x
    obtain ⟨u,v⟩ := bounded p w T s x
    unfold wallPotential g
    constructor <;> nlinarith only [u,v,sq_nonneg (z T s q x)]
  have i : Integrable (fun x => 1/(1+q^h x) - g x) ν :=
    (reference_int (measurable_returnTime t.measurable hw) p).sub
      (z_int t.measurable a p w)
  rw [← c]
  have pres : MeasurePreserving τ ν ν := nextWall_measurePreserving t b hw
  apply average τ pres i zt hv
  have k : ∀ᵐ x ∂ν, 0 < h x := returnTime_pos_ae t hw
  filter_upwards [k,pres.quasiMeasurePreserving.ae k] with x r s₁
  have m : g x = 1-q^h x*g (τ x) := recurrence p w r
  have n : g (τ x) = 1-q^h (τ x)*g (τ (τ x)) := recurrence p w s₁
  have u (j : ℕ) (f : 0 < j) : 0 ≤ q^j ∧ q^j ≤ q := by
    refine ⟨pow_nonneg p.le _,?_⟩
    simpa using pow_le_pow_of_le_one p.le w.le (show 1 ≤ j from f)
  have d := WallSwitch.local_bound (u _ r) (u _ s₁) w m n
  have e := run_identity _ _ _ (by positivity) m
  have f := run_identity _ _ _ (by positivity) n
  have y : (event T (wall T s) H).indicator
      (fun _ => (1-q)*(q^(2*H)*(1-q)^2)) x ≤ (1-q)*(q^h x-q^h (τ x))^2 := by
    by_cases j : x ∈ event T (wall T s) H
    · rw [indicator_of_mem j]
      obtain ⟨_,m₁,m₂⟩ := WallSwitch.read j
      exact mul_le_mul_of_nonneg_left (separated p w m₁ m₂) (sub_nonneg.mpr w.le)
    · rw [indicator_of_notMem j]
      exact mul_nonneg (sub_nonneg.mpr w.le) (sq_nonneg _)
  linarith only [d,e,f,y]

end Dipolar.SwitchMean
