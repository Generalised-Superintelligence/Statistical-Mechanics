module

public import Dipolar.Orbit

/-!
# Two-sided classification at every exchange

Stationarity transfers the one-sided description to each negative
origin. Uniqueness of the width and phase forces all these descriptions
to agree. No ergodicity assumption is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.LineSeries Dipolar.LineOptimum
open Dipolar.UniformRun Dipolar.LinePhase Dipolar.Orbit Dipolar.LineRigidity
namespace Dipolar.LineLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω ≃ᵐ Ω} {s : Ω → Bool} {x : Ω} {k : ℕ} {p : 0 < k} {y : Phase k}

/-- A complete two-sided sequence is specified by its future from every
nonpositive origin, using one consistent phase. -/
def orbit (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (p : 0 < k) (y : Phase k) : Set Ω :=
  {x | ∀ j : ℕ, (⇑T.symm)^[j] x ∈ phase T s p ((⇑(shift p).symm)^[j] y)}

def supported (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (A : ℕ → Prop) (x : Ω) :=
  ∃ (k : ℕ) (p : 0 < k) (y : Phase k), A k ∧ x ∈ orbit T s p y

theorem orbit_phase (u : x ∈ orbit T s p y) : x ∈ phase T s p y := u 0

theorem cover_orbit (u : x ∈ orbit T s p y) : x ∈ covered T s := by
  have a := u (y.1.val+1)
  have inv : LeftInverse (⇑(shift p).symm) (⇑(shift p)) := (shift p).symm_apply_apply
  have e := inv.iterate (y.1.val+1) (last p,!y.2)
  rw [from_last p _ _ y.1.isLt,Bool.not_not] at e
  rw [show (⇑(shift p).symm)^[y.1.val+1] y = (last p,!y.2) from e] at a
  have w := delay a
  have z : k - ((last p).val + 1) = 0 := by change k - (k-1+1) = 0; omega
  rw [z,iterate_zero_apply] at w
  exact mem_iUnion.mpr ⟨_,w⟩

theorem shift_back (pres : MeasurePreserving T μ μ) {P : Ω → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ j : ℕ, P ((⇑T.symm)^[j] x) :=
  ae_all_iff.mpr fun j => ((pres.symm T).iterate j).quasiMeasurePreserving.ae h

theorem consistent (u : x ∈ phase T s p y) {j : ℕ} {k' : ℕ} {q : 0 < k'} {z : Phase k'}
    (v : (⇑T.symm)^[j] x ∈ phase T s q z) :
    (⇑T.symm)^[j] x ∈ phase T s p ((⇑(shift p).symm)^[j] y) := by
  have inv : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
  have a := advance v j
  rw [inv.iterate j x] at a
  have eq := width_unique u a
  subst k'
  have b := phase_unique u a
  have rev : LeftInverse (⇑(shift p).symm) (⇑(shift p)) := (shift p).symm_apply_apply
  rw [b,rev.iterate j z]
  exact v

variable [IsProbabilityMeasure μ]

theorem cover_iff (T : Ω ≃ᵐ Ω) (ms : Measurable s) :
    μ.real (covered T s) = 1 ↔ ∀ᵐ x ∂μ, x ∈ covered T s := by
  have m : MeasurableSet (covered T s) :=
    MeasurableSet.iUnion fun j => (wall_meas T ms).preimage (T.symm.measurable.iterate j)
  rw [measureReal_def,ENNReal.toReal_eq_one_iff,ae_iff_measure_eq (p := fun x => x ∈ covered T s) m.nullMeasurableSet,measure_univ]
  rfl

theorem support_iff (pres : MeasurePreserving T μ μ) (ms : Measurable s) (A : ℕ → Prop) :
    (Rigid T s μ ∧ (∀ᵐ x ∂μ.restrict (wall T s), A (returnTime T (wall T s) x)) ∧
      μ.real (covered T s) = 1) ↔ ∀ᵐ x ∂μ, supported T s A x := by
  have m := wall_meas T ms
  rw [cover_iff T ms]
  constructor
  · rintro ⟨r,a,c⟩
    have w := (ae_restrict_iff' m).mp (((returnTime_pos_ae pres m).and r).and a)
    have f : ∀ᵐ x ∂μ, ∃ (k : ℕ) (p : 0 < k) (y : Phase k), A k ∧ x ∈ phase T s p y := by
      filter_upwards [c,shift_back pres w] with x hc hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      obtain ⟨⟨pos,reg⟩,ok⟩ := hw j hj
      have u := advance (from_wall pos reg) j
      have inv : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
      rw [inv.iterate j x] at u
      exact ⟨_,pos,_,ok,u⟩
    filter_upwards [f,shift_back pres f] with x a b
    obtain ⟨k,p,y,good,u⟩ := a
    refine ⟨k,p,y,good,fun j => ?_⟩
    obtain ⟨_,_,_,_,v⟩ := b j
    exact consistent u v
  · intro f
    have a := ae_restrict_of_ae (s := wall T s) f
    refine ⟨?_,?_,?_⟩
    · filter_upwards [a,ae_restrict_mem m] with x hx w
      obtain ⟨_,_,_,_,u⟩ := hx
      rw [duration (orbit_phase u) w]
      exact forced (orbit_phase u) w
    · filter_upwards [a,ae_restrict_mem m] with x hx w
      obtain ⟨_,_,_,ok,u⟩ := hx
      rwa [duration (orbit_phase u) w]
    · filter_upwards [f] with x hx
      obtain ⟨_,_,_,_,u⟩ := hx
      exact cover_orbit u

theorem classification {alt : Bool} {J : ℝ} {h : ℕ}
    (choice : band alt J h) (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    energy alt J T s μ = 2 * widthEnergy (Moments.D alt) J h ↔
      ∀ᵐ x ∂μ, supported T s (tie alt J h) x :=
  (minimum choice pres ms).2.2.2.trans (support_iff pres ms _)

omit [IsProbabilityMeasure μ] in
theorem measurable_orbit (T : Ω ≃ᵐ Ω) (ms : Measurable s) (p : 0 < k) (y : Phase k) :
    MeasurableSet (orbit T s p y) := by
  have m : ∀ z : Phase k, MeasurableSet (phase T s p z) := by
    intro z
    rw [phase,ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun
      (ms.comp (T.measurable.iterate n)) measurable_const
  rw [orbit,ofPred_forall]
  exact MeasurableSet.iInter fun j => (m _).preimage (T.symm.measurable.iterate j)

theorem preimage_eq (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (p : 0 < k) (y : Phase k) :
    T ⁻¹' orbit T s p (shift p y) = orbit T s p y := by
  ext x
  constructor
  · intro a j
    have b := (show T x ∈ orbit T s p (shift p y) from a) (j+1)
    rwa [iterate_succ_apply,iterate_succ_apply,T.symm_apply_apply,
      (shift p).symm_apply_apply] at b
  · intro a
    change T x ∈ orbit T s p (shift p y)
    intro j
    cases j with
    | zero => exact advance (orbit_phase a) 1
    | succ i =>
      rw [iterate_succ_apply,iterate_succ_apply,T.symm_apply_apply,(shift p).symm_apply_apply]
      exact a i

omit [IsProbabilityMeasure μ] in
theorem measure_shift (pres : MeasurePreserving T μ μ) (ms : Measurable s)
    (p : 0 < k) (y : Phase k) (n : ℕ) :
    μ (orbit T s p y) = μ (orbit T s p ((⇑(shift p))^[n] y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,← pres.measure_preimage
      (measurable_orbit T ms p (shift p ((⇑(shift p))^[n] y))).nullMeasurableSet,preimage_eq]

omit [IsProbabilityMeasure μ] in
/-- Each of the 2k translates carries exactly the same mass. -/
theorem uniform (pres : MeasurePreserving T μ μ) (ms : Measurable s)
    (p : 0 < k) (y z : Phase k) : μ (orbit T s p y) = μ (orbit T s p z) := by
  have all (b : Bool) : μ (orbit T s p (last p,b)) = μ (orbit T s p (last p,!b)) := by
    have e := measure_shift pres ms p (last p,b) ((last p).val+1)
    rw [from_last p b _ (last p).isLt] at e
    exact e
  have rep (w : Phase k) : μ (orbit T s p (last p,false)) = μ (orbit T s p w) := by
    have e := measure_shift pres ms p (last p,!w.2) (w.1.val+1)
    rw [from_last p _ _ w.1.isLt,Bool.not_not] at e
    refine Eq.trans ?_ e
    cases w.2
    · exact all false
    · rfl
  exact (rep y).symm.trans (rep z)

def frozen (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (x : Ω) :=
  ∀ j : ℕ, s ((⇑T)^[j] x) = s x ∧ s ((⇑T.symm)^[j] x) = s x

omit [IsProbabilityMeasure μ] in
theorem no_walls (pres : MeasurePreserving T μ μ) (s : Ω → Bool) :
    μ (wall T s) = 0 ↔ ∀ᵐ x ∂μ, frozen T s x := by
  constructor
  · intro z
    have a : ∀ᵐ x ∂μ, s x = s (T x) := ae_iff.mpr z
    have b : ∀ᵐ x ∂μ, ∀ j : ℕ, s ((⇑T)^[j] x) = s (T ((⇑T)^[j] x)) :=
      ae_all_iff.mpr fun j => (pres.iterate j).quasiMeasurePreserving.ae a
    filter_upwards [b,shift_back pres a] with x f g
    intro j
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      have u := g (j+1)
      rw [iterate_succ_apply',T.apply_symm_apply] at u
      rw [iterate_succ_apply',iterate_succ_apply']
      exact ⟨(f j).symm.trans ih.1,u.trans ih.2⟩
  · intro f
    have a : ∀ᵐ x ∂μ, s x = s (T x) := f.mono fun _ h => (h 1).1.symm
    exact ae_iff.mp a

theorem frozen_iff {J : ℝ} (high : Moments.threshold ≤ J) (pres : MeasurePreserving T μ μ)
    (ms : Measurable s) :
    energy true J T s μ = 0 ↔ ∀ᵐ x ∂μ, frozen T s x :=
  (saturation high pres ms).2.trans (no_walls pres s)

end Dipolar.LineLaw
