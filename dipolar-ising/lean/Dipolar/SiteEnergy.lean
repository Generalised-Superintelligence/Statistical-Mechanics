module

public import Dipolar.LineLaw

/-!
# Site average in the line lemma

A wall at bond zero precedes the run containing site one. The inverse
shift in the definition of the run at the origin accounts for this
offset. Zero encodes the infinite run, whose relative energy is zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set Topology
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.WallAverage Dipolar.LineSeries
open Dipolar.LineOptimum Dipolar.LineLaw Dipolar.LineRigidity Dipolar.Orbit
open Dipolar.PhysicalLine Dipolar.Moments
namespace Dipolar.SiteEnergy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω ≃ᵐ Ω} {s : Ω → Bool}

def atOrigin (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (x : Ω) :=
  siteLength T (wall T s) (T.symm x)

variable (alt : Bool) (J : ℝ)

def average (T : Ω ≃ᵐ Ω) (s : Ω → Bool) (μ : Measure Ω) :=
  ∫ x, 2 * widthEnergy (D alt) J (atOrigin T s x) ∂μ

theorem vanishes : Tendsto (widthEnergy (D alt) J) atTop (𝓝 0) := by
  have lim := ((tendsto_const_nhds (x := J)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).sub (data alt).sublinear
  change Tendsto (fun n : ℕ => (J - D alt n) / n) atTop (𝓝 0)
  simpa only [D,sub_div,sub_zero] using lim

theorem integrable [IsFiniteMeasure μ] {g : Ω → ℕ} (mg : Measurable g) :
    Integrable (fun x => widthEnergy (D alt) J (g x)) μ := by
  obtain ⟨C,hC⟩ := (vanishes alt J).norm.bddAbove_range
  refine (integrable_const C).mono' ((measurable_of_countable (widthEnergy (D alt) J)).comp
    mg).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => hC (mem_range_self (g x))

theorem site_average [IsProbabilityMeasure μ] (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    average alt J T s μ =
      2 * J * μ.real (wall T s) - 2 * ∫ x in wall T s, D alt (returnTime T (wall T s) x) ∂μ := by
  let W := wall T s
  let g := widthEnergy (D alt) J
  let H := siteLength T W
  let h := returnTime T W
  let ν := μ.restrict W
  have m := wall_meas T ms
  have mh : Measurable h := measurable_returnTime T.measurable m
  have id : Integrable (fun y => D alt (h y)) ν := D_integrable alt mh (kac pres m).1
  have e : (fun x => (h x:ℝ) * g (h x)) =ᵐ[ν] fun x => J - D alt (h x) := by
    filter_upwards [returnTime_pos_ae pres m] with x pos
    have p : 0 < (h x:ℝ) := by exact_mod_cast pos
    exact mul_div_cancel₀ _ p.ne'
  have i : Integrable (fun x => (h x:ℝ) * g (h x)) ν :=
    ((integrable_const J).sub id).congr e.symm
  have w : (∫ x in covered T s, g (H x) ∂μ) = ∫ x, (h x:ℝ) * g (h x) ∂ν :=
    wall_to_past_site_integral T pres m g
      (integrable alt J (measurable_siteLength T.measurableEmbedding m)) i
  have z : ∀ x ∉ covered T s, g (H x) = 0 := by
    intro x nx
    have ne : ¬∃ n, x ∈ runSites T W n := by
      rintro ⟨n,hn⟩
      obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hn
      apply nx
      have inv : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
      exact mem_iUnion.mpr ⟨j.val,show (⇑T.symm)^[j.val] ((⇑T)^[j.val] y) ∈ W by
        rw [inv.iterate j.val y]; exact hy.1⟩
    simp [g,H,siteLength,ne,widthEnergy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z,integral_congr_ae e,
    integral_sub (integrable_const _) id,integral_const,smul_eq_mul] at w
  have vol : ν.real univ = μ.real W := by simp [ν,measureReal_def]
  rw [vol] at w
  change (∫ x, 2 * g (H (T.symm x)) ∂μ) = 2 * J * μ.real W - 2 * ∫ x, D alt (h x) ∂ν
  rw [integral_const_mul,(pres.symm T).integral_comp' (fun x => g (H x)),w]
  ring

theorem invariant_cover [IsFiniteMeasure μ] (pres : MeasurePreserving T μ μ) (ms : Measurable s)
    (j : ℕ) : ∀ᵐ x ∂μ, x ∈ covered T s ↔ (⇑T)^[j] x ∈ covered T s := by
  have m : MeasurableSet (covered T s) :=
    MeasurableSet.iUnion fun k => (wall_meas T ms).preimage (T.symm.measurable.iterate k)
  have sub : covered T s ⊆ ((⇑T)^[j]) ⁻¹' covered T s := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have inv : LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
    change (⇑T)^[j] x ∈ covered T s
    refine mem_iUnion.mpr ⟨k+j,?_⟩
    rw [mem_preimage,iterate_add_apply,inv.iterate j x]
    exact hk
  have e := ae_eq_of_subset_of_measure_ge sub
    ((pres.iterate j).measure_preimage m.nullMeasurableSet).le m.nullMeasurableSet (measure_ne_top μ _)
  exact e

theorem rigidity_iff [IsFiniteMeasure μ] (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    Rigid T s μ ↔ ∀ᵐ x ∂μ, frozen T s x ∨ supported T s (fun _ => True) x := by
  have m := wall_meas T ms
  constructor
  · intro r
    have w := (ae_restrict_iff' m).mp ((returnTime_pos_ae pres m).and r)
    have f : ∀ᵐ x ∂μ, x ∈ covered T s →
        ∃ (k : ℕ) (p : 0 < k) (y : UniformRun.Phase k), x ∈ phase T s p y := by
      filter_upwards [shift_back pres w] with x hw
      intro c
      obtain ⟨j,hj⟩ := mem_iUnion.mp c
      obtain ⟨pos,reg⟩ := hw j hj
      have u := advance (from_wall pos reg) j
      have inv : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
      rw [inv.iterate j x] at u
      exact ⟨_,pos,_,u⟩
    have future := ae_all_iff.mpr (invariant_cover pres ms)
    have past : ∀ᵐ x ∂μ, ∀ j : ℕ, (⇑T.symm)^[j] x ∈ covered T s ↔ x ∈ covered T s := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [((pres.symm T).iterate j).quasiMeasurePreserving.ae
        (invariant_cover pres ms j)] with x a
      have inv : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
      rwa [inv.iterate j x] at a
    filter_upwards [f,shift_back pres f,future,past] with x a b c d
    by_cases hx : x ∈ covered T s
    · right
      obtain ⟨k,p,y,u⟩ := a hx
      refine ⟨k,p,y,trivial,fun j => ?_⟩
      obtain ⟨_,_,_,v⟩ := b j ((d j).mpr hx)
      exact consistent u v
    · left
      have e (z : Ω) (hz : z ∉ covered T s) : s z = s (T z) :=
        of_not_not fun w => hz (mem_iUnion.mpr ⟨0,w⟩)
      intro j
      induction j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j ih =>
        have fwd := e _ (mt (c j).mpr hx)
        have rev := e _ (mt (d (j+1)).mp hx)
        rw [iterate_succ_apply',T.apply_symm_apply] at rev
        rw [iterate_succ_apply',iterate_succ_apply']
        exact ⟨fwd.symm.trans ih.1,rev.trans ih.2⟩
  · intro f
    filter_upwards [ae_restrict_of_ae f, ae_restrict_mem m] with x hx hxw
    rcases hx with z|⟨_,_,_,_,a⟩
    · exact (hxw (z 1).1.symm).elim
    · rw [duration (orbit_phase a) hxw]
      exact forced (orbit_phase a) hxw

/-- The line lemma, with energies measured relative to the constant line. -/
theorem line_lemma [IsProbabilityMeasure μ] (pres : MeasurePreserving T μ μ) (ms : Measurable s) :
    average alt J T s μ ≤ energy alt J T s μ ∧
    (average alt J T s μ = energy alt J T s μ ↔
      ∀ᵐ x ∂μ, frozen T s x ∨ supported T s (fun _ => True) x) := by
  have e := sharp alt pres ms
  rw [site_average alt J pres ms,energy_eq alt J T ms,← rigidity_iff pres ms,← e.2]
  exact ⟨by linarith only [e.1],by constructor <;> intro h <;> linarith only [h]⟩

end Dipolar.SiteEnergy
