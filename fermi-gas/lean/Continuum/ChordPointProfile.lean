module

public import Continuum.IntervalOscillation

/-!
# A profile modulus away from zero

Using the full available chord length as the variable removes the apparent
singularity when that length tends to zero. The logarithmic increments are
paid by the chord length in front of the integral.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real Topology
open scoped Classical
open Continuum.ChordPhase Continuum.ChordProfile
namespace Continuum.ChordPoint

theorem integral_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hm : Measurable f) (h : ∀ x ∈ Ioc a b, |f x| ≤ M) :
    IntegrableOn f (Ioc a b) ∧ |∫ x in Ioc a b, f x| ≤ M * (b-a) := by
  have I : IntegrableOn (fun _ : ℝ => M) (Ioc a b) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have H : ∀ᵐ x ∂volume.restrict (Ioc a b), ‖f x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Real.norm_eq_abs] using h x hx
  refine ⟨I.mono' hm.aestronglyMeasurable H, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le I H).trans_eq (by
    rw [setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
      smul_eq_mul, mul_comm])

private def stretch (v s u : ℝ) :=
  phase v (chord (s*u) + chord (s*(1-u)))

private def shape (v s : ℝ) :=
  2*s * ∫ u in Ioc 0 (1/2), stretch v s u

private theorem stretch_measurable (v s : ℝ) : Measurable (stretch v s) := by
  unfold stretch phase chord
  fun_prop

private theorem stretch_integrals (v s : ℝ) :
    IntegrableOn (stretch v s) (Ioc 0 (1/2)) ∧
      |∫ u in Ioc 0 (1/2), stretch v s u| ≤ cost v / 2 := by
  have h := integral_bound (by norm_num : (0:ℝ) ≤ 1/2) (stretch_measurable v s)
    (fun u _ => bounded v (chord (s*u) + chord (s*(1-u))))
  simpa only [sub_zero,mul_one_div] using h

private theorem shape_size (v : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |shape v s| ≤ s * cost v := by
  rw [shape, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*s)]
  exact (mul_le_mul_of_nonneg_left (stretch_integrals v s).2 (by positivity)).trans_eq
    (by ring)

private theorem scaled_chord {s S u : ℝ} (hs : 0 < s) (h : s ≤ S) (hu : 0 < u) :
    |chord (s*u) - chord (S*u)| ≤ (S-s)/s := by
  have hS : 0 < S := hs.trans_le h
  have hu1 : 0 < s*u := mul_pos hs hu
  have hu2 : 0 < S*u := mul_pos hS hu
  have A : 0 < 1 + 1/(s*u) := by positivity
  have B : 0 < 1 + 1/(S*u) := by positivity
  have r : 0 < S/s := div_pos hS hs
  have m : 1 ≤ S/s := (le_div_iff₀ hs).mpr (by simpa)
  have order : chord (S*u) ≤ chord (s*u) := by
    unfold chord
    exact log_le_log B (add_le_add_right (one_div_le_one_div_of_le hu1
      (mul_le_mul_of_nonneg_right h hu.le)) 1)
  rw [abs_of_nonneg (sub_nonneg.mpr order)]
  have ratio : 1+1/(s*u) ≤ S/s * (1+1/(S*u)) := by
    rw [show S/s * (1+1/(S*u)) = S/s + 1/(s*u) by field_simp]
    linarith
  have l := log_le_log A ratio
  rw [log_mul r.ne' B.ne'] at l
  have b := log_le_sub_one_of_pos r
  unfold chord
  rw [sub_div,div_self hs.ne']
  linarith

private theorem stretch_modulus (v : ℝ) {s S u : ℝ} (hs : 0 < s)
    (h : s ≤ S) (hu : u ∈ Ioc 0 (1/2)) :
    |stretch v s u - stretch v S u| ≤ 4*cost v*((S-s)/s) := by
  have a := scaled_chord hs h hu.1
  have b := scaled_chord hs h (show 0 < 1-u from by linarith [hu.2])
  let x := chord (s*u) + chord (s*(1-u))
  let y := chord (S*u) + chord (S*(1-u))
  have c : |x-y| ≤ 2*((S-s)/s) := by
    dsimp [x,y]
    rw [show chord (s*u) + chord (s*(1-u)) -
      (chord (S*u) + chord (S*(1-u))) =
      (chord (s*u) - chord (S*u)) + (chord (s*(1-u)) - chord (S*(1-u))) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have step := increment v y (x-y)
  rw [show y+(x-y)=x by ring] at step
  have V : |v| ≤ cost v := by unfold cost; nlinarith [sq_nonneg v]
  have d : 0 ≤ (S-s)/s := div_nonneg (sub_nonneg.mpr h) hs.le
  calc
    _ = |phase v x - phase v y| := rfl
    _ ≤ 2*|v| * |x-y| := step
    _ ≤ 2*|v| * (2*((S-s)/s)) :=
      mul_le_mul_of_nonneg_left c (by positivity)
    _ ≤ 4*cost v*((S-s)/s) := by
      nlinarith [mul_le_mul_of_nonneg_right V d]

private theorem shape_modulus_ordered (v : ℝ) {s S : ℝ} (hs : 0 ≤ s) (h : s ≤ S) :
    |shape v s - shape v S| ≤ 5 * cost v * (S-s) := by
  rcases hs.eq_or_lt with e|p
  · subst s
    simpa only [shape, mul_zero, zero_mul, zero_sub, abs_neg, sub_zero] using
      (shape_size v h).trans (by nlinarith [mul_nonneg (positive v).le h])
  · have j := (integral_bound (by norm_num : (0:ℝ) ≤ 1/2)
      ((stretch_measurable v s).sub (stretch_measurable v S))
      (fun u hu => stretch_modulus v p h hu)).2
    change |∫ u in Ioc 0 (1/2), (stretch v s u - stretch v S u)| ≤ _ at j
    rw [integral_sub (stretch_integrals v s).1 (stretch_integrals v S).1] at j
    let A := ∫ u in Ioc 0 (1/2), stretch v s u
    let B := ∫ u in Ioc 0 (1/2), stretch v S u
    change |2*s*A - 2*S*B| ≤ _
    rw [show 2*s*A - 2*S*B = 2*s*(A-B) + 2*(s-S)*B by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s),abs_mul,
      abs_of_nonpos (by linarith : 2*(s-S) ≤ 0),show -(2*(s-S)) = 2*(S-s) by ring]
    have j' : |A-B| ≤ 2*cost v*((S-s)/s) := by
      dsimp [A,B]; linarith only [j]
    have b' : |B| ≤ cost v / 2 := (stretch_integrals v S).2
    refine (add_le_add (mul_le_mul_of_nonneg_left j' (by positivity))
      (mul_le_mul_of_nonneg_left b' (by linarith))).trans_eq ?_
    field_simp
    ring

private theorem shape_modulus (v : ℝ) {s S : ℝ} (hs : 0 ≤ s) (hS : 0 ≤ S) :
    |shape v s - shape v S| ≤ 5*cost v* |s-S| := by
  rcases le_total s S with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact shape_modulus_ordered v hs h
  · rw [abs_sub_comm (shape v s) (shape v S),abs_of_nonneg (sub_nonneg.mpr h)]
    exact shape_modulus_ordered v hS h

private theorem profile_shape (v : ℝ) {d : ℝ} (hd : 0 < d) :
    profile v d = shape v (max (2/d-1) 0) := by
  let s := max (2/d-1) 0
  have hs : 0 ≤ s := le_max_right _ _
  rcases hs.eq_or_lt with e|p
  · have j : 1/d-1/2 ≤ 0 := by
      have a : 2/d-1 ≤ s := le_max_left _ _
      linarith [show 2/d = 2*(1/d) by ring]
    change profile v d = shape v s
    rw [← e, shape, mul_zero, zero_mul]
    rw [profile, setIntegral_eq_zero_of_forall_eq_zero
      (fun t (u : 0 < t) => by
        simp only [sectionValue,ite_eq_right hd.ne', ite_eq_right (show ¬ t ≤ 1/d-1/2 by linarith)]),
      mul_zero]
  · have se : s = 2/d-1 := by
      dsimp [s] at p ⊢
      exact max_eq_left (by rcases max_cases (2/d-1) 0 with ⟨e,_⟩|⟨e,_⟩ <;> linarith)
    have mulh : s/2 = 1/d-1/2 := by rw [se]; ring
    let f := fun u => sectionValue v d (s*u)
    have mf : Measurable f := (measurable v).comp
      (measurable_const.prodMk (measurable_const.mul measurable_id))
    have small : IntegrableOn f (Ioc 0 (1/2)) :=
      (integral_bound (by norm_num) mf (fun u _ => uniform v d (s*u))).1
    have z : ∀ u : ℝ, 1/2 < u → f u = 0 := by
      intro u hu
      have j : ¬ s*u ≤ 1/d-1/2 := by
        rw [← mulh]
        have g := mul_lt_mul_of_pos_left hu p
        linarith
      simp only [f,sectionValue,ite_eq_right hd.ne',ite_eq_right j]
    have big : IntegrableOn f (Ioi (1/2)) :=
      integrableOn_zero.congr_fun (fun u hu => (z u hu).symm) measurableSet_Ioi
    have integ : (∫ u in Ioi 0, f u) = ∫ u in Ioc 0 (1/2), stretch v s u := by
      have zz : (∫ u in Ioi (1/2), f u) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero (fun u hu => z u hu)
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1/2),
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi small big,
        zz,add_zero]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have j : s*u ≤ 1/d-1/2 := by
        rw [← mulh]
        exact (mul_le_mul_of_nonneg_left hu.2 p.le).trans_eq (by ring)
      simp only [f,sectionValue,ite_eq_right hd.ne',ite_eq_left j,stretch]
      congr 3
      rw [se]; ring
    have q := integral_comp_mul_left_Ioi' (sectionValue v d) 0 p
    rw [mul_zero,smul_eq_mul] at q
    change profile v d = shape v s
    rw [profile,← q]
    change 2 * (s * ∫ u in Ioi 0, f u) = shape v s
    rw [integ,shape]
    ring

theorem profile_modulus (v : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    |profile v d - profile v e| ≤ 10*cost v* |d-e|/(d*e) := by
  rw [profile_shape v hd, profile_shape v he]
  have h := shape_modulus v (le_max_right (2/d-1) 0) (le_max_right (2/e-1) 0)
  refine h.trans ?_
  have f := abs_max_sub_max_le_abs (2/d-1) (2/e-1) (0:ℝ)
  rw [show 2/d-1-(2/e-1) = 2*(e-d)/(d*e) by field_simp; ring,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (mul_pos hd he),
    abs_sub_comm e d] at f
  exact (mul_le_mul_of_nonneg_left f (mul_nonneg (by norm_num) (positive v).le)).trans_eq (by ring)

end Continuum.ChordPoint
