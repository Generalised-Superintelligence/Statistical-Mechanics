module

public import Lattice.ColdCutoff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform decay of the shifted Fourier coefficients

Modulation is a translation of one fixed Schwartz transform. Both
that transform and its Fréchet derivative satisfy every polynomial
decay bound. A bounded translation changes the weight by a uniform
factor, so the same bounds give Lipschitz continuity in the modulation.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical SchwartzMap FourierTransform RealInnerProductSpace
namespace Lattice.ColdCutoff

theorem schwartz_weight {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E,F)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, (1+‖x‖)^s*‖f x‖ ≤ C := by
  obtain ⟨N,hN⟩ := exists_nat_ge s
  let C := (2:ℝ)^N * ((Finset.Iic (N,0)).sup (fun m : ℕ × ℕ =>
    SchwartzMap.seminorm ℝ m.1 m.2)) f
  refine ⟨C,by positivity,fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N,0))
    (k := N) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h
  calc
    _ ≤ (1+‖x‖)^N*‖f x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) hN
    _ ≤ C := h

theorem shift_decay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E,F)) {s R : ℝ}
    (sp : 0 < s) (rp : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t v : E, ‖t‖ ≤ R →
      ‖f (t-v)‖ ≤ C*(1+‖v‖)^(-s) := by
  obtain ⟨C,c,h⟩ := schwartz_weight f s
  refine ⟨(1+R)^s*C,by positivity,fun t v ht => ?_⟩
  have triangle : ‖v‖ ≤ ‖t-v‖+R := by
    have e := norm_sub_le t (t-v)
    rw [sub_sub_cancel] at e
    linarith
  have w : 1+‖v‖ ≤ (1+R)*(1+‖t-v‖) := by
    nlinarith [mul_nonneg rp (norm_nonneg (t-v))]
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖v‖)]
  apply (le_mul_inv_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr
  calc
    ‖f (t-v)‖*(1+‖v‖)^s ≤ ‖f (t-v)‖*((1+R)*(1+‖t-v‖))^s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) w sp.le) (norm_nonneg _)
    _ = (1+R)^s*((1+‖t-v‖)^s*‖f (t-v)‖) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem shift_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(E,F)) {s R : ℝ}
    (sp : 0 < s) (rp : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u v : E, ‖t‖ ≤ R → ‖u‖ ≤ R →
      ‖f (t-v)-f (u-v)‖ ≤ C*‖t-u‖*(1+‖v‖)^(-s) := by
  obtain ⟨C,c,h⟩ := shift_decay (SchwartzMap.fderivCLM ℝ E F f) sp rp
  refine ⟨C,c,fun t u v ht hu => ?_⟩
  have bound (x : E) (hx : x ∈ closedBall (-v) R) :
      ‖fderiv ℝ (⇑f) x‖ ≤ C*(1+‖v‖)^(-s) := by
    have z : ‖x+v‖ ≤ R := by
      rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hx
      exact hx
    simpa only [add_sub_cancel_right,SchwartzMap.fderivCLM_apply] using h (x+v) v z
  have member (y : E) (hy : ‖y‖ ≤ R) : y-v ∈ closedBall (-v) R := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    simpa only [sub_neg_eq_add,sub_add_cancel] using hy
  have e := Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun x _ => f.differentiableAt (x := x)) bound
    (convex_closedBall (-v) R) (member u hu) (member t ht)
  rw [show t-v-(u-v) = t-u by abel] at e
  exact e.trans_eq (by ring)

variable {d : Type*} [Fintype d]

def phase (t x : Eucl d) : ℂ :=
  Complex.exp ((↑(-2*Real.pi*inner ℝ x t):ℂ)*Complex.I)

def coefficient (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d) (h : d → ℤ) : ℂ :=
  (𝓕 (profile b p)) (t-Atoms.vec h)

theorem coefficient_integral (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d)
    (h : d → ℤ) :
    coefficient b p t h =
      ∫ x : Eucl d, (cutoff b p x.ofLp : ℂ) * phase t x * phase (-Atoms.vec h) x := by
  unfold coefficient
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [profile_apply,euclidean,smul_eq_mul,phase]
  have e : (↑(-2*Real.pi*inner ℝ x (t-Atoms.vec h)):ℂ)*Complex.I =
      (↑(-2*Real.pi*inner ℝ x t):ℂ)*Complex.I +
      (↑(-2*Real.pi*inner ℝ x (-Atoms.vec h)):ℂ)*Complex.I := by
    rw [inner_sub_right,inner_neg_right]
    push_cast
    ring
  rw [e,Complex.exp_add]
  ring

theorem cube_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ t : Eucl d,
    (∀ i, t i ∈ Icc (-2:ℝ) 2) → ‖t‖ ≤ R := by
  let S : Set (d → ℝ) := Set.pi Set.univ (fun _ => Icc (-2:ℝ) 2)
  have compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have j := (compact.image (PiLp.continuous_toLp 2 (fun _ : d => ℝ))).image continuous_norm
  obtain ⟨K,hK⟩ := j.bddAbove
  refine ⟨max K 0,le_max_right _ _,fun t ht => ?_⟩
  have m : t.ofLp ∈ S := fun i _ => ht i
  exact (hK ⟨t,⟨t.ofLp,m,rfl⟩,rfl⟩).trans (le_max_left _ _)

theorem uniform (b : d → ℝ) {r : ℝ} (p : 0 < r) {s : ℝ} (sp : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (t : Eucl d) (h : d → ℤ), (∀ i, t i ∈ Icc (-2:ℝ) 2) →
        ‖coefficient b p t h‖ ≤ C*(1+‖Atoms.vec h‖)^(-s)) ∧
      (∀ (t u : Eucl d) (h : d → ℤ), (∀ i, t i ∈ Icc (-2:ℝ) 2) →
        (∀ i, u i ∈ Icc (-2:ℝ) 2) →
        ‖coefficient b p t h-coefficient b p u h‖ ≤
          C*‖t-u‖*(1+‖Atoms.vec h‖)^(-s)) := by
  obtain ⟨R,rp,RB⟩ := cube_bound (d := d)
  let f := 𝓕 (profile b p)
  obtain ⟨C,c,H⟩ := shift_decay f sp rp
  obtain ⟨D,k,K⟩ := shift_lipschitz f sp rp
  refine ⟨max C D,c.trans (le_max_left _ _),fun t h ht => ?_,
    fun t u h ht hu => ?_⟩
  · exact (H t (Atoms.vec h) (RB t ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (K t u (Atoms.vec h) (RB t ht) (RB u hu)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))

#print axioms coefficient_integral
#print axioms uniform

end Lattice.ColdCutoff
