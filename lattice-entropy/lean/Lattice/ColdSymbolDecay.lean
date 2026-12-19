module

public import Lattice.ColdSymbolRefine
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Weighted summability of the refined smoothed occupation

After lifting to Euclidean space, the Fejér approximation is a finite
trigonometric polynomial and the padding is smooth with compact
support. Their product is Schwartz. The refinement reads its Fourier
transform at a scaled lattice frequency; the resulting coefficients
have a summable first displacement moment.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol SchwartzMap FourierTransform ENat
open Lattice.Symbol
open Lattice.ColdCutoff (Eucl phase)
namespace Lattice.ColdSymbol

variable {d : Type*} [Fintype d]

theorem phase_smooth (t : Eucl d) : ContDiff ℝ (↑(⊤ : ℕ∞)) (phase t) := by
  unfold phase
  have z : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Eucl d => inner ℝ x t) := by
    convert (innerSL ℝ t).contDiff using 1
    funext x
    exact real_inner_comm _ _
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Eucl d => -2*Real.pi*inner ℝ x t) := by
    exact contDiff_const.mul z
  have c : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : Eucl d => (↑(-2*Real.pi*inner ℝ x t):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h
  have e : ContDiff ℂ (↑(⊤ : ℕ∞)) Complex.exp := Complex.contDiff_exp
  exact (e.restrict_scalars ℝ).comp (c.mul contDiff_const)

theorem character_smooth (h : d → ℤ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Eucl d => mFourier h (Angular.wrap x.ofLp)) := by
  convert phase_smooth (-Atoms.vec h) using 1
  funext x
  exact ColdCutoff.character h x.ofLp

theorem approx_smooth (a : UnitAddTorus d → ℝ) (j : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Eucl d =>
      FejerSymbol.approx a j (Angular.wrap x.ofLp)) := by
  unfold FejerSymbol.approx FejerSymbol.average
  apply Complex.reCLM.contDiff.comp
  unfold FejerSymbol.polynomial
  apply contDiff_const.mul
  apply ContDiff.sum
  intro ij _
  exact (character_smooth (ij.1-ij.2)).mul contDiff_const

def smoothedEuclidean (b : d → ℝ) {r : ℝ} (p : 0 < r)
    (a : UnitAddTorus d → ℝ) (j : ℕ) (x : Eucl d) : ℂ :=
  (((ColdCutoff.cutoff b p x.ofLp)^2 * FejerSymbol.approx a j (Angular.wrap x.ofLp)):ℝ)

theorem smoothedEuclidean_smooth (b : d → ℝ) {r : ℝ} (p : 0 < r)
    (a : UnitAddTorus d → ℝ) (j : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (smoothedEuclidean b p a j) := by
  have c : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Eucl d => ColdCutoff.cutoff b p x.ofLp) :=
    (ColdCutoff.cutoff_smooth b p).comp
      ((WithLp.linearEquiv 2 ℝ (d → ℝ)).toContinuousLinearEquiv.contDiff)
  exact Complex.ofRealCLM.contDiff.comp ((c.pow 2).mul (approx_smooth a j))

theorem smoothedEuclidean_compact (b : d → ℝ) {r : ℝ} (p : 0 < r)
    (a : UnitAddTorus d → ℝ) (j : ℕ) : HasCompactSupport (smoothedEuclidean b p a j) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((ColdCutoff.box_compact b r).image (PiLp.continuous_toLp 2 (fun _ : d => ℝ)))
  intro x hx
  have v : ColdCutoff.cutoff b p x.ofLp ≠ 0 := by
    intro z
    exact hx (by simp [smoothedEuclidean,z])
  exact ⟨x.ofLp,ColdCutoff.support_inside b p v,rfl⟩

def smoothedProfile (b : d → ℝ) {r : ℝ} (p : 0 < r)
    (a : UnitAddTorus d → ℝ) (j : ℕ) : 𝓢(Eucl d,ℂ) :=
  (smoothedEuclidean_compact b p a j).toSchwartzMap (smoothedEuclidean_smooth b p a j)

theorem smoothedProfile_apply (b : d → ℝ) {r : ℝ} (p : 0 < r)
    (a : UnitAddTorus d → ℝ) (j : ℕ) (x : Eucl d) :
    smoothedProfile b p a j x = smoothedEuclidean b p a j x := rfl

theorem smoothed_transform (b : d → ℝ) {r : ℝ} (p : 0 < r)
    (a : UnitAddTorus d → ℝ) (j : ℕ) (v : Eucl d) :
    (∫ t : UnitAddTorus d, (smoothed b p a j t:ℂ)*phase v (WithLp.toLp 2 (Wrapped.lift b t))) =
      (𝓕 (smoothedProfile b p a j)) v := by
  rw [integral_preimage _ b]
  let f := fun x : d → ℝ =>
    smoothedEuclidean b p a j (WithLp.toLp 2 x)*phase v (WithLp.toLp 2 x)
  have I : (∫ x in Wrapped.cell b, (smoothed b p a j (Angular.wrap x):ℂ) *
        phase v (WithLp.toLp 2 (Wrapped.lift b (Angular.wrap x)))) =
      ∫ x in Wrapped.cell b, f x := by
    apply setIntegral_congr_fun (ColdCutoff.cell_measurable b)
    intro x hx
    change (smoothed b p a j (Angular.wrap x):ℂ) *
      phase v (WithLp.toLp 2 (Wrapped.lift b (Angular.wrap x))) = f x
    rw [smoothed,padding,Wrapped.inverse hx]
    rfl
  change (∫ x in Wrapped.cell b, (smoothed b p a j (Angular.wrap x):ℂ) *
    phase v (WithLp.toLp 2 (Wrapped.lift b (Angular.wrap x)))) = _
  rw [I]
  have J : (∫ x in Wrapped.cell b, f x) = ∫ x, f x := by
    rw [← integral_indicator (ColdCutoff.cell_measurable b)]
    congr 1
    funext x
    by_cases hx : x ∈ Wrapped.cell b
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      simp [f,smoothedEuclidean,ColdCutoff.cutoff_outside_cell b p hx]
  rw [J,← ColdCutoff.integral_euclidean f,SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [f,WithLp.toLp_ofLp,smoothedProfile_apply,phase,smul_eq_mul]
  ring

theorem refined_transform (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j N : ℕ) (hN : 1 ≤ N)
    (h : d → ℤ) :
    coeff (refine b N (smoothed b p a j)) h =
      ((N:ℝ)^(Fintype.card d))⁻¹ •
        (𝓕 (smoothedProfile b p a j)) ((N:ℝ)⁻¹ • Atoms.vec h) := by
  have e := refine_coeff b N (smoothed b p a j) (smoothed_occupation b p ha j)
    hN 1 (by norm_num) h
  simp only [pow_one,one_div] at e
  rw [e,smoothed_transform]

theorem scaled_weight (N : ℕ) (hN : 1 ≤ N) (v : Eucl d) :
    1+‖v‖ ≤ (N:ℝ)*(1+‖(N:ℝ)⁻¹ • v‖) := by
  have z : (1:ℝ) ≤ N := by exact_mod_cast hN
  have p : (0:ℝ) < N := zero_lt_one.trans_le z
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr p.le),mul_add,← mul_assoc,
    mul_inv_cancel₀ p.ne',one_mul,mul_one]
  linarith

theorem refined_decay (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (sp : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : d → ℤ,
      ‖coeff (refine b N (smoothed b p a j)) h‖ ≤ C*(1+‖Atoms.vec h‖)^(-s) := by
  let f := 𝓕 (smoothedProfile b p a j)
  obtain ⟨C,c,H⟩ := ColdCutoff.schwartz_weight f s
  let K := (N:ℝ)^s*((N:ℝ)^(Fintype.card d))⁻¹
  have kp : 0 ≤ K := by unfold K; positivity
  refine ⟨K*C,mul_nonneg kp c,fun h => ?_⟩
  have z : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [refined_transform b p ha j N hN,Real.rpow_neg (by positivity : 0 ≤ 1+‖Atoms.vec h‖)]
  apply (le_mul_inv_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)^Fintype.card d)⁻¹)]
  let v := (N:ℝ)⁻¹ • Atoms.vec h
  calc
    _ ≤ (((N:ℝ)^Fintype.card d)⁻¹*‖f v‖) * ((N:ℝ)*(1+‖v‖))^s :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (scaled_weight N hN (Atoms.vec h)) sp.le)
        (by positivity)
    _ = K*((1+‖v‖)^s*‖f v‖) := by rw [Real.mul_rpow z.le (by positivity)]; unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H v) kp

theorem refined_summable (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j N : ℕ) (hN : 1 ≤ N) :
    Summable (fun h : d → ℤ => (1+‖Atoms.vec h‖)*‖coeff (refine b N (smoothed b p a j)) h‖) := by
  let s := 2*(Fintype.card d:ℝ)+1
  obtain ⟨C,c,H⟩ := refined_decay b p ha j N hN (s := s) (by dsimp [s]; positivity)
  refine (ColdCutoff.product_summable (d := d)).mul_left C |>.of_nonneg_of_le
    (fun _ => by positivity) (fun h => ?_)
  let X := 1+‖Atoms.vec h‖
  have xp : 0 < X := by dsimp [X]; positivity
  calc
    _ ≤ X*(C*X^(-s)) := mul_le_mul_of_nonneg_left (H h) xp.le
    _ = C*(X^(-s)*X) := by ring
    _ = C*X^(-(2*(Fintype.card d:ℝ))) := by
      rw [← Real.rpow_add_one (x := X) (y := -s) xp.ne']
      congr 2
      dsimp [s]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ColdCutoff.product_bound h) c

theorem refined_absolute (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j N : ℕ) (hN : 1 ≤ N) :
    Summable (fun h : d → ℤ => ‖coeff (refine b N (smoothed b p a j)) h‖) :=
  (refined_summable b p ha j N hN).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun h => le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (Atoms.vec h)]))

theorem refined_lattice_moment (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j N : ℕ) (hN : 1 ≤ N) :
    Summable (fun h : d → ℤ => (1+‖Crystal.latticeCast h‖)*‖coeff (refine b N (smoothed b p a j)) h‖) :=
  (refined_summable b p ha j N hN).of_nonneg_of_le (fun _ => by positivity)
    (fun h => mul_le_mul_of_nonneg_right (by linarith [ColdCutoff.lattice_norm h]) (norm_nonneg _))

omit [Fintype d] in
theorem refine_one (b : d → ℝ) (u : UnitAddTorus d → ℝ) :
    refine b 1 u = u := by
  funext t
  have l : Wrapped.lift b t ∈ Wrapped.cell b := (measurableEquivPiIoc b t).2
  have w : Angular.wrap (Wrapped.lift b t) = t := (measurableEquivPiIoc b).symm_apply_apply t
  have o : origin b 1 = b := by simp [origin]
  have c : Wrapped.lift b t ∈ fineCell b 1 := by
    change ((1:ℕ):ℝ) • Wrapped.lift b t ∈ Wrapped.cell b
    simpa using l
  have h : ((1:ℕ):ℝ) • Wrapped.lift b t = Wrapped.lift b t := by simp
  rw [refine,o,ite_eq_left c,h,w]

theorem smoothed_summable (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j : ℕ) :
    Summable (fun h : d → ℤ => (1+‖Atoms.vec h‖)*‖coeff (smoothed b p a j) h‖) := by
  simpa only [refine_one] using refined_summable b p ha j 1 (by norm_num)

theorem smoothed_absolute (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j : ℕ) :
    Summable (fun h : d → ℤ => ‖coeff (smoothed b p a j) h‖) := by
  simpa only [refine_one] using refined_absolute b p ha j 1 (by norm_num)

theorem smoothed_lattice_moment (b : d → ℝ) {r : ℝ} (p : 0 < r)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (j : ℕ) :
    Summable (fun h : d → ℤ => (1+‖Crystal.latticeCast h‖)*‖coeff (smoothed b p a j) h‖) := by
  simpa only [refine_one] using refined_lattice_moment b p ha j 1 (by norm_num)

#print axioms refined_transform
#print axioms refined_summable
#print axioms smoothed_summable

end Lattice.ColdSymbol
