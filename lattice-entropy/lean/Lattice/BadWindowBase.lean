module

public import Lattice.Atoms
public import Continuum.GraphWindow
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A smooth shear of a disk containing a prescribed upper graph
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal ENat
namespace Lattice.BadWindow

abbrev X := Fin 2 → ℝ
abbrev E := EuclideanSpace ℝ (Fin 2)

def cutoff : ContDiffBump (0:ℝ) := ⟨1,3/2,by norm_num,by norm_num⟩

def shearHeight (f : ℝ → ℝ) (x : ℝ) :=
  cutoff x * (2 - Real.sqrt (4-x^2) + f x)

theorem height_zero (f : ℝ → ℝ) {x : ℝ} (hx : 3/2 ≤ |x|) :
    shearHeight f x = 0 := by
  have e : cutoff x = 0 := cutoff.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]; exact hx)
  rw [shearHeight,e,zero_mul]

theorem height_one (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    shearHeight f x = 2 - Real.sqrt (4-x^2) + f x := by
  have e : cutoff x = 1 := cutoff.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2)
  rw [shearHeight,e,one_mul]

theorem radicand_pos {x : ℝ} (hx : |x| < 2) : 0 < 4-x^2 := by
  have h := abs_lt.mp hx
  nlinarith [mul_pos (show 0 < 2-x by linarith) (show 0 < 2+x by linarith)]

theorem sqrt_smooth {x : ℝ} (hx : |x| < 2) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => Real.sqrt (4-t^2)) x :=
  (show ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => 4-t^2) x by fun_prop).sqrt
    (radicand_pos hx).ne'

theorem height_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (shearHeight f) := by
  unfold shearHeight
  exact (cutoff.contDiff (n := ⊤)).continuous.mul ((continuous_const.sub (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_id.pow 2)))).add hf)

theorem height_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (shearHeight f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : |x| < 2
  · exact cutoff.contDiff.contDiffAt.mul
      ((contDiffAt_const.sub (sqrt_smooth h)).add hf.contDiffAt)
  · have hx : 3/2 < |x| := by linarith [le_of_not_gt h]
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have e : ∀ᶠ t in 𝓝 x, 3/2 < |t| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    exact e.mono fun t ht => height_zero f ht.le

def quadratic (f : ℝ → ℝ) (x : X) : ℝ :=
  x 0 ^ 2 + (x 1 - shearHeight f (x 0) + 2)^2

def domain (f : ℝ → ℝ) : Set X := {x | quadratic f x < 4}

theorem quadratic_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (quadratic f) := by
  unfold quadratic
  have h : Continuous (fun x : X => shearHeight f (x 0)) :=
    (height_continuous hf).comp (continuous_apply (0 : Fin 2))
  fun_prop

theorem domain_open {f : ℝ → ℝ} (hf : Continuous f) : IsOpen (domain f) :=
  isOpen_lt (quadratic_continuous hf) continuous_const

def center : E := WithLp.toLp 2 ![(0:ℝ),(-2:ℝ)]

def forward (f : ℝ → ℝ) (z : E) : X :=
  ![z.ofLp 0,z.ofLp 1 + shearHeight f (z.ofLp 0)]

def backward (f : ℝ → ℝ) (z : X) : E :=
  WithLp.toLp 2 ![z 0,z 1-shearHeight f (z 0)]

theorem forward_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (forward f) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z : E => z.ofLp 0)
    exact (continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)
  · change Continuous (fun z : E => z.ofLp 1 + shearHeight f (z.ofLp 0))
    exact ((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).add
      ((height_continuous hf).comp ((continuous_apply (0 : Fin 2)).comp
        (PiLp.continuous_ofLp 2 _)))

theorem forward_backward (f : ℝ → ℝ) (z : X) : forward f (backward f z) = z := by
  ext i
  fin_cases i <;> simp [forward,backward]

theorem backward_forward (f : ℝ → ℝ) (z : E) : backward f (forward f z) = z := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [forward,backward]

theorem backward_dist (f : ℝ → ℝ) (z : X) :
    dist (backward f z) center ^ 2 = quadratic f z := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [backward,center,WithLp.ofLp_sub,Pi.sub_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    sub_zero,sub_neg_eq_add,Real.norm_eq_abs,sq_abs,quadratic]

theorem backward_mem (f : ℝ → ℝ) (z : X) :
    backward f z ∈ ball center 2 ↔ z ∈ domain f := by
  rw [mem_ball,domain,mem_ofPred_eq,← backward_dist]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := backward f z) (y := center)]
  · intro h
    by_contra! e
    nlinarith

theorem domain_image (f : ℝ → ℝ) : domain f = forward f '' ball center 2 := by
  ext z
  constructor
  · intro h
    exact ⟨backward f z,(backward_mem f z).mpr h,forward_backward f z⟩
  · rintro ⟨y,hy,rfl⟩
    rw [← backward_mem,backward_forward]
    exact hy

theorem domain_bounded {f : ℝ → ℝ} (hf : Continuous f) : Bornology.IsBounded (domain f) := by
  rw [domain_image]
  exact ((isCompact_closedBall center 2).image (forward_continuous hf)).isBounded.subset
    (image_mono ball_subset_closedBall)

theorem domain_connected {f : ℝ → ℝ} (hf : Continuous f) : IsConnected (domain f) := by
  rw [domain_image]
  exact ((convex_ball center 2).isConnected ⟨center,mem_ball_self (by norm_num)⟩).image
    (forward f) (forward_continuous hf).continuousOn

/-- The upper graph is exactly the prescribed height on the sampling strip. -/
theorem strip {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1/4)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) :
    (![x,y] ∈ domain f ↔ y < f x) := by
  have e := height_one f (Ioo_subset_Icc_self hx)
  have h := abs_le.mp (hf x)
  have rad : 0 ≤ 4-x^2 := (radicand_pos (by rw [abs_of_pos hx.1]; linarith [hx.2])).le
  have hs := Real.sq_sqrt rad
  have hs₀ := Real.sqrt_nonneg (4-x^2)
  have hs₁ : 3/2 < Real.sqrt (4-x^2) := by
    have xx : x^2 < 1 := by nlinarith [mul_pos hx.1 (show 0 < 1-x by linarith [hx.2]),hx.2]
    by_contra! no
    have hh := pow_le_pow_left₀ hs₀ no 2
    nlinarith
  have hp : 0 < y-f x+Real.sqrt (4-x^2) := by linarith [hy.1,h.2]
  change x^2 + (y-shearHeight f x+2)^2 < 4 ↔ _
  rw [e]
  constructor
  · intro z
    by_contra! n
    have k : Real.sqrt (4-x^2) ≤ y-f x+Real.sqrt (4-x^2) := by linarith
    have sq := pow_le_pow_left₀ hs₀ k 2
    nlinarith
  · intro z
    have k : y-f x+Real.sqrt (4-x^2) < Real.sqrt (4-x^2) := by linarith
    have sq := pow_lt_pow_left₀ k hp.le (by norm_num : 2 ≠ 0)
    nlinarith

end Lattice.BadWindow
#print axioms Lattice.BadWindow.height_smooth
#print axioms Lattice.BadWindow.strip
