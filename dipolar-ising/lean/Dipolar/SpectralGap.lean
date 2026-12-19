module

public import Dipolar.MixedSymbol
public import Dipolar.SpectralLaw

/-!
# Transferring the two-dimensional gap to correlations

The product of the two axial cosine modes measures the average over a
displacement and its reflection. The radial interaction removes this
averaging in the total energy. The correlation itself need have no
reflection symmetry across either axis.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open Dipolar.PlaneKernel Dipolar.Torus Dipolar.SpectralDensity Dipolar.SpectralLaw

namespace Dipolar.SpectralGap

def sign (i : ℤ) := Periodization.mode true i
def reflect : Site ≃ Site where
  toFun a := (a.1,-a.2)
  invFun a := (a.1,-a.2)
  left_inv a := by simp
  right_inv a := by simp

def joint (C : Site → ℝ) (a : Site) := (C a + C (reflect a)) / 2
def excess (C : Site → ℝ) (a : Site) :=
  C a - sign a.2 * C (a.1,0) - sign a.1 * C (0,a.2) + sign a.1 * sign a.2
def cost (C : Site → ℝ) := 1 + C (1,0) + C (0,1) + joint C (1,1)
def product (a : Site) (t : Space) :=
  (mode (a.1,0) t - sign a.1) * (mode (0,a.2) t - sign a.2)
def square (t : Space) := (1+mode (1,0) t) * (1+mode (0,1) t)

theorem sign_eq (i : ℤ) : sign i = cos (i*π) := by
  simp [sign,Periodization.mode,cos_int_mul_pi]

theorem sign_neg (i : ℤ) : sign (-i) = sign i := by simp [sign_eq]

theorem sign_norm (i : ℤ) : ‖sign i‖ = 1 := by
  simp [sign,Periodization.mode]

theorem sign_zero : sign 0 = 1 := by simp [sign_eq]
theorem sign_one : sign 1 = -1 := by simp [sign_eq]

theorem transverse (t : Space) : ∃ x y : ℝ, square t = MixedSymbol.corner x y ∧
    ∀ a, product a t = mixed a x y := by
  obtain ⟨x,y,h⟩ := angles t
  refine ⟨x,y,?_,fun a => ?_⟩
  · simp [square,h,MixedSymbol.corner]
  · simp [product,mixed,delta,h,sign_eq]

theorem gap (t : Space) :
    25/256 * square t ≤ ∑' a, interaction a * product a t := by
  obtain ⟨x,y,e,f⟩ := transverse t
  simp_rw [e,f]
  exact MixedSymbol.gap x y

theorem product_bound (a : Site) (t : Space) : ‖product a t‖ ≤ 4 := by
  obtain ⟨x,y,_,e⟩ := transverse t
  rw [e]
  exact mixed_bound _ _ _

variable {ν : ProbabilityMeasure Space} {C : Site → ℝ}

theorem bound (p : Represents C ν) (a : Site) : ‖C a‖ ≤ 1 := by
  rw [← p a]
  simpa using norm_integral_le_of_norm_le_const (μ := (ν : Measure Space)) (f := mode a)
    (Eventually.of_forall (bounded a))

theorem cross_int (p : Represents C ν) (a : Site) :
    (∫ t, mode (a.1,0) t * mode (0,a.2) t ∂(ν : Measure Space)) = joint C a := by
  simp_rw [Torus.product]
  rw [integral_div,integral_add (Torus.integrable _) (Torus.integrable _),p,p]
  rcases a with ⟨i,j⟩
  simp [joint,reflect,Prod.mk_add_mk,Prod.mk_sub_mk]

theorem cross_integrable (ν : ProbabilityMeasure Space) (a : Site) :
    Integrable (fun t => mode (a.1,0) t * mode (0,a.2) t) (ν : Measure Space) :=
  ((Torus.continuous _).mul (Torus.continuous _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem square_integrable (ν : ProbabilityMeasure Space) : Integrable square (ν : Measure Space) :=
  ((continuous_const.add (Torus.continuous _)).mul (continuous_const.add
    (Torus.continuous _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem square_eq (p : Represents C ν) :
    (∫ t, square t ∂(ν : Measure Space)) = cost C := by
  have e (t : Space) : square t = 1 + mode (1,0) t + mode (0,1) t +
      mode (1,0) t * mode (0,1) t := by unfold square; ring
  simp_rw [e]
  have i (a : Site) : Integrable (mode a) (ν : Measure Space) := Torus.integrable a
  have i₁ : Integrable (fun t => 1 + mode (1,0) t) (ν : Measure Space) :=
    (integrable_const _).add (i _)
  have i₂ : Integrable (fun t => 1 + mode (1,0) t + mode (0,1) t) (ν : Measure Space) :=
    i₁.add (i _)
  rw [integral_add i₂ (cross_integrable ν (1,1)),integral_add i₁ (i _),
    integral_add (integrable_const _) (i _),p,p,cross_int p (1,1)]
  simp [cost]

theorem product_int (p : Represents C ν) (a : Site) :
    (∫ t, product a t ∂(ν : Measure Space)) =
      joint C a - sign a.2 * C (a.1,0) - sign a.1 * C (0,a.2) + sign a.1 * sign a.2 := by
  have e (t : Space) : product a t =
      mode (a.1,0) t * mode (0,a.2) t - sign a.2 * mode (a.1,0) t -
        sign a.1 * mode (0,a.2) t + sign a.1 * sign a.2 := by unfold product; ring
  simp_rw [e]
  have i (a : Site) (z : ℝ) : Integrable (fun t => z * mode a t) (ν : Measure Space) :=
    (Torus.integrable a).const_mul _
  have i₁ : Integrable (fun t => mode (a.1,0) t * mode (0,a.2) t -
      sign a.2 * mode (a.1,0) t) (ν : Measure Space) :=
    (cross_integrable ν a).sub (i _ _)
  have i₂ : Integrable (fun t => mode (a.1,0) t * mode (0,a.2) t -
      sign a.2 * mode (a.1,0) t - sign a.1 * mode (0,a.2) t) (ν : Measure Space) :=
    i₁.sub (i _ _)
  rw [integral_add i₂ (integrable_const _),integral_sub i₁ (i _ _),
    integral_sub (cross_integrable ν a) (i _ _),integral_const_mul,integral_const_mul,p,p,cross_int p]
  simp

theorem bound_one (c : Correlation C) (a : Site) : ‖C a‖ ≤ 1 := by
  obtain ⟨_,p⟩ := exists_law c
  exact bound p a

theorem abs_sum {f : Site → ℝ} {M : ℝ} (h : ∀ a, ‖f a‖ ≤ M) :
    Summable (fun a => interaction a * f a) := by
  apply (PlaneKernel.summable.mul_right M).of_norm_bounded
  intro a
  rw [norm_mul,Real.norm_of_nonneg (PlaneKernel.nonnegative a)]
  exact mul_le_mul_of_nonneg_left (h a) (PlaneKernel.nonnegative _)

theorem excess_sum (c : Correlation C) :
    Summable (fun a => interaction a * excess C a) := by
  apply abs_sum (M := 4)
  intro a
  have r (j : ℤ) (u : Site) : ‖sign j * C u‖ ≤ 1 := by
    rw [norm_mul,sign_norm,one_mul]
    exact bound_one c u
  have u := norm_sub_le (C a) (sign a.2 * C (a.1,0))
  have v := norm_sub_le (C a - sign a.2 * C (a.1,0)) (sign a.1 * C (0,a.2))
  rw [excess]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,sign_norm,sign_norm]
  linarith only [u,v,r a.2 (a.1,0),r a.1 (0,a.2),bound_one c a]

theorem paired (c : Correlation C) (p : Represents C ν) (a : Site) :
    (∫ t, interaction a * product a t ∂(ν : Measure Space)) =
      (interaction a * excess C a + interaction (reflect a) * excess C (reflect a)) / 2 := by
  rw [integral_const_mul,product_int p]
  rcases a with ⟨i,j⟩
  have e : C (0,-j) = C (0,j) := by simpa using c.even (0,j)
  simp only [joint,reflect,Equiv.coe_fn_mk,excess,sign_neg,e,even_right]
  ring

theorem int_product (ν : ProbabilityMeasure Space) (a : Site) : Integrable (fun t => interaction a * product a t) (ν : Measure Space) := by
    unfold product
    exact (((Torus.continuous _).sub continuous_const).mul ((Torus.continuous _).sub
      continuous_const) |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _

theorem summable_norm (ν : ProbabilityMeasure Space) :
    Summable (fun a => ∫ t, ‖interaction a * product a t‖ ∂(ν : Measure Space)) := by
  refine (PlaneKernel.summable.mul_right 4).of_nonneg_of_le (fun _ =>
    integral_nonneg (fun _ => norm_nonneg _)) fun a => ?_
  refine le_trans (integral_mono (int_product ν a).norm (integrable_const
    (interaction a * 4)) (fun t => ?_)) ?_
  · rw [norm_mul,Real.norm_of_nonneg (PlaneKernel.nonnegative a)]
    exact mul_le_mul_of_nonneg_left (product_bound a t) (PlaneKernel.nonnegative _)
  · simp

theorem correlation_gap (c : Correlation C) :
    (25/256:ℝ) * cost C ≤ ∑' a, interaction a * excess C a := by
  obtain ⟨ν,p⟩ := exists_law c
  have i := int_product ν
  have s := summable_norm ν
  rw [← square_eq p,← integral_const_mul]
  refine (integral_mono ((square_integrable ν).const_mul _) (sum_integrable i s) gap).trans_eq ?_
  rw [← integral_tsum_of_summable_integral_norm i s]
  simp_rw [paired c p]
  have r := excess_sum c
  have rr : Summable (fun a => interaction (reflect a) * excess C (reflect a)) :=
    r.comp_injective reflect.injective
  rw [tsum_div_const,r.tsum_add rr]
  rw [reflect.tsum_eq (fun a => interaction a * excess C a)]
  ring

end Dipolar.SpectralGap
