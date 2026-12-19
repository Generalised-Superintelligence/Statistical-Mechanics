module

public import Continuum.ChordAverage

/-!
# Pure tensors in the physical Hilbert space of a cylindrical window
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.GraphWindow (Smooth)
open Continuum.Band (Window Dom finite)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.Rectangles (box)
open Continuum.WidthOperator (Valid)
open Continuum.SlabLimit (Law sectionBox)
open Continuum.CountKernel (unitMass)
open Continuum.FourierRows (wave phase)
open Continuum.SectionCoordinates (Plane split preserves)
open Continuum.Cylinder (product interval base)
open Continuum.RoundWindow (reference)
open Continuum.Dilation (leave loss)
open Continuum.ProjectedArea (half)
open Continuum.BallChord (band radius)
open Continuum.IntervalExcess (line)
open Continuum.UniversalExcess (scalar)
open Continuum.Band (kernel)
open Continuum.FourierTrace (transform)
open Continuum.Cylinder (preserves_product)
namespace Continuum.SectionTensor

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

theorem finite_tensor (f : Dom I) (g : Dom A) :
    MemLp (fun x => f (split b x).1 * g (split b x).2) 2
      (volume.restrict (product b I A).region) := by
  have u := Lp.memLp f
  have v := Lp.memLp g
  have m : MemLp (fun z : ℝ × Plane n => f z.1 * g z.2) 2
      ((volume.restrict I.region).prod (volume.restrict A.region)) := by
    apply (memLp_two_iff_integrable_sq_norm
      (u.aestronglyMeasurable.comp_fst.mul v.aestronglyMeasurable.comp_snd)).mpr
    simp only [Pi.mul_apply,norm_mul,mul_pow]
    exact ((memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u).mul_prod
      ((memLp_two_iff_integrable_sq_norm v.aestronglyMeasurable).mp v)
  exact m.comp_measurePreserving (preserves_product b I A)

def tensor (f : Dom I) (g : Dom A) : Dom (product b I A) :=
  (finite_tensor b f g).toLp _

theorem acts (f : Dom I) (g : Dom A) :
    tensor b f g =ᵐ[volume.restrict (product b I A).region]
      fun x => f (split b x).1 * g (split b x).2 :=
  (finite_tensor b f g).coeFn_toLp

theorem first (P : ℝ → Prop) (e : ∀ᵐ x ∂volume.restrict I.region, P x) (A : Window (Plane n)) :
    ∀ᵐ x ∂volume.restrict (product b I A).region, P (split b x).1 :=
  ((Measure.quasiMeasurePreserving_fst).comp
    (preserves_product b I A).quasiMeasurePreserving).ae e

theorem last (P : Plane n → Prop) (e : ∀ᵐ x ∂volume.restrict A.region, P x) (I : Window ℝ) :
    ∀ᵐ x ∂volume.restrict (product b I A).region, P (split b x).2 :=
  ((Measure.quasiMeasurePreserving_snd).comp
    (preserves_product b I A).quasiMeasurePreserving).ae e

theorem factor (I : Window ℝ) (A : Window (Plane n)) (f : ℝ → ℂ) (g : Plane n → ℂ) :
    (∫ x in (product b I A).region, f (split b x).1 * g (split b x).2) =
      (∫ s in I.region, f s) * ∫ y in A.region, g y :=
  (Cylinder.integral b I A (fun z => f z.1 * g z.2)).trans (integral_prod_mul f g)

theorem dot (f h : Dom I) (g k : Dom A) :
    ⟪tensor b f g,tensor b h k⟫_ℂ = ⟪f,h⟫_ℂ * ⟪g,k⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def f,L2.inner_def g]
  refine Eq.trans (integral_congr_ae ?_) (factor b I A (fun s => ⟪f s,h s⟫_ℂ)
    (fun y => ⟪g y,k y⟫_ℂ))
  filter_upwards [acts b f g,acts b h k] with x u v
  simp only [u,v,RCLike.inner_apply,map_mul]
  ring

theorem norm (f : Dom I) (g : Dom A) : ‖tensor b f g‖ = ‖f‖*‖g‖ := by
  have e := congrArg Norm.norm (dot b f f g g)
  simp only [norm_mul,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,sq_abs] at e
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact e

theorem sub (f : Dom I) (g k : Dom A) :
    tensor b f g - tensor b f k = tensor b f (g-k) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (tensor b f g) (tensor b f k),acts b f g,acts b f k,
    acts b f (g-k),last b _ (Lp.coeFn_sub g k) I] with x a c e h j
  simp only [a,Pi.sub_apply,c,e,h,j,mul_sub]

end Continuum.SectionTensor
