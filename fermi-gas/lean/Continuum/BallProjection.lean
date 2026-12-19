module

public import Continuum.BallChord

/-!
# The projection factor of the ball is the volume of its equatorial section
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
namespace Continuum.BallProjection

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}

theorem length {a : ℝ} (k : 0 ≤ a) (p : 0 < t) :
    volume.real (Ioo (-a) a ∩ Ici (a-t)) = min t (2*a) := by
  rcases lt_or_ge t (2*a) with h|h
  · have j : Ioo (-a) a ∩ Ici (a-t) = Ico (a-t) a := by
      ext s
      simp only [mem_inter_iff,mem_Ioo,mem_Ici,mem_Ico]
      constructor
      · exact fun i => ⟨i.2,i.1.2⟩
      exact fun i => ⟨⟨by linarith [i.1],i.2⟩,i.1⟩
    rw [j,Real.volume_real_Ico_of_le (by linarith),min_eq_left h.le]
    ring
  rw [inter_eq_left.mpr (fun x i => (show a-t ≤ x by linarith [i.1])),
    Real.volume_real_Ioo_of_le (by linarith),min_eq_right h]
  ring

def outside (t : ℝ) := {x : E | t • b 0 + x ∉ (reference E).region}

omit [FiniteDimensional ℝ E] in
theorem along (p : 0 < t) (y : Plane n) :
    (∫ s in (band y).region,
      (outside b t).indicator (fun _ => (1:ℝ)) ((split b).symm (s,y))) =
      min t (2 * radius y) := by
  let g := (Ici (radius y-t)).indicator (fun _ : ℝ => (1:ℝ))
  have e : (∫ s in (band y).region, g s) = min t (2*radius y) := by
    unfold g
    rw [setIntegral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one]
    exact length (BallChord.nonneg y) p
  refine Eq.trans (setIntegral_congr_fun (band y).measurable ?_) e
  intro s i
  have l : -radius y < s := i.1
  have j : (split b).symm (s,y) ∈ outside b t ↔ s ∈ Ici (radius y-t) := by
    change t • b 0 + (split b).symm (s,y) ∉ (reference E).region ↔ _
    rw [BallChord.criterion b,SectionCoordinates.normal,MeasurableEquiv.apply_symm_apply]
    change ¬(-radius y < t+s ∧ t+s < radius y) ↔ radius y-t ≤ s
    constructor
    · intro z
      exact le_of_not_gt fun a => z ⟨by linarith,by linarith⟩
    exact fun a z => by linarith [z.2]
  simp only [g,indicator,j]

theorem loss_eq (p : 0 < t) :
    loss volume (reference E).region (t • b 0) =
      ∫ y in (reference (Plane n)).region, min t (2 * radius y) := by
  have m : MeasurableSet (outside b t) :=
    ((reference E).measurable.preimage (by fun_prop : Measurable fun x => t • b 0 + x)).compl
  have j : IntegrableOn ((outside b t).indicator (fun _ => (1:ℝ))) (reference E).region :=
    (integrableOn_const (finite (reference E)).ne).indicator m
  have k := BallChord.disintegrate b j
  simp_rw [along b p] at k
  rw [setIntegral_indicator m,setIntegral_const,smul_eq_mul,mul_one] at k
  exact k

theorem projection {S : Finset (GraphWindow.Patch (reference E).region)}
    (a : GraphWeights.Partition S) :
    Directions.width (half a) (b 0) = volume.real (reference (Plane n)).region := by
  apply tendsto_nhds_unique (GraphVariance.projection a RoundWindow.smooth (b 0))
  let B := (reference (Plane n)).region
  let F (t : ℝ) (y : Plane n) := min t (2*radius y) / t
  have c (t : ℝ) : Continuous (F t) :=
    (continuous_const.min (continuous_const.mul BallChord.continuous)).div_const t
  have j : Tendsto (fun t => ∫ y in B, F t y) (𝓝[>] (0:ℝ)) (𝓝 (∫ _y in B, (1:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t => (c t).aestronglyMeasurable) ?_
      (integrableOn_const (finite (reference (Plane n))).ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with t p
      change 0 < t at p
      refine ae_of_all _ fun y => ?_
      have v := BallChord.nonneg y
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_one p]
      exact min_le_left _ _
    filter_upwards [ae_restrict_mem (reference (Plane n)).measurable] with y i
    have p := BallChord.positive i
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < 2*radius y by positivity))] with t z l
    exact (show F t y = 1 by unfold F;rw [min_eq_left (le_of_lt l),div_self (show 0<t from z).ne']).symm
  rw [setIntegral_const,smul_eq_mul,mul_one] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with t p
  rw [loss_eq b (show 0<t from p),integral_div]

end Continuum.BallProjection
