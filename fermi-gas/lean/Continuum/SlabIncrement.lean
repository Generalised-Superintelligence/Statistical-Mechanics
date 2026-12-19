module

public import Continuum.NormalDifference

/-!
# An exact two-interval comparison at the slab width
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin)
open Continuum.Band (Window move)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.WindowVariation (Variation)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthOperator (Valid applyAll slope delta)
open Continuum.WidthChange (Curvature second)
open Continuum.AxisSection (axis sectionValue)
open Continuum.NormalMix (energy)
open Continuum.FaceScale (density)
namespace Continuum.SlabIncrement

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X Y Z Γ W : Window E} {n : ℕ} {α η K R M r s t a L : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w : ι → ℝ} {i : ι} {u : Sphere E}

def sample (α : ℝ) (Γ : Window E) (i : ι) (a : ℝ) (w : ι → ℝ) :=
  w i * sectionValue b α Γ w i a - a * energy b α Γ w

theorem step (Γ : Window E) (w : ι → ℝ) (i : ι) (α : ℝ) :
    slope i 1 (sample b α Γ i 1) w =
      2*sectionValue b α Γ w i 1 - sectionValue b α Γ w i 2 := by
  simp only [WidthOperator.slope,sample,sectionValue,energy,update_idem,update_self,
    div_one,mul_one]
  ring

def combination (α : ℝ) (Γ : Window E) (w : ι → ℝ) (i : ι) (t : ℝ) :=
  AxisSection.split b α Γ w i 2 t + AxisSection.split b α Γ w i 2 (t+1) -
  AxisSection.split b α Γ w i 1 t

theorem point (p : 0 < α) (e : NormalMix.estimate b α Γ M)
    (v : Valid w) (i : ι) (l : t ∈ Ico (0:ℝ) 1) :
    |combination b α Γ w i t - slope i 1 (sample b α Γ i 1) w| ≤ M := by
  obtain ⟨x,y⟩ := l
  have a := e w v i t (1+t) 2 x (by linarith) (by linarith) (by norm_num)
  rw [add_sub_cancel_right,abs_sub_comm] at a
  rw [combination,AxisSection.formula b p _ w i x (by linarith),
    AxisSection.formula b p _ w i (t:=t+1) (by linarith) (by linarith),
    AxisSection.formula b p _ w i x y.le,step,
    show (2:ℝ)-(t+1) = 1-t by ring,add_comm t 1]
  refine le_trans (le_of_eq (congrArg abs ?_)) a
  ring

theorem integral (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (i : ι) :
    (∫ t in Ico (0:ℝ) 1, combination b α Γ w i t) =
    slope i 1 (FaceDifference.probe b α Γ (axis b i)) w := by
  have y := AxisSection.integrable b p Γ w i 2
  have z := AxisSection.integrable b p Γ w i 1
  rw [WidthOperator.slope,mul_one,div_one,FaceDifference.probe,FaceDifference.probe,
    AxisSection.interval b p,AxisSection.integral b p]
  unfold combination
  rw [integral_sub _ z.integrableOn,integral_add y.integrableOn
    (y.comp_add_right (1:ℝ)).integrableOn]
  exact y.integrableOn.add (y.comp_add_right (1:ℝ)).integrableOn

theorem compare (p : 0 < α) (e : NormalMix.estimate b α Γ M)
    (m : 0 ≤ M) (i : ι) :
    |applyAll (FaceDifference.probe b α Γ (axis b i)) -
      applyAll (sample b α Γ i 1)| ≤ 2^Fintype.card ι * M := by
  apply NormalDifference.all i m
  intro w v
  let C := slope i 1 (sample b α Γ i 1) w
  have j : (∫ _t in Ico (0:ℝ) 1, C) = C := by
    rw [setIntegral_const,Real.volume_real_Ico_of_le zero_le_one,sub_zero,one_smul]
  have y := AxisSection.integrable b p Γ w i 2
  have z := AxisSection.integrable b p Γ w i 1
  have f : Integrable (combination b α Γ w i) := (y.add (y.comp_add_right 1)).sub z
  change |_ - C| ≤ M
  rw [← integral b p,← j,← integral_sub f.integrableOn (integrableOn_const
    (s := Ico (0:ℝ) 1) measure_Ico_lt_top.ne),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := M) measure_Ico_lt_top
    (fun t l => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact point b p e v i l
  rw [Real.volume_real_Ico_of_le zero_le_one,sub_zero,mul_one]

end Continuum.SlabIncrement
