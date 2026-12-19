module

public import Continuum.ResolventPath

/-!
# The radial primitive of the resolvent trace
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res affine line regular cont)
namespace Continuum.LogPotential

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {F G : (H →L[ℂ] H) →L[ℂ] ℂ}

def potential (V : H →L[ℂ] H) (J : (H →L[ℂ] H) →L[ℂ] ℂ) :=
  ∫ t in (0:ℝ)..1, J (res (t • V))

def slope (F : (H →L[ℂ] H) →L[ℂ] ℂ) (V : H →L[ℂ] H) (t : ℝ) :=
  F (res (t • V)) + t • (-F (res (t • V) * V * res (t • V)))

theorem radial (F : (H →L[ℂ] H) →L[ℂ] ℂ) (V : H →L[ℂ] H) {t : ℝ}
    (h : IsUnit (1+t • V)) :
    HasDerivAt (fun r : ℝ => r • F (res (r • V))) (slope F V t) t := by
  have d : HasDerivAt (fun r : ℝ => r • V) V t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const V
  have p := (hasDerivAt_id' t).smul (line F d h)
  rw [one_smul,add_comm] at p
  exact p

theorem transverse (a : Represents A F) (b : Represents B G) {t x : ℝ}
    (h : IsUnit (1+t • (x • A+B))) :
    HasDerivAt (fun u : ℝ => (u • F+G) (res (t • (u • A+B))))
      (slope F (x • A+B) t) x := by
  have d : HasDerivAt (fun u : ℝ => t • (u • A+B)) (t • A) x :=
    (affine A B x).const_smul t
  have p := ((hasDerivAt_id' x).smul (line F d h)).add (line G d h)
  let R := res (t • (x • A+B))
  have eq := TraceWeight.cyclic a (TraceWeight.add (TraceWeight.smul a x) b) R R
  change F (R * (x • A+B) * R) = x • F (R * A * R) + G (R * A * R) at eq
  change HasDerivAt _ (F R + t • (-F (R * (x • A+B) * R))) x
  rw [eq]
  convert p using 1
  simp only [R,one_smul,mul_smul_comm,smul_mul_assoc,map_smul_of_tower,smul_neg,
    smul_add,smul_comm t x]
  abel

theorem continuous (F : (H →L[ℂ] H) →L[ℂ] ℂ)
    (h : ∀ t ∈ unit, ∀ u ∈ unit, IsUnit (1+t • (u • A+B))) :
    ContinuousOn (fun p : ℝ × ℝ => slope F (p.2 • A+B) p.1) (unit ×ˢ unit) := by
  have e : ContinuousOn (fun p : ℝ × ℝ => p.2 • A+B) (unit ×ˢ unit) :=
    (continuous_snd.smul continuous_const |>.add continuous_const).continuousOn
  have d := regular (continuous_fst.continuousOn.smul e) (fun p hp => h _ hp.1 _ hp.2)
  exact (F.continuous.comp_continuousOn d).add (continuous_fst.continuousOn.smul
    (F.continuous.comp_continuousOn ((d.mul e).mul d)).neg)

theorem integrable (F : (H →L[ℂ] H) →L[ℂ] ℂ)
    (h : ∀ t ∈ unit, IsUnit (1+t • A)) :
    IntervalIntegrable (fun t : ℝ => F (res (t • A))) volume 0 1 :=
  SquareFTC.integrate (cont F (continuous_id.smul continuous_const).continuousOn h)

theorem gradient (a : Represents A F) (b : Represents B G)
    (h : ∀ t ∈ unit, ∀ u ∈ unit, IsUnit (1+t • (u • A+B))) :
    potential (A+B) (F+G) - potential B G =
      ∫ u in (0:ℝ)..1, F (res (u • A+B)) := by
  have e := SquareFTC.rectangle (D := fun t u => slope F (u • A+B) t)
    (f := fun t u => (u • F+G) (res (t • (u • A+B))))
    (g := fun u t => t • F (res (t • (u • A+B)))) (continuous F h)
    (fun t ht u hu => transverse a b (h t ht u hu))
    (fun u hu t ht => radial F _ (h t ht u hu))
  have y : (0:ℝ) • F + G = G := by ext x; simp
  simp only [y,zero_smul,one_smul,zero_add,sub_zero] at e
  have q := fun t ht => h t ht 1 (right_mem_Icc.mpr zero_le_one)
  have r := fun t ht => h t ht 0 (left_mem_Icc.mpr zero_le_one)
  simp only [one_smul,zero_smul,zero_add] at q r
  rw [intervalIntegral.integral_sub (integrable (F+G) q) (integrable G r)] at e
  exact e

end Continuum.LogPotential
