module

public import Lattice.FlowNormalization

/-!
# Complementary finite cuts and the exterior entropy
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.LogResolvent (ell)
open Continuum.CutTrace (Represents)
open Continuum.PencilBound (Effect)
open Continuum.LogPotential (potential)
open Continuum.SquareFTC (unit)
open Lattice.Symbol
open Lattice.FlowHessian Lattice.CropBox Lattice.FlowVariance
open Continuum.SquareAverage (avg)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (model attenuation)
open Continuum.MixedReduction (Controls Conclusion)
open Lattice.FlowSpatial (cut)
open Lattice.FlowResponse (interaction Flat)
open Continuum.RankBound (Cost)
open Continuum.MixedReduction (Criterion)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.FlowMixed (toll)
open Continuum.VarianceResolvent (variance)
open Lattice.OuterTrace (entropyM Exhausts)
namespace Lattice.FlowExterior

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
    {X Y Z : Finset (Grid d)} {α c B : ℝ}

def remainder (q : Finset (Grid d) → ℝ) (a : UnitAddTorus d → ℝ) (α : ℝ) (U : Finset (Grid d)) :=
  q U - weight α*Surface.excess a U

def outside (X Y Z U : Finset (Grid d)) := U \ (X ∪ Y ∪ Z)

theorem complement (q : Finset (Grid d) → ℝ) (U : Finset (Grid d))
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : X ∪ Y ∪ Z ⊆ U) :
    mixed (fun A => q (U \ A)) X Y Z = mixed q X Y (outside X Y Z U) := by
  have e : X ∪ Y ∪ outside X Y Z U = U \ Z := by
    ext i
    have a := fun hi => h (x:=i) hi
    simp only [outside, Finset.mem_sdiff, Finset.mem_union] at a ⊢
    have b : i ∈ X → i ∉ Z := fun h => Finset.disjoint_left.mp xz h
    have c : i ∈ Y → i ∉ Z := fun h => Finset.disjoint_left.mp yz h
    tauto
  have f : X ∪ outside X Y Z U = U \ (Y ∪ Z) := by
    ext i
    have a := fun hi => h (x:=i) hi
    simp only [outside, Finset.mem_sdiff, Finset.mem_union] at a ⊢
    have b : i ∈ X → i ∉ Z := fun h => Finset.disjoint_left.mp xz h
    have c : i ∈ X → i ∉ Y := fun h => Finset.disjoint_left.mp xy h
    tauto
  have g : Y ∪ outside X Y Z U = U \ (X ∪ Z) := by
    ext i
    have a := fun hi => h (x:=i) hi
    simp only [outside, Finset.mem_sdiff, Finset.mem_union] at a ⊢
    have b : i ∈ Y → i ∉ Z := fun h => Finset.disjoint_left.mp yz h
    have c : i ∈ Y → i ∉ X := fun h => Finset.disjoint_left.mp xy.symm h
    tauto
  rw [mixed,mixed,e,f,g,outside]
  ring

theorem finite (q : Finset (Grid d) → ℝ) (a : UnitAddTorus d → ℝ) (α : ℝ) (U : Finset (Grid d))
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : X ∪ Y ∪ Z ⊆ U) :
    mixed (remainder (fun A => (q A+q (U\A)-q U)/2) a α) X Y Z =
      (mixed (remainder q a α) X Y Z +
        mixed (remainder q a α) X Y (outside X Y Z U))/2 := by
  have dx : Disjoint X (outside X Y Z U) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (by simp [hi])
  have dy : Disjoint Y (outside X Y Z U) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (by simp [hi])
  have e := complement q U xy xz yz h
  have g := (FlowVariance.formula a xy xz yz).trans (FlowVariance.formula a xy dx dy).symm
  unfold mixed at e g
  unfold mixed remainder
  linear_combination e/2 - weight α*g/2

theorem limit (ha : Occupation a) (hα : 0 < α)
    {U : ℕ → Finset (Grid d)} (hU : Exhausts U) (X Y Z : Finset (Grid d)) :
    Tendsto (fun n => mixed (remainder (fun A => (SiteTrace.trace ha (entropy α) A+
      SiteTrace.trace ha (entropy α) (U n\A)-SiteTrace.trace ha (entropy α) (U n))/2) a α) X Y Z)
      atTop (𝓝 (mixed (remainder (entropyM ha hα) a α) X Y Z)) := by
  have h (A : Finset (Grid d)) := (OuterTrace.entropyM_tendsto ha hα hU A).sub_const
    (weight α*Surface.excess a A)
  exact ((h _).add (h _)).sub ((h _).add (h _))

theorem bound (ha : Occupation a) (hα : 0 < α)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    {U : ℕ → Finset (Grid d)} (hU : Exhausts U)
    (one : |c*mixed (remainder (SiteTrace.trace ha (entropy α)) a α) X Y Z| ≤ B)
    (ext : ∀ᶠ n in atTop,
      |c*mixed (remainder (SiteTrace.trace ha (entropy α)) a α) X Y (outside X Y Z (U n))| ≤ B) :
    |c*mixed (remainder (entropyM ha hα) a α) X Y Z| ≤ B := by
  have cov : ∀ᶠ n in atTop, X ∪ Y ∪ Z ⊆ U n := by
    have h := (eventually_all_finset (X ∪ Y ∪ Z)).mpr (fun i _ => hU i)
    exact h.mono fun n hn _ hi => hn _ hi
  apply le_of_tendsto ((limit ha hα hU X Y Z).const_mul c).abs
  filter_upwards [cov,ext] with n hn he
  have b := finite (SiteTrace.trace ha (entropy α)) a α (U n) xy xz yz hn
  rw [b,← mul_div_assoc,mul_add,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((abs_add_le ..).trans ((add_le_add one he).trans_eq (by ring)))

theorem trace_remainder (ha : Occupation a) (α : ℝ)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) :
    mixed (remainder (SiteTrace.trace ha (entropy α)) a α) X Y Z =
      mixed (remainder (SiteTrace.excess ha (entropy α)) a α) X Y Z := by
  unfold remainder SiteTrace.excess
  have h (A : Finset (Grid d)) : SiteTrace.trace ha (entropy α) A -
      A.card * (∫ t, entropy α (a t)) - weight α * Surface.excess a A =
      (SiteTrace.trace ha (entropy α) A - weight α * Surface.excess a A) -
        A.card * (∫ t, entropy α (a t)) := by ring
  simp_rw [h]
  exact (FlowVariance.bulk _ _ xy xz yz).symm

#print axioms bound
#print axioms trace_remainder

end Lattice.FlowExterior
