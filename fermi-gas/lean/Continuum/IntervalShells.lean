module

public import Continuum.RemoteInterval

/-!
# Uniform cancellation on the three families of separated intervals
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res)
open Continuum.PencilBound (Effect)
open Continuum.Band (Window Dom kernel data)
open Continuum.SignedDuality (spec effect weightOf)
open Continuum.MixedWindow (Cuts combined)
open Continuum.WindowHessian (overlap current)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (attenuation)
open Continuum.ScaledMixed (scale)
open Continuum.UniformMixed (Gap)
open Continuum.WindowVariation (Variation)
open Continuum.RemoteInterval (residual budget)
open Continuum.RoundWindow (reference)
namespace Continuum.IntervalShells

def segment (a b : ℝ) : Window ℝ := ⟨Ico a b,measurableSet_Ico,Metric.isBounded_Ico _ _⟩

theorem variation (a b : ℝ) : Variation (segment a b) 4 := by
  intro t
  let V := Icc (a-|t|) (a+|t|)
  let W := Icc (b-|t|) (b+|t|)
  have j : TubeVariation.changeSet (segment a b).region t ⊆ V ∪ W := by
    intro x h
    have l := le_abs_self t
    have n := neg_le_abs t
    simp only [TubeVariation.changeSet,segment,mem_symmDiff,mem_preimage,mem_Ico,
      V,W,mem_union,mem_Icc] at h ⊢
    grind
  have f : volume (V ∪ W) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
      ⟨measure_Icc_lt_top,measure_Icc_lt_top⟩)).ne
  rw [TubeVariation.identity,Real.norm_eq_abs]
  refine (measureReal_mono j f).trans ((measureReal_union_le V W).trans ?_)
  simp only [V,W,Real.volume_real_Icc,show a+|t| - (a-|t|) = 2* |t| by ring,
    show b+|t| - (b-|t|) = 2* |t| by ring,max_eq_left (by positivity : 0 ≤ 2* |t|)]
  exact le_of_eq (by ring)

def room := segment (-2) 4

structure Shell (X Y Z : Window ℝ) : Prop where
  cuts : Cuts room X Y Z
  gap : Gap X Y 1
  x : Variation X 4
  y : Variation Y 4
  z : Variation Z 4

variable {w : ℝ}

theorem inside (h : w ∈ Icc (0:ℝ) 1) :
    Shell (segment 0 w) (segment 2 4) (segment w 2) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,variation _ _,variation _ _,variation _ _⟩
  all_goals
    simp only [mem_Icc,combined,Band.union,room,segment,subset_def,Gap,Set.disjoint_left,
      mem_union,mem_Ico,Real.dist_eq] at *
    grind [le_abs_self,neg_le_abs]

theorem outside (h : w ∈ Icc (0:ℝ) 1) :
    Shell (segment (-w) 0) (segment 2 4) (segment 0 2) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,variation _ _,variation _ _,variation _ _⟩
  all_goals
    simp only [mem_Icc,combined,Band.union,room,segment,subset_def,Gap,Set.disjoint_left,
      mem_union,mem_Ico,Real.dist_eq] at *
    grind [le_abs_self,neg_le_abs]

theorem tail (h : w ∈ Icc (0:ℝ) 1) :
    Shell (segment (-2) (-1)) (segment 0 (2*w)) (segment 0 0) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,variation _ _,variation _ _,variation _ _⟩
  all_goals
    simp only [mem_Icc,combined,Band.union,room,segment,subset_def,Gap,Set.disjoint_left,
      mem_union,mem_Ico,Real.dist_eq] at *
    grind [le_abs_self,neg_le_abs]

theorem summable :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧
    ∀ (X Y Z : ℕ → Window ℝ), (∀ j, Shell (X j) (Y j) (Z j)) →
    ∀ r : ℝ, 1 ≤ r → ∀ z : ℝ, -1 < z → ∀ u ∈ unit,
      let err := fun j : ℕ => residual (X j) (Y j) (Z j)
        (scale (reference ℝ) (r * 2^j)) z u
      Summable err ∧ ‖∑' j, err j‖ ≤ A*r^(-k)*budget z u := by
  have d : Variation room 4 := variation _ _
  obtain ⟨k,C,p,c,f⟩ := RemoteInterval.cancel d 4 zero_lt_one
  let q := (2:ℝ)^(-k)
  have l : 0 < q := by unfold q; positivity
  have h : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos p)
  have t := hasSum_geometric_of_lt_one l.le h
  refine ⟨k,C*(1-q)⁻¹,p,mul_nonneg c (by have := sub_pos.mpr h; positivity),?_⟩
  intro X Y Z a r i z e u b err
  have v := t.mul_left (C*r^(-k)*budget z u)
  have j (n : ℕ) : ‖err n‖ ≤ C*r^(-k)*budget z u*q^n := by
    have g := a n
    have m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)
    refine (f g.cuts g.x g.y g.z g.gap (one_le_mul_of_one_le_of_one_le i m) z e u b).trans_eq ?_
    rw [Real.mul_rpow (zero_le_one.trans i) (zero_le_one.trans m),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ),Real.rpow_mul_natCast
        (by norm_num : (0:ℝ) ≤ 2)]
    unfold q
    ring
  have s := v.summable.of_norm_bounded j
  exact ⟨s,(s.hasSum.norm_le_of_bounded v j).trans_eq (by ring)⟩

end Continuum.IntervalShells
