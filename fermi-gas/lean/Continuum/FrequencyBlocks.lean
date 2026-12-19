module

public import Continuum.FlatPhase

/-!
# Orthogonal sums of compressed multipliers on disjoint frequency cells
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
namespace Continuum.FrequencyBlocks

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {I : Type*} {S : Finset I} {C : I → Set E} {A : I → Full E →L[ℂ] Full E}

structure Cells (S : Finset I) (C : I → Set E) : Prop where
  measurable : ∀ i ∈ S, MeasurableSet (C i)
  disjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i) (C j)

def block (S : Finset I) (C : I → Set E) (A : I → Full E →L[ℂ] Full E) :=
  ∑ i ∈ S, band (C i) ∘L A i ∘L band (C i)

theorem action (S : Finset I) (C : I → Set E) (A : I → Full E →L[ℂ] Full E)
    (f : Full E) : block S C A f = ∑ i ∈ S, band (C i) (A i (band (C i) f)) := by
  simp only [block,_root_.sum_apply,comp_apply]

theorem inside (l : Cells S C) {i : I} (p : i ∈ S) (A : I → Full E →L[ℂ] Full E)
    (f : Full E) : block S C A (band (C i) f) = band (C i) (A i (band (C i) f)) := by
  rw [action,Finset.sum_eq_single_of_mem i p,FrequencyCut.idempotent (l.measurable i p)]
  intro j q h
  rw [BandSupport.disjoint (l.measurable _ q)
    (BandSupport.projection (l.measurable _ p) f) (l.disjoint _ q _ p h),map_zero,map_zero]

theorem adj (l : Cells S C) (A : I → Full E →L[ℂ] Full E) :
    adjoint (block S C A) = block S C (fun i => adjoint (A i)) := by
  rw [block,block,map_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  simp only [adjoint_comp,FrequencyCut.symmetric (l.measurable i h),comp_assoc]

theorem norm (l : Cells S C) (w : ∀ i ∈ S, ‖A i‖ ≤ 1) (f : Full E) :
    ‖block S C A f‖ ≤ ‖f‖ := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [block]
  | insert i s h ih =>
    have p := Finset.mem_insert_self i s
    have k : Cells s C := ⟨fun _ u => l.measurable _ (Finset.mem_insert_of_mem u),
      fun _ u _ v => l.disjoint _ (Finset.mem_insert_of_mem u) _ (Finset.mem_insert_of_mem v)⟩
    have a := l.measurable _ p
    have r (j : I) (q : j ∈ s) := l.disjoint i p j (Finset.mem_insert_of_mem q)
      (by rintro rfl; exact h q)
    have t : band (C i) (block s C A f) = 0 := by
      rw [action,map_sum]
      exact Finset.sum_eq_zero fun j q => BandSupport.disjoint a
        (BandSupport.projection (k.measurable _ q) _) (r _ q)
    have y : block s C A (band (C i)ᶜ f) = block s C A f := by
      rw [FrequencyCut.complement a,map_sub,sub_eq_self,action]
      exact Finset.sum_eq_zero fun j q => by
        rw [BandSupport.disjoint (k.measurable _ q) (BandSupport.projection a f)
          (r _ q).symm,map_zero,map_zero]
    have d := ih k (fun _ u => w _ (Finset.mem_insert_of_mem u)) (band (C i)ᶜ f)
    rw [y] at d
    have m : ‖band (C i) (A i (band (C i) f))‖ ≤ ‖band (C i) f‖ :=
      (FrequencyCut.norm a _).trans (((A i).le_of_opNorm_le (w _ p) _).trans (one_mul _).le)
    have o : ⟪band (C i) (A i (band (C i) f)),block s C A f⟫_ℂ = 0 := by
      rw [← adjoint_inner_right,FrequencyCut.symmetric a,t,inner_zero_right]
    have e : block (insert i s) C A f = band (C i) (A i (band (C i) f)) + block s C A f := by
      rw [action,Finset.sum_insert h,action]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [e,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o,
      ← pow_two,← pow_two,← FrequencyCut.split a f]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) m _) (pow_le_pow_left₀ (norm_nonneg _) d _)

theorem contract (l : Cells S C) (w : ∀ i ∈ S, ‖A i‖ ≤ 1) : ‖block S C A‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun _ => (norm l w _).trans (one_mul _).symm.le)

theorem compare (l : Cells S C) (w : ∀ i ∈ S, ‖A i‖ ≤ 1)
    {i : I} (p : i ∈ S) (f : Full E) :
    ‖block S C A f - A i f‖ ≤
      (‖f-band (C i) f‖+‖f-band (C i) f‖) + ‖A i f - band (C i) (A i f)‖ := by
  have b : ‖block S C A f - block S C A (band (C i) f)‖ ≤ ‖f-band (C i) f‖ := by
    rw [← map_sub]
    exact norm l w _
  have a : ‖block S C A (band (C i) f) - band (C i) (A i f)‖ ≤ ‖f-band (C i) f‖ := by
    rw [inside l p,← map_sub,← map_sub,norm_sub_rev f]
    exact (FrequencyCut.norm (l.measurable _ p) _).trans
      (((A i).le_of_opNorm_le (w _ p) _).trans (one_mul _).le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (band (C i) (A i f)) _).trans
    (add_le_add ?_ (norm_sub_rev _ _).le)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b a)

end Continuum.FrequencyBlocks
