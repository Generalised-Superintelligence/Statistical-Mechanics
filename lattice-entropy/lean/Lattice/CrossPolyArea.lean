module

public import Lattice.CrossPolyCover

/-!
# Flat-face area and exact volumes of normal prisms
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph foot)
open Continuum.HeightIntegral (strip fibres)
open Continuum.Directions (Sphere)
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {U : Set (E d)} (C : Cover U)

def prism (i : Orientation C) (I : Set ℝ) : Set (E d) :=
  {x | foot (graph C i) x ∈ face C i ∧ (graph C i).g x ∈ I}

def base (i : Orientation C) : Set (E d) := prism C i (Icc 0 1)

theorem prism_measurable (i : Orientation C) {I : Set ℝ} (m : MeasurableSet I) :
    MeasurableSet (prism C i I) :=
  ((face_measurable C i).preimage (foot_continuous C i).measurable).inter
    (m.preimage (graph C i).continuous.measurable)

theorem prism_bounded (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (i : Orientation C) {I : Set ℝ} (bI : Bornology.IsBounded I) :
    Bornology.IsBounded (prism C i I) := by
  obtain ⟨A,hA⟩ := (face_bounded C op bnd i).exists_norm_le
  obtain ⟨B,hB⟩ := bI.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨A+B,fun x hx => ?_⟩
  have e : x = foot (graph C i) x + (graph C i).g x • (graph C i).e := by
    rw [foot,add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero]
  calc
    _ ≤ ‖foot (graph C i) x‖+‖(graph C i).g x • (graph C i).e‖ := by
      conv_lhs => rw [e]
      exact norm_add_le _ _
    _ = ‖foot (graph C i) x‖+‖(graph C i).g x‖ := by rw [norm_smul,(graph C i).unit,mul_one]
    _ ≤ _ := add_le_add (hA _ hx.1) (hB _ hx.2)

theorem prism_finite (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (i : Orientation C) {I : Set ℝ} (bI : Bornology.IsBounded I) :
    volume (prism C i I) < ⊤ :=
  (prism_bounded C op bnd i bI).measure_lt_top

theorem base_finite (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (i : Orientation C) : volume (base C i) < ⊤ :=
  prism_finite C op bnd i isCompact_Icc.isBounded

theorem base_measurable (i : Orientation C) : MeasurableSet (base C i) :=
  prism_measurable C i measurableSet_Icc

/-- The normal thickness times the unit-height volume gives the exact
volume of every measurable bounded normal prism. -/
theorem prism_volume (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (i : Orientation C) {I : Set ℝ} (m : MeasurableSet I) (bI : Bornology.IsBounded I) :
    volume.real (prism C i I) = volume.real I * volume.real (base C i) := by
  let G := graph C i
  let P := prism C i I
  let f := P.indicator (fun _ => (1:ℝ))
  have mp := prism_measurable C i m
  have fi : Integrable f := (integrable_indicator_iff mp).mpr
    (integrableOn_const (prism_finite C op bnd i bI).ne)
  have h := (Continuum.HeightIntegral.along G (measurable_const.indicator mp) fi).2
  have eq : fibres G f = (base C i).indicator (fun _ => volume.real I) := by
    funext x
    by_cases hs : x ∈ strip G
    · rw [fibres,indicator_of_mem hs]
      by_cases hf : foot G x ∈ face C i
      · have hb : x ∈ base C i := ⟨hf,hs⟩
        rw [indicator_of_mem hb]
        have e : (fun t : ℝ => f (foot G x+t • G.e)) = I.indicator (fun _ => (1:ℝ)) := by
          funext t
          have hmem : foot G x+t • G.e ∈ P ↔ t ∈ I := by
            change foot G (foot G x+t • G.e) ∈ face C i ∧ G.g (foot G x+t • G.e) ∈ I ↔ _
            rw [show foot G (foot G x+t • G.e) = foot G x from foot_shift C i x t,
              show G.g (foot G x+t • G.e) = t from height_shift C i x t,and_iff_right hf]
          by_cases ht : t ∈ I
          · exact (indicator_of_mem (hmem.mpr ht) _).trans (indicator_of_mem ht (fun _ : ℝ => (1:ℝ))).symm
          · exact (indicator_of_notMem (mt hmem.mp ht) _).trans (indicator_of_notMem ht (fun _ : ℝ => (1:ℝ))).symm
        rw [e,integral_indicator_const _ m,smul_eq_mul,mul_one]
      · have hb : x ∉ base C i := fun h => hf h.1
        rw [indicator_of_notMem hb]
        have e (t : ℝ) : f (foot G x+t • G.e) = 0 := by
          apply indicator_of_notMem
          intro hp
          apply hf
          have e : foot (graph C i) (foot (graph C i) x+t • (graph C i).e) ∈ face C i := hp.1
          rw [foot_shift C i x t] at e
          exact e
        simp [e]
    · have hb : x ∉ base C i := fun h => hs h.2
      rw [fibres,indicator_of_notMem hs,indicator_of_notMem hb]
  rw [eq,integral_indicator_const _ (base_measurable C i),integral_indicator_const _ mp,
    smul_eq_mul,smul_eq_mul,mul_one] at h
  exact h.symm.trans (mul_comm _ _)

def part (i : Orientation C) : Measure (Sphere (E d)) :=
  volume (base C i) • Measure.dirac (direction C i)

def area : Measure (Sphere (E d)) :=
  ∑ i : Orientation C, part C i

theorem part_finite (op : IsOpen U) (bnd : Bornology.IsBounded U) (i : Orientation C) :
    IsFiniteMeasure (part C i) := by
  refine ⟨?_⟩
  rw [part,smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  exact base_finite C op bnd i

theorem area_finite (op : IsOpen U) (bnd : Bornology.IsBounded U) : IsFiniteMeasure (area C) := by
  refine ⟨?_⟩
  rw [area,sum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  let := part_finite C op bnd i
  exact measure_lt_top _ _

theorem area_formula (op : IsOpen U) (bnd : Bornology.IsBounded U)
    {φ : Sphere (E d) → ℝ} (c : Continuous φ) :
    (∫ u, φ u ∂area C) =
      ∑ i : Orientation C, volume.real (base C i)*φ (direction C i) := by
  rw [area,integral_finsetSum_measure (fun i _ => by
    let := part_finite C op bnd i
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part,integral_smul_measure,integral_dirac,smul_eq_mul]
  rfl

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.prism_volume
#print axioms Lattice.CrossPoly.area_formula
