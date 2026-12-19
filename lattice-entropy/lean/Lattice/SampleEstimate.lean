module

public import Lattice.SlabResponse

/-!
# Absolute sampling errors, including a uniform bound for windows with bounded sections
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid)
open Lattice.CropDrift (avgError mean abs_integrable constants)
open Lattice.Cooling (occupation valid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
namespace Lattice.SampleEstimate

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}

/-- The second assertion is required when the geometric hypothesis P holds. -/
structure Error (bd : Bornology.IsBounded D) (P : Prop) (Q : Finset (Grid d) → ℝ)
    (L a η : ℝ) : Prop where
  average : avgError bd Q L a ≤ η
  sample : P → ∀ θ ∈ unitCell, |areaInv d L*Q (sites bd L θ)-a| ≤ η

theorem of_all (op : IsOpen D) (p : 1 ≤ L)
    (u : ∀ θ ∈ unitCell, |areaInv d L*Q (sites bd L θ)-a| ≤ η) :
    Error bd P Q L a η :=
  ⟨(setIntegral_mono_on (abs_integrable op bd p Q a) (constants d η)
    ShiftTrace.cell_measurable u).trans_eq (ShiftTrace.cell_const η),fun _ => u⟩

theorem enlarge (h : Error bd P Q L a η) (v : η ≤ C) : Error bd P Q L a C :=
  ⟨h.average.trans v,fun e θ t => (h.sample e θ t).trans v⟩

theorem center (op : IsOpen D) (p : 1 ≤ L)
    (h : Error bd P Q L a η) (v : |a-b| ≤ B) : Error bd P Q L b (η+B) := by
  have i := abs_integrable op bd p Q a
  have j := constants d B
  constructor
  · refine (setIntegral_mono_on (abs_integrable op bd p Q b)
      (i.add j) ShiftTrace.cell_measurable ?_).trans ?_
    · intro θ _
      exact (abs_sub_le _ a b).trans (add_le_add le_rfl v)
    · simp only [Pi.add_apply]
      rw [integral_add i j,ShiftTrace.cell_const]
      exact add_le_add h.average le_rfl
  · intro e θ t
    exact (abs_sub_le _ a b).trans (add_le_add (h.sample e θ t) v)

theorem mean_bound (op : IsOpen D) (p : 1 ≤ L) (h : Error bd P Q L a η) :
    |mean bd Q L-a| ≤ η := by
  have i := (ShiftTrace.sites_integrable op bd (zero_lt_one.trans_le p) Q).const_mul
    (areaInv d L)
  have k := integral_sub i (constants d a)
  rw [integral_const_mul,ShiftTrace.cell_const] at k
  rw [mean,ShiftTrace.mean,← k]
  exact (abs_integral_le_integral_abs ..).trans h.average

theorem compose (op : IsOpen D) (p : 1 ≤ L) (h : Error bd P Q L a η)
    (v : Error bd P R L b B) {S : Finset (Grid d) → ℝ}
    (e : ∀ U, S U = Q U+c*R U) : Error bd P S L (a+c*b) (η+|c| * B) := by
  have i := abs_integrable op bd p Q a
  have j := (abs_integrable op bd p R b).const_mul |c|
  have t (U : Finset (Grid d)) :
      |areaInv d L*S U-(a+c*b)| ≤ |areaInv d L*Q U-a| + |c| * |areaInv d L*R U-b| := by
    rw [e,show areaInv d L*(Q U+c*R U)-(a+c*b) =
      areaInv d L*Q U-a+c*(areaInv d L*R U-b) by ring,← abs_mul]
    exact abs_add_le ..
  constructor
  · refine (setIntegral_mono_on (abs_integrable op bd p S (a+c*b))
      (i.add j) ShiftTrace.cell_measurable (fun θ _ => t (sites bd L θ))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i j,integral_const_mul]
    exact add_le_add h.average (mul_le_mul_of_nonneg_left v.average (abs_nonneg _))
  · intro z θ ht
    exact (t _).trans (add_le_add (h.sample z θ ht)
      (mul_le_mul_of_nonneg_left (v.sample z θ ht) (abs_nonneg _)))

theorem change (op : IsOpen D) (p : 1 ≤ L) (h : Error bd P Q L a η)
    (v : ∀ θ ∈ unitCell, |areaInv d L*(R (sites bd L θ)-Q (sites bd L θ))| ≤ B) :
    Error bd P R L a (η+B) := by
  have z := of_all (P:=P) (Q:=fun U => R U-Q U) (a:=0) op p
    (bd:=bd) (η:=B) (by simpa using v)
  have u := compose (c:=1) (S:=R) op p h z (fun U => by ring)
  simpa using u

theorem shrink (p : 1 ≤ L) (c : 0 ≤ C) (b : δ ≤ β) : C/L^β ≤ C/L^δ :=
  div_le_div_of_nonneg_left c (by positivity) (Real.rpow_le_rpow_of_exponent_le p b)

theorem combine (p : 1 ≤ L) (h : 0 ≤ C) (k : 0 ≤ B) :
    C/L^δ+B/L^β ≤ (C+B)/L^(min δ β) := by
  rw [add_div]
  exact add_le_add (shrink p h (min_le_left ..)) (shrink p k (min_le_right ..))

#print axioms mean_bound
#print axioms compose
#print axioms change

end Lattice.SampleEstimate
