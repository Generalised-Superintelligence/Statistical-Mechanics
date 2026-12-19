module

public import Continuum.SectionCoordinates

/-!
# Product windows in orthonormal coordinates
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
namespace Continuum.Cylinder

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}

def product (I : Window ℝ) (A : Window (Plane n)) : Window E where
  region := (split b) ⁻¹' (I.region ×ˢ A.region)
  measurable := (I.measurable.prod A.measurable).preimage (split b).measurable
  bounded := by
    obtain ⟨r,p,g⟩ := GrowingMask.radius I
    obtain ⟨s,q,h⟩ := GrowingMask.radius A
    refine (isBounded_closedBall (x := (0:E)) (r := r+s)).subset ?_
    intro x k
    have y := g _ k.1
    have z := h _ k.2
    rw [Real.norm_eq_abs] at y
    rw [mem_closedBall,dist_zero_right]
    nlinarith [SectionCoordinates.pythagoras b x,sq_abs (split b x).1,
      abs_nonneg (split b x).1,norm_nonneg (split b x).2]

theorem preserves_product (I : Window ℝ) (A : Window (Plane n)) :
    MeasurePreserving (split b) (volume.restrict (product b I A).region)
      ((volume.restrict I.region).prod (volume.restrict A.region)) := by
  rw [Measure.prod_restrict]
  exact (preserves b).restrict_preimage (I.measurable.prod A.measurable)

theorem mass (I : Window ℝ) (A : Window (Plane n)) :
    volume.real (product b I A).region = volume.real I.region * volume.real A.region := by
  have h := (preserves b).measure_preimage (I.measurable.prod A.measurable).nullMeasurableSet
  change volume (product b I A).region = volume.prod volume (I.region ×ˢ A.region) at h
  rw [Measure.prod_prod] at h
  rw [Measure.real,h,ENNReal.toReal_mul]
  rfl

theorem integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (I : Window ℝ) (A : Window (Plane n)) (f : ℝ × Plane n → G) :
    (∫ x in (product b I A).region, f (split b x)) =
    ∫ z, f z ∂(volume.restrict I.region).prod (volume.restrict A.region) :=
  (preserves_product b I A).integral_comp' f

def interval (L : ℝ) : Window ℝ := ⟨Ico 0 L,measurableSet_Ico,isBounded_Ico _ _⟩

def base (w : Fin (n+1) → ℝ) :=
  box (EuclideanSpace.basisFun (Fin n) ℝ) (fun j => w j.succ)

theorem lengths (v : Valid w) :
    volume.real (base w).region = SlabLimit.area 0 w := by
  let _ : DecidableEq (Fin (n+1)) := Classical.typeDecidableEq _
  have e : (∏ j : Fin n, w j.succ) = SlabLimit.area 0 w := by
    let f := update w (0 : Fin (n+1)) 1
    have j : (∏ k, f k) = ∏ i : Fin n, w i.succ := by
      rw [Fin.prod_univ_succ]
      simp [f]
    rw [← j,← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (n+1))),
      show f 0 = 1 by simp [f],one_mul]
    exact Finset.prod_congr rfl fun _ k => update_of_ne (Finset.mem_erase.mp k).1 _ _
  rw [base,Rectangles.mass _ (show 0 ≤ (fun j : Fin n => w j.succ) from
    fun j => (v j.succ).1)]
  exact e

theorem base_box (x : Plane n) :
    x ∈ (base w).region ↔ ∀ j, x j ∈ Ico 0 (w j.succ) := by
  change (∀ j, ⟪EuclideanSpace.basisFun (Fin n) ℝ j,x⟫_ℝ ∈ Ico 0 (w j.succ)) ↔ _
  simp only [← OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_repr]

omit [FiniteDimensional ℝ E] in
theorem section_eq (w : Fin (n+1) → ℝ) (L : ℝ) (p : 0 < r) :
    sectionBox b w 0 L r = product b (interval L) (scale (base w) r) := by
  let _ : DecidableEq (Fin (n+1)) := Classical.typeDecidableEq _
  have z : scale (base w) r = base (r • w) :=
    Rectangles.scale_box _ _ p
  rw [z]
  apply Rectangles.ext
  intro x
  change (∀ j, ⟪b j,x⟫_ℝ ∈ Ico 0 (update (r • w) 0 L j)) ↔
    (split b x).1 ∈ Ico 0 L ∧ (split b x).2 ∈ (base (r • w)).region
  rw [Fin.forall_fin_succ,base_box,SectionCoordinates.first]
  simp only [update_self,update_of_ne (Fin.succ_ne_zero _),SectionCoordinates.next]

end Continuum.Cylinder
