module

public import Lattice.CropDrift
public import Lattice.PatternSection
public import Lattice.CrossPolyVariance

/-!
# Uniform estimates for the geometry of a lattice sample
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.ConvexSample Lattice.Rescale Lattice.CropBox
open Lattice.Atoms Lattice.Sampling Lattice.TubeCounting Lattice.Pattern
open Continuum.Directions Continuum.SpectralBody
open Continuum.GraphWindow (Smooth)
namespace Lattice.CropGeometry

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

theorem distance_eq (A B : Finset (Grid d)) :
    distance A B = ((A \ B).card : ℝ) + (B \ A).card := by
  have e : (fun i => |hit A i-hit B i|) = fun i => hit (A\B) i+hit (B\A) i := by
    funext i
    by_cases h : i ∈ A <;> by_cases g : i ∈ B <;> norm_num [hit,h,g]
  rw [distance, e, Summable.tsum_add (PatternLoss.summable_hit _) (PatternLoss.summable_hit _),
    PatternLoss.hit_sum,PatternLoss.hit_sum]

theorem shift_distance (bd : Bornology.IsBounded D)
    (t : ∀ R, ∃ K, Continuum.GraphTube.Thin (region D) R K) :
    ∃ J : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      areaInv d L * distance (sites bd L θ) (sites bd L φ) ≤ J := by
  obtain ⟨R,rad⟩ := (Atoms.bounded bd).exists_norm_le
  obtain ⟨K,b⟩ := t (R+cellDiameter d)
  refine ⟨2*cellDiameter d*K, ?_⟩
  intro L h θ ht φ hp
  have v := changes D R rad h (sites bd L θ) (sites bd L φ) θ φ ht hp
    (sampled bd L θ ht) (sampled bd L φ hp)
  rw [distance_eq]
  exact (mul_le_mul_of_nonneg_left v (show 0 ≤ areaInv d L by unfold areaInv;positivity)).trans
    (normalized_tube_bound D b h)

structure Regular (D : Set (d → ℝ)) (bd : Bornology.IsBounded D) : Prop where
  op : IsOpen D
  tube : CropTube.Uniform D bd
  model : ∃ ν : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure ν ∧
    ∃ K, Models (angular (region D)) ν K
  exits : ∃ H : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ y,
    |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H
  changes : ∃ J : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
    areaInv d L*distance (sites bd L θ) (sites bd L φ) ≤ J

def Short (bd : Bornology.IsBounded D) (β : ℝ) : Prop :=
  ∃ H : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ y, ‖vec y‖ ≤ L^β →
    |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H/L^β

variable [Nonempty d]

theorem smooth (op : IsOpen D) (bd : Bornology.IsBounded D) (sm : Smooth (region D)) :
    Regular D bd := by
  obtain ⟨ν,f,M,m⟩ := TubeExpansion.smooth_model op bd sm
  exact ⟨op,CropTube.active_smooth D bd sm,⟨ν,f,M,m⟩,smooth_bound D op bd sm,
    shift_distance bd (Continuum.GraphTube.thin (Atoms.bounded bd) sm)⟩

theorem smooth_short (op : IsOpen D) (bd : Bornology.IsBounded D) (sm : Smooth (region D))
    {N : ℕ} (h : PatternSection.SectionBound D N) : Short bd (1/4) := by
  obtain ⟨C,_,b⟩ := PatternSection.uniform_short_discrepancy D op bd sm h
  exact ⟨C,b⟩

omit [Nonempty d] in
theorem poly (op : IsOpen D) (bd : Bornology.IsBounded D) (A : CrossPoly.Cover (region D))
    (reg : interior (closure (region D)) = region D) :
    Regular D bd ∧ Short bd (1/5) := by
  have flat : SamplingPoly.FlatBoundary (region D) := ⟨A.F,A.unit,fun x hx => A.contains x hx⟩
  let f := CrossPoly.halfArea_finite A (Atoms.opened op) (Atoms.bounded bd)
  obtain ⟨M,m⟩ := CrossPoly.spectral_models A (Atoms.opened op) (Atoms.bounded bd) reg
  obtain ⟨H,hH,b⟩ := SamplingPoly.flat_bound D op bd flat
  obtain ⟨K,hK,k⟩ := CrossPoly.uniform_long_defect D op bd flat reg
  refine ⟨⟨op,CropTube.active_flat D bd flat,⟨_,f,M,m⟩,⟨H,b⟩,shift_distance bd flat.thin⟩,
    H+3*M+K*(3+cellDiameter d)^2,?_⟩
  intro L p θ ht y short
  exact CrossPoly.short_discrepancy_of_bound D op bd _ m hH hK p θ y
    (b L p θ ht) (fun n hn => k y n L p hn θ ht) short

#print axioms poly
#print axioms smooth
#print axioms smooth_short

end Lattice.CropGeometry
