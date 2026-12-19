module

public import Lattice.CropTube
public import Lattice.BoxBoth
public import Lattice.PropagationFaces
public import Lattice.FlowCrops

/-!
# Uniform tube estimates after translating and rescaling a sample
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical Pointwise InnerProductSpace ContDiff
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid rect)
open Lattice.CropSecond
open Continuum.WidthOperator (Valid)
open Lattice.BoxCharge (area)
open Lattice.BoxQuiet (Same)
open Lattice.BoxScreen (Gap)
open Lattice.PropagationFaces
open Lattice.BoxBoth (Boundary)
open Lattice.Pattern (pattern)
open Lattice.SamplingPoly (FlatBoundary E)
open Continuum.GraphTube (pull tube Thin)
open Continuum.TubeCuts (affine)
open Lattice.CropTube (reach shift_bound physicalTube point_dist)
namespace Lattice.SlabThin

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Set (E d)}

def Uniform (S : Set (E d)) :=
  ∀ R : ℝ, ∃ K : ℝ, ∀ (b : E d) {k : ℝ}, 0 < k → Thin (pull S b k) R K

theorem smooth (bd : Bornology.IsBounded D) (s : Continuum.GraphWindow.Smooth (region D)) :
    Uniform (region D) := Continuum.GraphTube.uniform (Atoms.bounded bd) s

/-- Every change of scale moves the offsets but preserves the unit normals. -/
theorem flat (h : FlatBoundary S) : Uniform S := by
  intro R
  obtain ⟨F,hF,H⟩ := h
  let K := Continuum.HeightBand.cost (E d) R
  have hK : 0 ≤ K := by dsimp [K,Continuum.HeightBand.cost]; positivity
  refine ⟨(F.card:ℝ)*K,?_⟩
  intro b k hk
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hK,?_⟩
  intro t ht
  let a (f : E d × ℝ) := (f.2 - ⟪f.1,b⟫_ℝ) / k
  let layer (f : E d × ℝ) :=
    closedBall (0 : E d) R ∩ {x | |⟪f.1,x⟫_ℝ - a f| ≤ t}
  have cv : tube (pull S b k) R t ⊆ ⋃ f ∈ F, layer f := by
    rintro x ⟨u,y,hy,hyx⟩
    have v : b+k • y ∈ frontier S :=
      (show Continuous (fun x : E d => b+k • x) by fun_prop).frontier_preimage_subset S hy
    obtain ⟨f,hf,q⟩ := H _ v
    have e : ⟪f.1,y⟫_ℝ = a f := by
      rw [inner_add_right,real_inner_smul_right] at q
      apply (eq_div_iff hk.ne').mpr
      linarith
    refine mem_iUnion₂.mpr ⟨f,hf,mem_closedBall.mpr ((dist_zero_right _).le.trans u),?_⟩
    change |⟪f.1,x⟫_ℝ-a f| ≤ t
    rw [← e, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hF f hf,one_mul,← dist_eq_norm];exact hyx)
  have fin : volume (⋃ f ∈ F, layer f) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (s := closedBall (0 : E d) R) measure_closedBall_lt_top.ne
    intro x hx
    obtain ⟨f,_,m⟩ := mem_iUnion₂.mp hx
    exact m.1
  calc
    _ ≤ (volume (⋃ f ∈ F, layer f)).toReal := measureReal_mono cv fin
    _ ≤ ∑ f ∈ F, (volume (layer f)).toReal := measureReal_biUnion_finset_le F _
    _ ≤ ∑ _f ∈ F, K*t := by
      apply Finset.sum_le_sum
      intro f hf
      exact Continuum.HeightBand.bound (affine (hF f hf) (a f)) ht.le R
    _ = (F.card : ℝ)*K*t := by simp [mul_assoc]

def window (D : Set (d → ℝ)) (b : d → ℝ) (k : ℝ) : Set (d → ℝ) :=
  (fun x => b+k • x) ⁻¹' D

theorem region_window (D : Set (d → ℝ)) (b : d → ℝ) (k : ℝ) :
    region (window D b k) = pull (region D) (WithLp.toLp 2 b) k := by
  ext x
  simp only [region,window,pull,Set.mem_preimage,WithLp.ofLp_add,WithLp.ofLp_smul]

theorem sampling (bd : Bornology.IsBounded D) {L r : ℝ} (p : 0 < L) (q : 0 < r)
    {θ : d → ℝ} (t : θ ∈ unitCell) (l x : Grid d) :
    l + x ∈ sites bd L θ ↔
    latticeCast x ∈ r • window D (L⁻¹ • (latticeCast l + θ)) (r/L) := by
  rw [sampled bd L θ t,mem_smul_set_iff_inv_smul_mem₀ p.ne',
    mem_smul_set_iff_inv_smul_mem₀ q.ne',window,Set.mem_preimage,map_add]
  rw [smul_smul,show r/L*r⁻¹ = L⁻¹ by field_simp,← smul_add,add_right_comm]

#print axioms flat
#print axioms sampling

end Lattice.SlabThin
