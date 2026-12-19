module

public import Continuum.FaceDifference

/-!
# Rescaling the cut and estimating the dyadic change in the planar density
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.GraphAtlas (Atlas)
open Continuum.GraphTaylor (normal)
open Continuum.HeightIntegral (strip fibres)
open Continuum.GraphTube (tube Thin)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.GraphWeights (Good Partition)
open Continuum.SurfacePatch (base direction jac weight)
open Continuum.GraphLayer (Layer width segment line)
open Continuum.LocalFibres (Fits portion)
open Continuum.GraphArea (area)
open Continuum.WindowSlice (cut slice)
open Continuum.WindowVariation (Variation)
open Continuum.BoxLocalization (layer model)
open Continuum.Band (finite)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.FlatSlice (profile)
open Continuum.WidthOperator (applyAll Valid slope delta)
open Continuum.TangentBound (rate)
open Continuum.Band (move)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthChange (Curvature second)
open Continuum.FaceDifference (probe)
namespace Continuum.FaceScale

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

variable {Z : Window E} {η : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

theorem dilation (X : Window E) (u : Sphere E) (s : ℝ) (l : 0 < L) :
    mask (scale X L) u s = scale (mask X u (s/L)) L := by
  apply Rectangles.ext
  intro x
  change x ∈ L • X.region ∧ ⟪(u:E),x⟫_ℝ+s < 0 ↔ x ∈ L • (mask X u (s/L)).region
  rw [mem_smul_set_iff_inv_smul_mem₀ l.ne',mem_smul_set_iff_inv_smul_mem₀ l.ne']
  change _ ↔ L⁻¹ • x ∈ X.region ∧ ⟪(u:E),L⁻¹ • x⟫_ℝ+s/L < 0
  rw [real_inner_smul_right,inv_mul_eq_div,← add_div,div_lt_iff₀ l,zero_mul]

theorem rescale (p : 0 < α) (Γ X : Window E) (u : Sphere E) (r : ℝ) (l : 0 < L) :
    total α (scale Γ r) (scale X L) u = L*total α (scale Γ (L*r)) X u := by
  have j : scale (scale Γ r) L = scale Γ (L*r) := by
    apply Rectangles.ext
    intro x
    change x ∈ L • r • Γ.region ↔ x ∈ (L*r) • Γ.region
    rw [smul_smul]
  have e (s : ℝ) : pair α (scale Γ r) (scale X L) u s =
      pair α (scale Γ (L*r)) X u (s/L) := by
    simp only [pair,dilation _ _ _ l,ScalarChange.dilation l.ne' p,j,neg_div]
  unfold total
  simp_rw [e]
  have a := volume.integral_comp_smul_of_nonneg (pair α (scale Γ (L*r)) X u) L⁻¹
    (hR := (inv_pos.mpr l).le)
  simpa only [Module.finrank_self,pow_one,inv_inv,smul_eq_mul,inv_mul_eq_div] using a

def density (α : ℝ) (Γ : Window E) (n : ℕ) (r : ℝ) (u : Sphere E) :=
  applyAll (probe b α (scale Γ r) u) / r^n

theorem change (p : 0 < α) (Γ : Window E) (u : Sphere E) (r : ℝ)
    (d : Module.finrank ℝ E = n+1) :
    applyAll (fun w => probe b α (scale Γ r) u ((2:ℝ) • w)) / 2^Fintype.card ι =
      applyAll (probe b α (scale Γ (2*r)) u) / 2^n := by
  have j (w : ι → ℝ) : probe b α (scale Γ r) u ((2:ℝ) • w) =
      2 * probe b α (scale Γ (2*r)) u w := by
    rw [probe,← Rectangles.scale_box b w (by norm_num : (0:ℝ)<2),
      rescale p _ _ _ _ (by norm_num)]
    rfl
  simp_rw [j]
  rw [applyAll,WidthOperator.factor,applyAll,← BoxEstimator.card b,d,pow_succ]
  field_simp

theorem estimate (p : 0 < α) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ u : Sphere E,
      |density b α Γ n (2*r) u - density b α Γ n r u| ≤ K*r^(-η) := by
  obtain ⟨η,K,l,k,g⟩ := FaceDifference.curvature b p h d
  refine ⟨η,4^Fintype.card ι*K,l,by positivity,?_⟩
  intro r j u
  have a := zero_lt_one.trans_le j
  have w := WidthChange.simultaneous (g j u)
  rw [change b p _ _ _ d] at w
  rw [density,density,mul_pow,div_mul_eq_div_div,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < r^n),div_le_iff₀ (by positivity)]
  exact w.trans_eq (by ring)

end Continuum.FaceScale
