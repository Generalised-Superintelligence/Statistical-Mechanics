module

public import Continuum.WidthIntegral

/-!
# A continuous even area density independent of the spatial test domain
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
open Continuum.FaceScale (density)
open Continuum.ProjectedArea (half)
open Continuum.SurfaceModel (flat)
namespace Continuum.PlanarDensity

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

structure Represents (α : ℝ) (Γ : Window E) (n : ℕ) (φ : Sphere E → ℝ) : Prop where
  continuous : Continuous φ
  even : ∀ u, φ (flip u) = φ u
  formula : ∀ {D : Window E} {S : Finset (Patch D.region)} (a : Partition S),
    Smooth D.region → ExcessLimit.coefficient α D Γ n = ∫ u, φ u ∂half a

def sample (p : 0 < α) (Γ : Window E) (n k : ℕ) : C(Sphere E, ℝ) :=
  ⟨density b α Γ n (2^k),WidthIntegral.continuity b p Γ _ _⟩

theorem uniform (p : 0 < α) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1) :
    ∃ F : C(Sphere E, ℝ), Tendsto (sample b p Γ n) atTop (𝓝 F) := by
  obtain ⟨η,K,e,k,g⟩ := FaceScale.estimate b p h d
  have y : (2:ℝ)^(-η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos e)
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric _ K y
  intro m
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro u
  rw [dist_comm,Real.dist_eq]
  change |density b α Γ n (2^(m+1)) u - density b α Γ n (2^m) u| ≤ _
  rw [pow_succ',← Real.rpow_mul_natCast (by norm_num),mul_comm (-η),
    Real.rpow_natCast_mul (by norm_num)]
  exact g (one_le_pow₀ (by norm_num)) u

theorem integrate {P : ℕ → C(Sphere E, ℝ)} {F : C(Sphere E, ℝ)}
    (j : Tendsto P atTop (𝓝 F)) (μ : Measure (Sphere E)) [IsFiniteMeasure μ] :
    Tendsto (fun k => ∫ u, P k u ∂μ) atTop (𝓝 (∫ u, F u ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have v : Tendsto (fun k => ‖P k - F‖ * μ.real univ) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp j).mul_const (μ.real univ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  refine Eventually.of_forall fun k => ?_
  rw [← integral_sub (WidthIntegral.integrable μ (P k).continuous)
    (WidthIntegral.integrable μ F.continuous)]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (P k - F).norm_coe_le_norm x)

theorem represent (p : 0 < α) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1)
    {F : C(Sphere E, ℝ)} (j : Tendsto (sample b p Γ n) atTop (𝓝 F)) :
    Represents α Γ n F := by
  refine ⟨F.continuous,?_,?_⟩
  · intro u
    have m (v : Sphere E) : Tendsto (fun k => sample b p Γ n k v) atTop (𝓝 (F v)) :=
      ((continuous_eval_const v).tendsto F).comp j
    apply tendsto_nhds_unique (m (flip u))
    exact (m u).congr' (Eventually.of_forall fun k =>
      (WidthIntegral.even b p Γ n (2^k) u).symm)
  intro D S a s
  have w := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have l (e : OrthonormalBasis ι ℝ E) :=
    (ExcessLimit.local_formula e a p s h d).comp w
  have v := ((l b).add (l (b.map (LinearIsometryEquiv.neg ℝ)))).div_const 2
  rw [add_self_div_two] at v
  apply tendsto_nhds_unique _ (integrate j (half a))
  exact v.congr' (Eventually.of_forall fun k =>
    (WidthIntegral.formula b a p Γ n (2^k)).symm)

theorem exists_density (p : 0 < α) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) : ∃ φ, Represents α Γ n φ := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨F,j⟩ := uniform e p h d
  exact ⟨F,represent e p h d j⟩

end Continuum.PlanarDensity
