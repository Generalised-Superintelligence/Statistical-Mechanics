module

public import Continuum.BalanceLimit

/-!
# Local formula for the full area correction to the entropy–variance relation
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
open Continuum.SurfaceModel (flat)
open Continuum.TwoScaleLimit (Approx)
namespace Continuum.ExcessLimit

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {S : Finset (Patch D.region)} (a : Partition S)
variable {η : ℝ}

def normalized (α : ℝ) (D Γ : Window E) (n : ℕ) (L : ℝ) :=
  value α D (scale Γ L) / L^n

def coefficient (α : ℝ) (D Γ : Window E) (n : ℕ) :=
  limUnder atTop (normalized α D Γ n)

theorem estimate (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ η K q C : ℝ, 0 < η ∧ 0 ≤ K ∧ 0 < q ∧ 0 ≤ C ∧
      Approx (normalized α D Γ n) (flat b a α Γ n) (Module.finrank ℝ E) η K q C := by
  obtain ⟨η,K,u,k,j⟩ := BoxLocalization.approximation b p s h d
  obtain ⟨q,v,C,c,l⟩ := SurfaceModel.local_error b a p s Γ n
  refine ⟨η,K,q,C,u,k,v.1,c,?_⟩
  unfold Approx
  filter_upwards [l,self_mem_nhdsWithin] with t e m
  change 0 < t at m
  intro r i
  have z := zero_lt_one.trans_le i
  have w := j (L := r/t) (by positivity) i
  rw [show r/(r/t) = t by field_simp] at w
  exact (abs_sub_le _ (model b α D Γ n r t) _).trans (add_le_add w (e _ i))

theorem decay {F : ℝ → ℝ} (u : 0 < η)
    (h : ∀ᶠ L : ℝ in atTop, |F L-c| ≤ K*L^(-η)) : Tendsto F atTop (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [Real.dist_eq]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
  simpa using (tendsto_rpow_neg_atTop u).const_mul K

theorem expansion (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ η K ε C : ℝ, 0 < η ∧ 0 ≤ K ∧ 0 < ε ∧ 0 ≤ C ∧
      (∀ r : ℝ, 1 ≤ r → |flat b a α Γ n r - coefficient α D Γ n| ≤ K*r^(-η)) ∧
      ∀ᶠ L : ℝ in atTop, |normalized α D Γ n L - coefficient α D Γ n| ≤ C*L^(-ε) := by
  obtain ⟨η,K,q,C,u,k,v,c,g⟩ := estimate b a p s h d
  obtain ⟨A,ε,j,_,l,m⟩ := BalanceLimit.expansion u v g
  have e : coefficient α D Γ n = A := (decay j m).limUnder_eq
  rw [e]
  exact ⟨η,K,ε,2*K+C,u,k,j,by positivity,l,m⟩

theorem local_formula (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    Tendsto (flat b a α Γ n) atTop (𝓝 (coefficient α D Γ n)) := by
  obtain ⟨_,_,_,_,u,_,_,_,l,_⟩ := expansion b a p s h d
  exact decay u ((eventually_ge_atTop 1).mono l)

theorem remainder (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, |normalized α D Γ n L - coefficient α D Γ n| ≤ C*L^(-ε) := by
  obtain ⟨_,⟨a⟩⟩ := GraphVariance.chart s
  obtain ⟨_,_,ε,C,_,_,u,k,_,j⟩ := expansion (stdOrthonormalBasis ℝ E) a p s h d
  exact ⟨ε,C,u,k,j⟩

theorem limit (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    Tendsto (normalized α D Γ n) atTop (𝓝 (coefficient α D Γ n)) := by
  obtain ⟨_,_,u,_,j⟩ := remainder p s h d
  exact decay u j

theorem reciprocal (p : 0 < α) (s : Smooth D.region) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    coefficient α D Γ n = coefficient α Γ D n := by
  apply tendsto_nhds_unique (limit p s h d)
  apply (limit p h s d).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L l
  rw [normalized,normalized,TraceExcess.exchange p,ScalarChange.dilation l.ne' p]

end Continuum.ExcessLimit
