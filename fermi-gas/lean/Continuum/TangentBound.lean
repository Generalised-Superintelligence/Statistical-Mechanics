module

public import Continuum.BoxLayer

/-!
# Quantitative tangent-plane approximation on the normal fibres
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
namespace Continuum.TangentBound

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

def rate (d : ℕ) (r t q : ℝ) := t^q*(r^d)^2

def price (P : Patch U) (R K q : ℝ) :=
  K*(TangentSlice.cost P R)^q * (2*width P R)

theorem line_bound (p : 0 < α) (Γ W : Window E) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
    ∀ {D X : Window E} {P : Patch D.region} {R r t M : ℝ},
      0 < R → X.region ⊆ W.region → W.region ⊆ closedBall (0:E) R → 1 ≤ r → 0 < t →
      Layer D.region R t M (layer α D Γ X r t) → t*width P R ≤ P.r →
      Fits P R t (layer α D Γ X r t) (FlatSlice.integral α (scale Γ r) X)
        (price P R K q * rate (Module.finrank ℝ E) r t q) := by
  obtain ⟨q,h,K,k,l⟩ := TraceModulus.holder W Γ p
  refine ⟨q,h,K,k,?_⟩
  intro D X P R r t M b x w i u v e y a
  have j := SurfacePatch.range P (SurfacePatch.inside P a)
  have y' := zero_lt_one.trans_le j.1
  have m := x.trans w
  have z := FlatSlice.rescaled α (scale Γ r) X p m (direction P y)
    y' (mul_le_mul_of_nonneg_right j.2 b.le)
  let C := K*(r^Module.finrank ℝ E)^2 * (TangentSlice.cost P R*t)^q
  have s (s : ℝ) (g : s ∈ segment P R) :
      ‖layer α D Γ X r t (line P t y s) -
        profile α (scale Γ r) X (direction P y) (s/jac P (foot P.G y))‖ ≤ C := by
    rw [Real.norm_eq_abs,TangentSlice.compare a u b e g]
    exact l (inter_subset_left.trans x) (inter_subset_left.trans x) i
      (TangentSlice.distance a u m e g)
  have d : (P.K:ℝ)*R = width P R := rfl
  rw [d] at z
  change (∫ s in GraphLayer.segment P R, profile α (scale Γ r) X (direction P y)
    (s/jac P (foot P.G y))) = _ at z
  rw [← z,← integral_sub (LocalFibres.line_int v P y)
    (FlatSlice.scaled_integrable α (scale Γ r) X p (direction P y) (jac P (foot P.G y))
      (width P R)),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (s := GraphLayer.segment P R)
    measure_Icc_lt_top s).trans_eq ?_
  have n : 0 ≤ width P R := mul_nonneg P.K.coe_nonneg b.le
  rw [GraphLayer.segment,Real.volume_real_Icc_of_le (by linarith)]
  unfold C price rate
  rw [Real.mul_rpow (TangentSlice.positive _ _) u.le]
  ring

theorem uniform {S : Finset (Patch D.region)} (a : Partition S)
    (p : 0 < α) (v : Variation D M) (W Γ : Window E) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ {r : ℝ} {X : Window E}, 1 ≤ r → X.region ⊆ W.region →
      |(∫ z, layer α D Γ X r t z)/t -
        ∫ u, FlatSlice.integral α (scale Γ r) X u ∂area a| ≤
        C * rate (Module.finrank ℝ E) r t q := by
  obtain ⟨R,b,e⟩ := GrowingMask.radius W
  have w : W.region ⊆ closedBall (0:E) R := fun y j =>
    mem_closedBall.mpr (by simpa using e y j)
  obtain ⟨q,h,K,k,l⟩ := line_bound p Γ W
  obtain ⟨B,d,j⟩ := BoxLayer.bound p v b w Γ
  obtain ⟨C,c,o⟩ := SurfaceTransfer.bound a b (fun P => price P R K q / (B+1))
  refine ⟨q,h,C*(B+1),by positivity,?_⟩
  filter_upwards [o,ShiftLayer.small S R,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with t g s u f
  change 0 < t at u
  change t < 1 at f
  intro r X i x
  have z := j x i u
  have m : 1 ≤ r^Module.finrank ℝ E := one_le_pow₀ i
  have k' : t ≤ t^q := by
    simpa using (Real.rpow_le_rpow_of_exponent_ge u f.le h.2.le)
  rw [mul_assoc]
  refine g (by unfold rate; positivity) ?_ z (FlatSlice.continuous _ _ _ p) ?_
  · unfold rate
    rw [mul_left_comm (B+1)]
    exact mul_le_mul k' (mul_le_mul (by linarith)
      (by nlinarith) (by positivity) (by positivity)) (by positivity) (by positivity)
  · intro P y
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact l b x w i u z (s P y)

end Continuum.TangentBound
