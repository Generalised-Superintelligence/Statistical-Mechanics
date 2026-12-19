module

public import Continuum.GraphVariance

/-!
# Symmetric differences of half-space cuts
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
namespace Continuum.PlaneMask

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

def below (u : Sphere E) (s : ℝ) := {x | ⟪(u:E),x⟫_ℝ + s < 0}

omit [FiniteDimensional ℝ E] in
theorem measured (u : Sphere E) (s : ℝ) : MeasurableSet (below u s) :=
  measurableSet_lt (by fun_prop) measurable_const

def mask (X : Window E) (u : Sphere E) (s : ℝ) := cut X (measured u s)

theorem difference (m : X.region ⊆ closedBall (0:E) R)
    (h : MeasurableSet U) (u : Sphere E) (s : ℝ) (p : 0 ≤ c)
    (b : ∀ x ∈ X.region, c < |⟪(u:E),x⟫_ℝ+s| → (x ∈ U ↔ x ∈ below u s)) :
    volume.real (symmDiff (cut X h).region (mask X u s).region) ≤ HeightBand.cost E R*c := by
  let G := TubeCuts.affine (Directions.unit u) (-s)
  refine (measureReal_mono ?_ (HeightBand.finite G R c)).trans (HeightBand.bound G p R)
  intro x i
  have v : x ∈ X.region ∧ ¬(x ∈ U ↔ x ∈ below u s) := by
    change x ∈ symmDiff (X.region ∩ U) (X.region ∩ below u s) at i
    simp only [mem_symmDiff,mem_inter_iff] at i
    tauto
  refine ⟨m v.1,?_⟩
  change |⟪(u:E),x⟫_ℝ - -s| ≤ c
  rw [sub_neg_eq_add]
  exact le_of_not_gt (fun j => v.2 (b _ v.1 j))

theorem sign {a b c : ℝ} (h : |b-a| ≤ c) (k : c < |a|) : b < 0 ↔ a < 0 := by
  rw [abs_le] at h
  rcases lt_abs.mp k with f|f <;> constructor <;> intro <;> linarith

theorem variation (m : X.region ⊆ closedBall (0:E) R) (p : 0 < R)
    (u ν : Sphere E) (s t : ℝ) :
    volume.real (symmDiff (mask X ν t).region (mask X u s).region) ≤
      HeightBand.cost E R * (dist ν u * R + |t-s|) := by
  apply difference m (measured ν t) u s (by positivity)
  intro x i k
  have b : ‖x‖ ≤ R := (dist_zero_right x).ge.trans (mem_closedBall.mp (m i))
  apply sign _ k
  rw [add_sub_add_comm,← inner_sub_left]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [Subtype.dist_eq,dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

def energy (α : ℝ) (Γ X : Window E) (u : Sphere E) (s : ℝ) :=
  value α (mask X u s) Γ

theorem continuous (p : 0 < α) (Γ X : Window E) :
    Continuous (fun a : Sphere E × ℝ => energy α Γ X a.1 a.2) := by
  obtain ⟨R,k,b⟩ := GrowingMask.radius X
  have m : X.region ⊆ closedBall (0:E) R := fun x i =>
    mem_closedBall.mpr ((dist_zero_right x).le.trans (b x i))
  obtain ⟨q,h,K,_,l⟩ := TraceModulus.holder X Γ p
  have g : scale Γ 1 = Γ := by cases Γ; simp [scale]
  apply continuous_iff_continuousAt.mpr
  intro a
  have y : Continuous (fun z : Sphere E × ℝ => K *
      (HeightBand.cost E R * (dist a.1 z.1*R + |a.2-z.2|))^q) :=
    continuous_const.mul ((Real.continuous_rpow_const h.1.le).comp (by fun_prop))
  have t := y.tendsto a
  simp only [dist_self,zero_mul,sub_self,abs_zero,add_zero,mul_zero,
    Real.zero_rpow h.1.ne'] at t
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => dist_nonneg) ?_
  intro z
  have d := l (X := mask X a.1 a.2) (Y := mask X z.1 z.2) inter_subset_left
    inter_subset_left le_rfl (variation m k z.1 a.1 z.2 a.2)
  rw [g,one_pow,one_pow,mul_one] at d
  dsimp only
  rw [dist_comm,Real.dist_eq]
  exact d

end Continuum.PlaneMask
