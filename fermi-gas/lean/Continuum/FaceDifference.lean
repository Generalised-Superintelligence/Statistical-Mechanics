module

public import Continuum.FaceMixed

/-!
# Uniform control of the second width differences of an integrated planar cut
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
namespace Continuum.FaceDifference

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

theorem restrict (p : 0 < α) (b : 0 < R) (m : X.region ⊆ closedBall (0:E) R)
    (Γ : Window E) (u : Sphere E) :
    total α Γ X u = ∫ s in Icc (-R) R, pair α Γ X u s := by
  unfold total
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s i
  exact TwoFaces.support p b m Γ u (lt_of_not_ge fun k => i (abs_le.mp k))

theorem integral (p : 0 < α) (b : 0 < R) (m : W.region ⊆ closedBall (0:E) R)
    (h : Cuts W X Y Z) (Γ : Window E) (u : Sphere E) :
    diff (fun Q => total α Γ Q u) X Y Z =
      ∫ s in Icc (-R) R, diff (fun Q => pair α Γ Q u s) X Y Z := by
  have i (Q : Window E) : IntegrableOn (pair α Γ Q u) (Icc (-R) R) :=
    (TwoFaces.integrable p Γ Q u).integrableOn
  have q := h.inside.trans m
  have j : Z.region ⊆ closedBall (0:E) R := fun _ v => q (Or.inr v)
  have k : (Band.union X Z).region ⊆ closedBall (0:E) R :=
    union_subset (fun _ v => q (Or.inl (Or.inl v))) j
  have l : (Band.union Y Z).region ⊆ closedBall (0:E) R :=
    union_subset (fun _ v => q (Or.inl (Or.inr v))) j
  simp only [diff]
  rw [restrict p b q,restrict p b j,restrict p b k,restrict p b l,
    ← integral_add (i _) (i _),← integral_add (i _) (i _)]
  exact (integral_sub ((i (combined X Y Z)).add (i Z))
    ((i (Band.union X Z)).add (i (Band.union Y Z)))).symm

theorem bound (p : 0 < α)
    (c : Control α W Γ (2*(M+HeightBand.cost E R)) n η K)
    (b : 0 < R) (m : W.region ⊆ closedBall (0:E) R)
    (h : Cuts W X Y Z) (x : Thin X.region R M) (y : Thin Y.region R M) (e : Thin Z.region R M)
    (g : Gap X Y 1) (l : 1 ≤ r) (u : Sphere E) :
    |diff (fun Q => total α (scale Γ r) Q u) X Y Z| ≤ (6*R*K)*r^n*r^(-η) := by
  rw [integral p b m h,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (s := Icc (-R) R)
    (C := 3*(K*r^n*r^(-η))) measure_Icc_lt_top (fun s _ => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact FaceMixed.point c m h x y e g l u s
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

def probe (α : ℝ) (Γ : Window E) (u : Sphere E) (w : ι → ℝ) :=
  total α Γ (box b w) u

theorem second_diff (Γ : Window E) (p : 0 < α) (u : Sphere E)
    (w : ι → ℝ) (i : ι) (a : ℝ) (l : 1 ≤ a) :
    second (probe b α Γ u) w i a =
      diff (fun Q => total α Γ Q u)
        (first b w i) (last b w i a) (middle b w i a) := by
  obtain ⟨x,y,z⟩ := AxisSlab.joins b w i a l
  rw [diff,x,y,z,AxisSlab.middle,slab,slab,
    TwoFaces.translate p,TwoFaces.translate p,
    add_sub_cancel_right,show a+2-1 = a+1 by ring]
  rfl

theorem curvature (p : 0 < α) (h : Smooth Γ.region)
    (d : Module.finrank ℝ E = n+1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ u : Sphere E,
      Curvature (probe b α (scale Γ r) u) (K*r^n*r^(-η)) := by
  obtain ⟨R,v,f⟩ := GrowingMask.radius (outer b)
  have m : (outer b).region ⊆ closedBall (0:E) R :=
    fun x j => mem_closedBall.mpr (by simpa using f x j)
  obtain ⟨η,K,a,k,g⟩ := MixedBound.control p
    (TubeVariation.variation (BoxTube.origin b _ R) m) h d
    (2*(BoxTube.cost E ι R + HeightBand.cost E R))
  refine ⟨η,6*R*K,a,by positivity,?_⟩
  intro r l u
  have j := zero_lt_one.trans_le l
  refine ⟨by positivity,?_⟩
  intro w i z c x y
  rw [second_diff b _ p u w z c x]
  exact bound p g v m (AxisSlab.cuts b w z c x y i) (AxisSlab.thin b w z _ _ _)
    (AxisSlab.thin b w z _ _ _) (AxisSlab.thin b w z _ _ _) (AxisSlab.gap b w z c x) l u

end Continuum.FaceDifference
