module

public import Continuum.EntropyArea

/-!
# The translation-invariant pair of opposite half-space cuts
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
namespace Continuum.TwoFaces

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def flip (u : Sphere E) : Sphere E := ⟨-(u:E),by simp⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem involutive (u : Sphere E) : flip (flip u) = u :=
  Subtype.ext (neg_neg (u:E))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem antipodal : Continuous (flip : Sphere E → Sphere E) :=
  continuous_subtype_val.neg.subtype_mk _

def pair (α : ℝ) (Γ X : Window E) (u : Sphere E) (s : ℝ) :=
  value α (mask X u s) Γ + value α (mask X (flip u) (-s)) Γ - value α X Γ

def total (α : ℝ) (Γ X : Window E) (u : Sphere E) := ∫ s, pair α Γ X u s

theorem split (α : ℝ) (Γ X : Window E) (u : Sphere E) (h : s ≠ 0) :
    pair α Γ X u s = profile α Γ X u s + profile α Γ X (flip u) (-s) := by
  unfold pair profile PlaneMask.energy
  rcases lt_or_gt_of_ne h with l|l
  · rw [indicator_of_mem (mem_Iio.mpr l),indicator_of_notMem
      (show -s ∉ Iio (0:ℝ) by simp [l.le])]
    ring
  rw [indicator_of_notMem (show s ∉ Iio (0:ℝ) from not_lt.mpr l.le),
    indicator_of_mem (mem_Iio.mpr (neg_neg_of_pos l))]
  ring

theorem split_ae (α : ℝ) (Γ X : Window E) (u : Sphere E) :
    pair α Γ X u =ᵐ[volume] fun s => profile α Γ X u s + profile α Γ X (flip u) (-s) := by
  have j : ∀ᵐ s : ℝ, s ≠ 0 := by rw [ae_iff];simp
  exact j.mono fun _ h => split α Γ X u h

theorem integrable (p : 0 < α) (Γ X : Window E) (u : Sphere E) :
    Integrable (pair α Γ X u) :=
  ((FlatSlice.integrable α Γ X p u).add
    (FlatSlice.integrable α Γ X p (flip u)).comp_neg).congr (split_ae α Γ X u).symm

theorem sum (p : 0 < α) (Γ X : Window E) (u : Sphere E) :
    total α Γ X u = FlatSlice.integral α Γ X u + FlatSlice.integral α Γ X (flip u) := by
  rw [total,integral_congr_ae (split_ae α Γ X u),integral_add
    (FlatSlice.integrable α Γ X p _) (FlatSlice.integrable α Γ X p _).comp_neg,
    integral_neg_eq_self]
  rfl

theorem continuous (p : 0 < α) (Γ X : Window E) : Continuous (total α Γ X) := by
  simp_rw [funext (sum p Γ X)]
  exact (FlatSlice.continuous _ _ _ p).add ((FlatSlice.continuous _ _ _ p).comp antipodal)

theorem even (p : 0 < α) (Γ X : Window E) (u : Sphere E) :
    total α Γ X (flip u) = total α Γ X u := by
  rw [sum p,sum p Γ X u,involutive,add_comm]

theorem support (p : 0 < α) (b : 0 < R) (w : X.region ⊆ closedBall (0:E) R)
    (Γ : Window E) (u : Sphere E) (g : R < |s|) : pair α Γ X u s = 0 := by
  rw [split α Γ X u (abs_pos.mp (b.trans g)),FlatSlice.support α Γ X p w u g,
    FlatSlice.support α Γ X p w (flip u) (by rwa [abs_neg]),zero_add]

omit [FiniteDimensional ℝ E] in
theorem moved (X : Window E) (u : Sphere E) (s : ℝ) (v : E) :
    mask (move X v) u s = move (mask X u (s+⟪(u:E),v⟫_ℝ)) v := by
  apply Rectangles.ext
  intro x
  change x-v ∈ X.region ∧ ⟪(u:E),x⟫_ℝ+s < 0 ↔
    x-v ∈ X.region ∧ ⟪(u:E),x-v⟫_ℝ + (s+⟪(u:E),v⟫_ℝ) < 0
  rw [inner_sub_right,sub_add_add_cancel]

theorem translate (p : 0 < α) (Γ X : Window E) (u : Sphere E) (v : E) :
    total α Γ (move X v) u = total α Γ X u := by
  unfold total
  rw [← integral_add_right_eq_self (pair α Γ X u) ⟪(u:E),v⟫_ℝ]
  congr 1
  ext s
  have l : ⟪(flip u:E),v⟫_ℝ = -⟪(u:E),v⟫_ℝ := inner_neg_left _ _
  simp only [pair,moved,TraceExcess.move p,l,neg_add]

end Continuum.TwoFaces
