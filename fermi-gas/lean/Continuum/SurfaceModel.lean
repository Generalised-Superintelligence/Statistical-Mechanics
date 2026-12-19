module

public import Continuum.TangentBound

/-!
# Freezing the boundary inside the alternating box sum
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
namespace Continuum.SurfaceModel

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

omit [Fintype ι] in
theorem sum_bound (l : List ι) {F : (ι → ℝ) → ℝ}
    (h : ∀ w, Valid w → |F w| ≤ M) {x : ι → ℝ} (v : Valid x) :
    |delta l 1 F x| ≤ 2^l.length * M := by
  induction l generalizing M F with
  | nil => simpa [delta] using h x v
  | cons i l ih =>
    have w (w) (j : Valid w) : |slope i 1 F w| ≤ 2*M := by
      have c := h _ (WidthOperator.change j i (t := 2*1) (by constructor <;> norm_num))
      have d := h _ (WidthOperator.change j i (t := 1) (by constructor <;> norm_num))
      unfold WidthOperator.slope
      rw [div_one,two_mul M]
      exact (abs_sub _ _).trans (add_le_add c d)
    rw [delta,List.length_cons,pow_succ,mul_assoc]
    exact ih w

theorem apply_bound {F G : (ι → ℝ) → ℝ} (h : ∀ w, Valid w → |F w - G w| ≤ M) :
    |applyAll F - applyAll G| ≤ 2^Fintype.card ι * M := by
  unfold applyAll
  rw [← WidthOperator.sub]
  simpa using sum_bound (F := F-G) Finset.univ.toList h WidthOperator.zero

def flat (α : ℝ) (Γ : Window E) (n : ℕ) (r : ℝ) :=
  applyAll (fun w => ∫ u, FlatSlice.integral α (scale Γ r) (box b w) u ∂area a) / r^n

theorem local_error (p : 0 < α) (s : Smooth D.region) (Γ : Window E) (n : ℕ) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r : ℝ, 1 ≤ r →
      |model b α D Γ n r t - flat b a α Γ n r| ≤
        C * rate (Module.finrank ℝ E) r t q := by
  obtain ⟨M,v⟩ := TubeVariation.smooth s
  obtain ⟨q,h,C,c,k⟩ := TangentBound.uniform a p v (AxisSlab.outer b) Γ
  refine ⟨q,h,2^Fintype.card ι * C,by positivity,?_⟩
  filter_upwards [k] with t l
  intro r i
  unfold model flat
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < r^n),mul_assoc]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ i)).trans (apply_bound ?_)
  exact fun w j => l i (Rectangles.mono b (fun a => (j a).2))

end Continuum.SurfaceModel
