module

public import Continuum.PlaneMask

/-!
# The boundary response of a finite window cut by a plane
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
namespace Continuum.FlatSlice

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

variable (α : ℝ) (Γ X : Window E)

def profile (u : Sphere E) (s : ℝ) :=
  PlaneMask.energy α Γ X u s - (Iio (0:ℝ)).indicator (fun _ => value α X Γ) s

def integral (u : Sphere E) := ∫ s, profile α Γ X u s

theorem measurable (p : 0 < α) (u : Sphere E) : Measurable (profile α Γ X u) :=
  ((PlaneMask.continuous p Γ X).comp
    (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (u,s))).measurable.sub
      (measurable_const.indicator measurableSet_Iio)

theorem support (p : 0 < α) (m : X.region ⊆ closedBall (0:E) R)
    (u : Sphere E) (l : R < |s|) : profile α Γ X u s = 0 := by
  have h (x) (i : x ∈ X.region) :
      x ∈ PlaneMask.below u s ↔ s < 0 := by
    apply PlaneMask.sign _ l
    rw [add_sub_cancel_right]
    exact (Directions.projection _ _).trans ((dist_zero_right _).ge.trans
      (mem_closedBall.mp (m i)))
  rw [profile,PlaneMask.energy,sub_eq_zero]
  by_cases k : s < 0
  · have g : PlaneMask.mask X u s = X := by
      apply Rectangles.ext
      exact fun x => ⟨fun i => i.1,fun i => ⟨i,(h x i).mpr k⟩⟩
    rw [g,indicator_of_mem (show s ∈ Iio 0 from k)]
  have g : (PlaneMask.mask X u s).region = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x i => k ((h x i.1).mp i.2))
  rw [TraceExcess.void p g,indicator_of_notMem (show s ∉ Iio 0 from k)]

theorem bound (b : ∀ Y : Window E, Y.region ⊆ X.region → |value α Y Γ| ≤ M)
    (u : Sphere E) (s : ℝ) : |profile α Γ X u s| ≤ 2*M := by
  rw [profile,two_mul]
  refine (abs_sub _ _).trans (add_le_add (b _ inter_subset_left) ?_)
  have q := b X (subset_refl _)
  by_cases h : s ∈ Iio (0:ℝ)
  · rwa [indicator_of_mem h]
  rw [indicator_of_notMem h,abs_zero]
  exact (abs_nonneg _).trans q

theorem majorant (p : 0 < α) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ u s, ‖profile α Γ X u s‖ ≤ g s := by
  obtain ⟨R,k,e⟩ := GrowingMask.radius X
  have m : X.region ⊆ closedBall (0:E) R :=
    fun x i => mem_closedBall.mpr ((dist_zero_right _).le.trans (e x i))
  obtain ⟨C,_,b⟩ := TraceModulus.bounded X Γ p
  have l : scale Γ 1 = Γ := by cases Γ; simp [scale]
  refine ⟨(Icc (-R) R).indicator (fun _ => 2*C),
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne),?_⟩
  intro u s
  rw [Real.norm_eq_abs]
  by_cases i : s ∈ Icc (-R) R
  · rw [indicator_of_mem i]
    exact bound α Γ X (fun Y h => by simpa [l] using b (X := Y) h (r := 1) le_rfl) _ _
  rw [indicator_of_notMem i,support α Γ X p m _ (lt_of_not_ge (fun h => i (abs_le.mp h))),abs_zero]

theorem integrable (p : 0 < α) (u : Sphere E) : Integrable (profile α Γ X u) := by
  obtain ⟨g,i,b⟩ := majorant α Γ X p
  exact i.mono' (measurable α Γ X p u).aestronglyMeasurable (ae_of_all _ (b u))

theorem continuous (p : 0 < α) : Continuous (integral α Γ X) := by
  obtain ⟨g,i,b⟩ := majorant α Γ X p
  apply continuous_of_dominated (bound := g)
  · exact fun u => (measurable α Γ X p u).aestronglyMeasurable
  · exact fun u => ae_of_all _ (b u)
  · exact i
  exact ae_of_all _ fun s => ((PlaneMask.continuous p Γ X).comp
    (continuous_id.prodMk continuous_const : Continuous fun u : Sphere E => (u,s))).sub
      continuous_const

theorem rescaled (p : 0 < α) (m : X.region ⊆ closedBall (0:E) R)
    (u : Sphere E) (a : 0 < c) (l : c*R ≤ L) :
    (∫ s in Icc (-L) L, profile α Γ X u (s/c)) = c*integral α Γ X u := by
  have e := volume.integral_comp_smul_of_nonneg (profile α Γ X u) c⁻¹
    (hR := (inv_pos.mpr a).le)
  simp only [Module.finrank_self,pow_one,inv_inv,smul_eq_mul,inv_mul_eq_div] at e
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integral]
  · exact e
  intro s k
  apply support α Γ X p m u
  rw [abs_div,abs_of_pos a,lt_div_iff₀ a,mul_comm]
  exact l.trans_lt (lt_of_not_ge (fun j => k (abs_le.mp j)))

theorem scaled_integrable (p : 0 < α) (u : Sphere E) (c L : ℝ) :
    IntegrableOn (fun s => profile α Γ X u (s/c)) (Icc (-L) L) := by
  obtain ⟨C,_,b⟩ := TraceModulus.bounded X Γ p
  have l : scale Γ 1 = Γ := by cases Γ; simp [scale]
  refine IntegrableOn.of_bound measure_Icc_lt_top
    ((measurable α Γ X p u).comp (by fun_prop : Measurable (fun s : ℝ => s/c))).aestronglyMeasurable
    (2*C) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs]
  exact bound α Γ X (fun Y h => by simpa [l] using b (X := Y) h (r := 1) le_rfl) _ _

end Continuum.FlatSlice
