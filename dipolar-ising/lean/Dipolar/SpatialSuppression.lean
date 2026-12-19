module

public import Dipolar.FenceRange
public import Dipolar.MarkPressure
public import Thermal.SpatialCharge

/-!
# Summable spatial control from suppression of unfilled shapes

Sum over decorations before counting the records which can cover
one site with a fence reaching another. The constants are the same
ones used for the pressure bound.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.BoundaryBudget Dipolar.FenceRange
open Dipolar.MarkInteraction Dipolar.StaticField
open Thermal Thermal.Hulls Thermal.HullGas Thermal.ShapeSum Thermal.FillingCode
namespace Dipolar.SpatialSuppression

variable {W Γ Λ : Type} [Zero W] [DecidableEq Λ] [Fintype Γ] [DecidableEq Γ]
variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ} {v r : Site → ℝ}
variable {D Q : Finset Site} {h : Γ → ℝ} {Y : Site → Γ → ℝ}
variable {s : Γ → Λ} {n : Λ → ℕ} {K L τ : ℝ} {j : ℕ}

def rangeCondition (G : Model Site Γ) (s : Γ → Λ) (n : Λ → ℕ) :=
  ∀ g, ∀ i ∈ G.body g, ∀ k ∈ G.fence g, k-i ∈ region (n (s g))

omit [DecidableEq Γ] in
theorem count (p : Layout G s n K) (e : ratio K τ < 1) (i k : Site) :
    ∑ l ∈ (hit G i).image s,
        (if k-i ∈ region (n l) then exp (-τ)^(n l+1) else 0) ≤ reachMatrix K τ i k := by
  let C := (hit G i).image s
  have r : ∀ l ∈ C, n l ∈ C.image n := fun _ a => mem_image_of_mem n a
  rw [← sum_fiberwise_of_maps_to r]
  refine le_trans ?_ ((FenceRange.finite p.base e i k).sum_le_tsum (C.image n)
    (fun j _ => FenceRange.nn p.base i k j))
  apply sum_le_sum
  intro l _
  let U := C.filter (fun a => n a = l)
  have t : ∑ a ∈ U, (if k-i ∈ region (n a) then exp (-τ)^(n a+1) else 0) =
      ∑ _ ∈ U, (if k-i ∈ region l then exp (-τ)^(l+1) else 0) :=
    sum_congr rfl fun a b => by rw [(mem_filter.mp b).2]
  rw [t,piece,sum_const,nsmul_eq_mul]
  split
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (p.count i l) (by positivity)
  · rw [mul_zero]

theorem cover (p : Layout G s n K) (e : ratio K τ < 1) (u : rangeCondition G s n)
    (w : rare s n τ (chance G D h)) (i k : Site) :
    ∑ g ∈ Occupancy.choices G D i, (if k ∈ G.fence g then chance G D h g else 0) ≤
      reachMatrix K τ i k := by
  let C := Occupancy.choices G D i
  have r : ∀ g ∈ C, s g ∈ (hit G i).image s := fun g a =>
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,((Occupancy.allowed ..).mp a).2⟩)
  rw [← sum_fiberwise_of_maps_to r]
  refine le_trans ?_ (count p e i k)
  apply sum_le_sum
  intro l _
  split
  · rw [← sum_filter]
    refine le_trans ?_ (w l)
    apply sum_le_sum_of_subset_of_nonneg _ (fun g _ _ => nonneg ..)
    exact fun g a => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp a).1).2⟩
  · rename_i far
    apply sum_nonpos
    intro g a
    obtain ⟨b,d⟩ := mem_filter.mp a
    have f : k ∉ G.fence g := fun t => far (d ▸ u g i ((Occupancy.allowed ..).mp b).2 k t)
    simp [f]

def field (v r : Site → ℝ) (i j : Site) := matrix (v+r) j i

def small (v r : Site → ℝ) (K τ : ℝ) :=
  Feedback.Small (reachMatrix K τ) (field v r) (budget K τ) (mass (v+r))

variable (p : MarkPressure.Bounds G T m v r Q Y j s n K L τ)
include p

theorem resolves : small v r K τ := by
  have a := TwoMoments.total (channels p.system)
  refine ⟨FenceRange.bound p.layout.base p.small,⟨fun i j => a.nn _,column a,row a⟩,
    MarkPressure.positive p,BoundaryBudget.positive a,?_⟩
  linarith only [p.room,MarkPressure.positive p]

theorem input (u : rangeCondition G s n) :
    SpatialCharge.Input G (valid m v r G T) (reachMatrix K τ) (field v r) := by
  refine ⟨fun {_ _ _} => (MarkPressure.dilute p).restrict,?_,
    SoftChannel.both (channels p.system).pair,fun {_ _} a i _ k =>
      cover p.layout p.small u (p.erase a) i k⟩
  intro D h a g x t z
  refine MarkInteraction.append p.system a sdiff_subset ?_ (by rw [abs_of_nonneg z.1]; exact z.2)
  exact fun i b => mem_sdiff.mpr ⟨x b,fun c => (mem_sdiff.mp c).2 (G.inside g b)⟩

end Dipolar.SpatialSuppression
