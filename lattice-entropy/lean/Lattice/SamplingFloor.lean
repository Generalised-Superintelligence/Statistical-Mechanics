module

public import Lattice.WindowMean
public import Lattice.ActiveTube

/-!
# A one-sided sampling estimate from the cost of a finite layer
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows Lattice.OrderCost
open Lattice.FejerSymbol (box)
open Lattice.OrderBulk
open Lattice.TiedLayer
open MeasureTheory Lattice.Crystal Lattice.ShiftTrace
open Lattice.WindowMean Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
open scoped Pointwise
namespace Lattice.SamplingFloor

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

def Geometry (bnd : Bornology.IsBounded D) :=
  ∀ (B : Finset (d → ℤ)) (δ : ℝ), 0 < δ →
    ∀ᶠ L : ℝ in atTop, ∀ θ ∈ unitCell, ∀ V : Finset (d → ℤ),
      (∀ x, x ∈ V ↔ ActiveTube.unstable (L • D) x) →
      ∀ z : d → ℤ, Planar (sites bnd L) B V z θ δ

def error (q : Finset (d → ℤ) → ℝ) (bnd : Bornology.IsBounded D)
    (L : ℝ) (θ : d → ℝ) :=
  areaInv d L * (q (sites bnd L θ) - mean q (sites bnd L))

theorem changes_on {bnd : Bornology.IsBounded D} {L : ℝ}
    {V : Finset (d → ℤ)} (v : ∀ x, x ∈ V ↔ ActiveTube.unstable (L • D) x)
    {θ u : d → ℝ} (a : θ ∈ unitCell) (b : u ∈ unitCell) :
    changes (sites bnd L θ) (sites bnd L u) V := by
  intro x hx
  rw [sampled bnd L θ a x,sampled bnd L u b x]
  exact ActiveTube.stable_membership (mt (v x).mpr hx) θ u
    ((ActiveTube.unit_bound θ a).trans (by norm_num))
    ((ActiveTube.unit_bound u b).trans (by norm_num))

variable [LinearOrder d]

def Lower (q : Finset (d → ℤ) → ℝ) (κ : ℝ) :=
  ∃ r : Rule q, (∀ φ, r.γ (lower φ) = 0) ∧ Floor r.γ κ

def Comparison (bnd : Bornology.IsBounded D) (C : ℝ) :=
  ∀ q κ, 0 ≤ κ → Lower q κ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ L : ℝ in atTop, ∀ θ ∈ unitCell, -(C * (κ+ε)) ≤ error q bnd L θ

theorem uniform (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D))
    (g : Geometry bnd) : ∃ C : ℝ, 0 ≤ C ∧ Comparison bnd C := by
  obtain ⟨C,c,H⟩ := ActiveTube.common_exact D bnd smooth
  refine ⟨C,c,?_⟩
  rintro q κ k ⟨r,zero,l⟩ ε e
  have u := r.k0
  let δ := ε / (3 + r.K)
  have pos : 0 < δ := div_pos e (by linarith)
  obtain ⟨n,w,p,env,small⟩ := (envelope r pos).exists
  filter_upwards [eventually_ge_atTop (1:ℝ), g (box d n) δ pos] with L hL plane
  intro θ ht
  obtain ⟨V,F,j,_,_,f,v⟩ := H L hL
  have a := comparison r zero l k pos.le env p
    (fun u hu => changes_on (bnd:=bnd) v ht hu)
    (sites_integrable op bnd (zero_lt_one.trans_le hL))
    (plane θ ht V v) f ht (Lattice.SiteBoxes.card_pos n) small
  have eq : κ + 3 * δ + δ * r.K = κ + ε := by
    rw [mul_comm 3,add_assoc,← mul_add]
    exact congrArg (κ + ·) (div_mul_cancel₀ ε (by linarith : 3 + r.K ≠ 0))
  rw [eq] at a
  have b := mul_le_mul_of_nonneg_left a (area_nonnegative (d:=d) hL)
  rw [← mul_assoc] at b
  have t := b.trans (mul_le_mul_of_nonneg_right j (by positivity))
  unfold error
  linarith

#print axioms uniform

end Lattice.SamplingFloor
