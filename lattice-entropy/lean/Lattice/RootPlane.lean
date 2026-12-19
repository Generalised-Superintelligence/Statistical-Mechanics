module

public import Lattice.RootNormal
public import Lattice.PlaneCutNull

/-!
# A single affine plane for the two samples at an active root
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.RootAverage
open Lattice.RootLimit
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.PlaneLimit Lattice.Atoms
open Lattice.RootNormal
namespace Lattice.RootPlane

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

def Flat (D : Set (d → ℝ)) (L : ℕ → ℝ) (m : ℕ → d → ℤ) (g : Covector d) (c : ℝ) :=
  ∀ b : d → ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : d → ℝ, ‖u‖ ≤ 3 →
    (height g b + g u < c-ε → latticeCast (m n+b)+u ∈ L n • D) ∧
    (c+ε < height g b + g u → latticeCast (m n+b)+u ∉ L n • D)

variable {L : ℕ → ℝ} {m : ℕ → d → ℤ} {x : d → ℝ}

theorem boundary (hL : Tendsto L atTop atTop)
    (live : ∀ n, ActiveTube.unstable (L n • D) (m n))
    (hx : Tendsto (base L m) atTop (𝓝 x)) : x ∈ frontier D := by
  choose v w hv hw a b using live
  have step (u : ℕ → d → ℝ) (hu : ∀ n, ‖u n‖ ≤ 3) :
      Tendsto (fun n => (L n)⁻¹ • (latticeCast (m n)+u n)) atTop (𝓝 x) := by
    have h := hx.add (inv_smul_zero hL (Eventually.of_forall hu))
    simpa [base,smul_add] using h
  rw [frontier_eq_closure_inter_closure]
  constructor
  · apply mem_closure_of_tendsto (step v hv)
    filter_upwards [hL.eventually_gt_atTop 0] with n p
    exact (mem_smul_set_iff_inv_smul_mem₀ p.ne' _ _).mp (a n)
  · apply mem_closure_of_tendsto (step w hw)
    filter_upwards [hL.eventually_gt_atTop 0] with n p
    exact fun h => b n ((mem_smul_set_iff_inv_smul_mem₀ p.ne' _ _).mpr h)

theorem plane {g : Covector d} (hd : Regular D x g) (hL : Tendsto L atTop atTop)
    (live : ∀ n, ActiveTube.unstable (L n • D) (m n))
    (hx : Tendsto (base L m) atTop (𝓝 x)) :
    ∃ (p : ℕ → ℕ) (c : ℝ), StrictMono p ∧ Flat D (L ∘ p) (m ∘ p) g c := by
  obtain ⟨_,F,hf,side⟩ := hd
  choose v w hv hw a b using live
  have hi : ∀ᶠ n in atTop, base L m n + (L n)⁻¹ • v n ∈ D := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    rw [base,← smul_add]
    exact (mem_smul_set_iff_inv_smul_mem₀ hn.ne' _ _).mp (a n)
  have ho : ∀ᶠ n in atTop, base L m n + (L n)⁻¹ • w n ∉ D := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    rw [base,← smul_add]
    exact fun h => b n ((mem_smul_set_iff_inv_smul_mem₀ hn.ne' _ _).mpr h)
  have bound := height_bound hf side hL hx (by norm_num : (0:ℝ) ≤ 3) hv hw hi ho
  obtain ⟨s,_,p,hp,lim⟩ := isCompact_Icc.tendsto_subseq'
    (x := fun n => L n * F (base L m n)) bound.frequently
  have large := hL.comp hp.tendsto_atTop
  have center : Tendsto (base (L ∘ p) (m ∘ p)) atTop (𝓝 x) := hx.comp hp.tendsto_atTop
  have l : Tendsto (fun n => (L ∘ p) n * F (base (L ∘ p) (m ∘ p) n)) atTop
      (𝓝 (-(-s))) := by rw [neg_neg]; exact lim
  refine ⟨p,-s,hp,?_⟩
  intro i ε he
  let R := ‖latticeCast i‖+3
  have r : 0 ≤ R := by unfold R; positivity
  filter_upwards [affine_uniform hf side large center l r he,
    large.eventually_gt_atTop 0] with n hn pos
  intro u hu
  have t := hn (latticeCast i+u) ((norm_add_le _ _).trans
    (add_le_add_right hu (‖latticeCast i‖)))
  rw [map_add] at t
  rw [mem_smul_set_iff_inv_smul_mem₀ pos.ne',scaled_shift]
  exact t

#print axioms plane

end Lattice.RootPlane
