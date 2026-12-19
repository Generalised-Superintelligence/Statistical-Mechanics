module

public import Dipolar.PureCrossing
public import Thermal.TangentCurve

/-!
# A uniform deletion cost near each large inverse temperature

Use the suppression at the warm end of an interval and the
interaction budget at its cold end. The two worst cases still
meet the same contraction inequality.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.HeatKernels
open Dipolar.SpinCutoff Dipolar.ThermalInput Dipolar.FenceRange Dipolar.SpatialSuppression
open Dipolar.BoundaryBudget (mass matrix)
open Thermal Thermal.SpatialCharge Thermal.FillingCode
open scoped Classical
namespace Dipolar.UniformCost

theorem enlarge {Γ : Type} [Fintype Γ] [DecidableEq Γ] {G : Hulls.Model Site Γ}
    {valid : Finset Site → (Γ → ℝ) → Prop} {H M X Y : Site → Site → ℝ}
    (p : Input G valid H M) (h : H ≤ X) (m : M ≤ Y) : Input G valid X Y := by
  refine ⟨fun {_ _ _} => p.shrink,fun {_ _} => p.fix,?_,
    fun {_ _} t i v j => (p.cover t i v j).trans (h i j)⟩
  intro g k u
  exact (p.interaction g k u).trans (sum_le_sum fun i _ => sum_le_sum fun j _ => m j i)

variable {O : OrbitPair} (c : O.Setup) {x y : ℝ}

def hard (x : ℝ) := reachMatrix (alphabet c) (x*price c)
def soft (x : ℝ) := field (atTemp x (slow c)) (atTemp x (fast c))

def common (x : ℝ) :=
  ∃ (H M : Site → Site → ℝ) (a b : ℝ), Feedback.Small H M a b ∧
    ∀ᶠ y in 𝓝 x, hard c y ≤ H ∧ soft c y ≤ M

theorem coeff : BoundaryBudget.Finite (slow c + fast c) := by
  have p := BoundaryBudget.together (fields c zero_le_one 0).main
    (CellChannels.short (fields c zero_le_one 0))
  simpa only [show ∀ v, atTemp 1 v = v from fun _ => by ext; simp [atTemp]] using p

theorem grows (p : x ≤ y) : soft c x ≤ soft c y := by
  intro i j
  unfold soft field
  rw [combine,combine]
  exact mul_le_mul_of_nonneg_right p ((coeff c).nn (i-j))

theorem shrinks (p : x ≤ y) (r : ratio (alphabet c) (x*price c) < 1)
    (s : ratio (alphabet c) (y*price c) < 1) : hard c y ≤ hard c x := by
  intro i j
  refine (FenceRange.finite (base c) s i j).tsum_le_tsum (fun n => ?_)
    (FenceRange.finite (base c) r i j)
  unfold piece
  split
  · exact pow_le_pow_left₀ (mul_nonneg (base c) (exp_pos _).le)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right p (positive c).le))) (base c)) _
  · exact le_rfl

theorem budget_at (y : ℝ) (z : 0 ≤ y) :
    MatrixMass.Bound (soft c y) (y * mass (slow c + fast c)) := by
  have p := HeatKernels.finite (coeff c) z
  unfold soft field
  rw [combine,← total]
  exact ⟨fun _ _ => p.nn _,BoundaryBudget.column p,BoundaryBudget.row p⟩

theorem eventually_small :
    ∀ᶠ x in atTop, Feedback.Small (hard c x) (soft c (4*x)) (SpinRates.error c x)
      ((4*x) * mass (slow c+fast c)) := by
  have u := StripCooling.affine (positive c) (alphabet c) 3 (24*mass (slow c+fast c))
  filter_upwards [SpinRates.rare c,u.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2)),
    eventually_gt_atTop (0:ℝ)] with x r s p
  have t := BoundaryBudget.positive (coeff c)
  refine ⟨FenceRange.bound (base c) r,budget_at c _ (by positivity),SpinRates.nn c r,
    by positivity,?_⟩
  change (3 + x * (24*mass (slow c+fast c)))*SpinRates.error c x < 2 at s
  linarith only [s]

theorem uniform : ∀ᶠ x in atTop, common c x := by
  have l : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  obtain ⟨B,u⟩ := eventually_atTop.1 (SpinRates.rare c)
  filter_upwards [l.eventually (eventually_small c),l.eventually (eventually_ge_atTop B),
    eventually_gt_atTop (0:ℝ)] with x p b z
  refine ⟨_,_,_,_,p,?_⟩
  filter_upwards [Icc_mem_nhds (show x/2 < x by linarith only [z])
    (show x < 4*(x/2) by linarith only [z])] with y e
  exact ⟨shrinks c e.1 (u _ b) (u _ (b.trans e.1)),grows c e.2⟩

end Dipolar.UniformCost
