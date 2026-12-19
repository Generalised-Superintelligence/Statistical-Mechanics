module

public import Dipolar.BlockCount
public import Thermal.NeelLaw

/-!
# Selection at the first staggered tie

The only input below is a zero-temperature assertion about finite
changes of two explicit configurations. It contains no probabilities,
pressures, area cutoffs or limiting phases.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.BlockCount Dipolar.Coexistence Dipolar.GibbsEnergy
open Thermal Thermal.SquareSignal Thermal.StripeSignal Thermal.Pure
open Thermal.StationaryResponse Thermal.Antialignment
open scoped Classical
namespace Dipolar.CheckerSelection

def tie := exchange true 1
def single := -4 * PlaneEnergy.bulk PlaneEnergy.neel tie
def cost := 4*single - 16*(1-tie) + 2*√2

def spectrum :=
  ∃ γ : ℝ, 0 < γ ∧
    isolated tie (config (stripe 1 true)) (fun _ => True) cost γ ∧
    isolated tie (config (stripe 2 true)) oddColumn cost γ

def location (J : ℝ → ℝ) :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    |exp (β*cost) * (β*(J β⁻¹ - tie)) - 1/2| ≤ C * exp (-(β*r))

def bondSelection (a : ℝ) :=
  ∀ᶠ β : ℝ in atTop, ∀ μ, At β tie μ → ∀ i, ∀ z ∈ steps,
    (μ : MeasureTheory.Measure State).real (equal i z) ≤ 8*exp (-(a*β))

def convergence :=
  ∀ μ : ℝ → Law Plane, (∀ᶠ β in atTop, At β tie (μ β)) → Tendsto μ atTop (𝓝 NeelLaw.mixture)

variable {a B : ℝ} {J : ℝ → ℝ} {f : Pattern 1 true → TwinSlopes.Laws}

theorem expand (s : spectrum) (p : Coexistence.Curve 1 true a B J f) : location J := by
  obtain ⟨γ,u,y,z⟩ := s
  obtain ⟨c⟩ := SpinCutoff.exists_choice (by decide : 0 < 1) true
  have w := CrossingCoefficient.coefficient p u (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1/2) (LabelSlope.right c.pos true false) (LabelSlope.right c.pos true true)
    (level_of_isolated c _ full y) (level_of_isolated c _ BlockCount.half z)
  simpa only [location,tie,Crossing.separation,Nat.cast_one,show (2:ℝ)/(1*(1+1)) = 1 by norm_num,
    mul_one,show (1:ℝ)-1/2 = 1/2 by norm_num] using w

theorem above (x : location J) : ∀ᶠ β : ℝ in atTop, tie < J β⁻¹ := by
  obtain ⟨r,C,u,_,v⟩ := x
  have l := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (StripCooling.linear u))).const_mul C
  rw [mul_zero] at l
  filter_upwards [v,eventually_gt_atTop (0:ℝ),
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with β e b k
  have q : 0 < exp (β*cost) * (β*(J β⁻¹ - tie)) := by
    change C * exp (-(β*r)) < 1/2 at k
    linarith only [k,(abs_le.mp e).1]
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right q (exp_pos _).le) b.le)

theorem stable (p : Coexistence.Curve 1 true a B J f)
    (v : ∀ᶠ β : ℝ in atTop, tie < J β⁻¹) : bondSelection a ∧ convergence := by
  have l : Tendsto (fun β => exp (-(a*β))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_comm a] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (StripCooling.linear p.decay)))
  apply NeelLaw.selection (K := fun β => J β⁻¹) l
  filter_upwards [v,eventually_gt_atTop B] with β e k
  have r := p.atTemperature β⁻¹ ⟨inv_pos.mpr (p.positive.trans k),
    (inv_lt_inv₀ (p.positive.trans k) p.positive).mpr k⟩
  simp only [inv_inv] at r
  obtain ⟨_,g⟩ := r.2.2.1
  have h := (g (lower 1 true)).1
  exact ⟨e,_,h.pure.1,h.pin⟩

theorem selection (s : spectrum) :
    ∃ a B J f, Coexistence.Curve 1 true a B J f ∧ location J ∧ bondSelection a ∧ convergence := by
  obtain ⟨a,B,J,f,p⟩ := Coexistence.transition (by decide : 0 < 1) true
  have q := expand s p
  exact ⟨a,B,J,f,p,q,stable p (above q)⟩

end Dipolar.CheckerSelection
