module

public import Dipolar.TangentTransfer

/-!
# A two-term vector of pressure displacement and its inverse-temperature derivative
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.UniformDeletion Dipolar.Coexistence
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open Thermal.Crossing (separation separation_bounds)
open scoped Classical
namespace Dipolar.ThermalSeries

variable {h : ℕ} {t : Bool} {β γ A B Y a b : ℝ}
variable {J F G : ℝ → ℝ} {f : Pattern h t → Laws} {q₀ q₁ : Labels h t}

def z (h : ℕ) (t : Bool) (J : ℝ → ℝ) (β : ℝ) :=
  β * separation h * (J β⁻¹ - exchange t h)

/-- The comparison holds for the same curve and Gibbs family used in the
coexistence theorem, even after tightening the interaction cutoff. -/
theorem tuned (k : Curve h t a b J f) (c : Choice h t) :
    ∀ᶠ β in atTop, Good c β (z h t J β) := by
  obtain ⟨w,s,d,u⟩ := ThermalArc.track c
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop d] with β p q
  rw [z,CrossingCoefficient.identify k u p q]
  exact u.tuned β q

theorem derivative (k : Curve h t a b J f) (i : b < β) :
    HasDerivAt (z h t J)
      (separation h * (J β⁻¹ - exchange t h - β⁻¹ * deriv J β⁻¹)) β := by
  have o := k.positive.trans i
  have p : β⁻¹ ∈ Ioo (0:ℝ) b⁻¹ := ⟨inv_pos.mpr o,(inv_lt_inv₀ o k.positive).mpr i⟩
  have u : DifferentiableAt ℝ J β⁻¹ :=
    (k.regular.differentiableOn (by norm_num) _ ⟨p.1.le,p.2⟩).differentiableAt
      (Ico_mem_nhds p.1 p.2)
  have r := HasDerivAt.comp β u.hasDerivAt ((hasDerivAt_id' β).fun_inv o.ne')
  convert ((hasDerivAt_id' β).mul_const (separation h)).mul (r.sub_const (exchange t h)) using 1
  · rfl
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Exponential accuracy persists under differentiation. The hypotheses
are counts of finite changes with an error of order the perimeter and
a gap above the listed changes. -/
theorem expansion (k : Curve h t a b J f) (p : 0 < h)
    (u : kind q₀ = false) (j : kind q₁ = true)
    (n : 0 < A) (v : A ≤ B) (l : B < Y) (y : B < 2*A)
    (d₀ : ∀ c : Choice h t, EnergyList.Data c q₀ A Y F)
    (d₁ : ∀ c : Choice h t, EnergyList.Data c q₁ A Y G)
    (hf : ∀ᶠ β in atTop, DifferentiableAt ℝ F β)
    (hg : ∀ᶠ β in atTop, DifferentiableAt ℝ G β) :
    Close (wave B (z h t J)) (wave B (F-G)) ∧
    Close (wave B (deriv (z h t J))) (wave B (deriv (F-G))) := by
  obtain ⟨θ,o,r⟩ := exists_between (div_pos (sub_pos.mpr y) (mul_pos (by norm_num : (0:ℝ) < 2) n))
  have t₀ := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp r
  have i : θ ≤ 1 := (mul_le_mul_iff_left₀ n).mp (by linarith only [n,t₀,v])
  obtain ⟨c,t₁⟩ := SecondActivity.tighten p t o
  have s := tuned k c
  have g : ∀ᶠ β in atTop, DifferentiableAt ℝ (z h t J) β :=
    (eventually_gt_atTop b).mono (fun _ e => (derivative k e).differentiableAt)
  exact ⟨ExpClose.normalize (EnergyList.displacement s u j (d₀ c) (d₁ c) v l t₁ o.le i
    (by linarith only [t₀,y])),
    TangentTransfer.derivative s u j (d₀ c) (d₁ c) n v l t₁ o.le i
      (by linarith only [t₀]) g hf hg⟩

end Dipolar.ThermalSeries
