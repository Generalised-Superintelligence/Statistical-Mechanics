module

public import Dipolar.TangentTransfer
public import Dipolar.OrbitUniqueness

/-!
# Differentiated low-temperature expansion for two periodic orbits
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.ThermalInput Dipolar.ThermalArc Dipolar.StripeLimit Dipolar.UniformDeletion
open Dipolar.OrbitSlopes Dipolar.TwoOrbits
open Thermal Thermal.SquareSignal Thermal.Periodic Thermal.TwinSlopes
open scoped Classical
open Dipolar.OrbitUniqueness Dipolar.SpinWindow Thermal.ExpClose
open Dipolar.BoundaryBudget (mass)
namespace Dipolar.OrbitExpansion

variable {O : OrbitPair} {β γ A B Y a b : ℝ}
variable {J F G : ℝ → ℝ} {f : O.Label → Laws} {q₀ q₁ : O.Label}

theorem tighten (p : Nonempty O.Setup) {θ : ℝ} (d : 0 < θ) :
    ∃ c : O.Setup, mass (slow c + fast c) ≤ θ*c.κ := by
  obtain ⟨c⟩ := p
  have e := c.cost
  obtain ⟨B,k⟩ := MarkEnvelope.cutoff O.R c.n (lt_min (half_pos e) (mul_pos d e))
  obtain ⟨l,y⟩ := large (CoreFunctional.window c.n B)
  obtain ⟨a,u⟩ := SpinWindow.eventually c.data.finite c.data.closed
  let m := max a (max l c.k)
  have v : a ≤ m := le_max_left ..
  have s : l ≤ m := (le_max_left ..).trans (le_max_right ..)
  have q : c.k ≤ m := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨i,j⟩ := lt_min_iff.mp (k B (Subset.refl _))
  exact ⟨⟨c.data,c.n,c.period,c.k,c.small,c.stencil_in,c.κ,c.cost,c.defect,B,i,m,q,
    u m v,y.trans (increase s)⟩,j.le⟩

theorem derivative (k : TwoOrbits.Curve O a b J f) (i : b < β) :
    HasDerivAt (z O J)
      (O.gap * (J β⁻¹ - O.J - β⁻¹ * deriv J β⁻¹)) β := by
  have o := k.positive.trans i
  have p : β⁻¹ ∈ Ioo (0:ℝ) b⁻¹ := ⟨inv_pos.mpr o,(inv_lt_inv₀ o k.positive).mpr i⟩
  have u : DifferentiableAt ℝ J β⁻¹ :=
    (k.regular.differentiableOn (by norm_num) _ ⟨p.1.le,p.2⟩).differentiableAt
      (Ico_mem_nhds p.1 p.2)
  have r := HasDerivAt.comp β u.hasDerivAt ((hasDerivAt_id' β).fun_inv o.ne')
  convert ((hasDerivAt_id' β).mul_const (O.gap)).mul (r.sub_const (O.J)) using 1
  · rfl
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Exponential accuracy persists under differentiation. The hypotheses
are counts of finite changes with an error of order the perimeter and
a gap above the listed changes. -/
theorem expansion (k : TwoOrbits.Curve O a b J f) (p : Nonempty O.Setup)
    (u : O.kind q₀ = false) (j : O.kind q₁ = true)
    (n : 0 < A) (v : A ≤ B) (l : B < Y) (y : B < 2*A)
    (d₀ : ∀ c : O.Setup, EnergyList.Data c q₀ A Y F)
    (d₁ : ∀ c : O.Setup, EnergyList.Data c q₁ A Y G)
    (hf : ∀ᶠ β in atTop, DifferentiableAt ℝ F β)
    (hg : ∀ᶠ β in atTop, DifferentiableAt ℝ G β) :
    Close (wave B (z O J)) (wave B (F-G)) ∧
    Close (wave B (deriv (z O J))) (wave B (deriv (F-G))) := by
  obtain ⟨θ,o,r⟩ := exists_between (div_pos (sub_pos.mpr y) (mul_pos (by norm_num : (0:ℝ) < 2) n))
  have t₀ := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp r
  have i : θ ≤ 1 := (mul_le_mul_iff_left₀ n).mp (by linarith only [n,t₀,v])
  obtain ⟨c,t₁⟩ := tighten p o
  have s := tuned k c
  have g : ∀ᶠ β in atTop, DifferentiableAt ℝ (z O J) β :=
    (eventually_gt_atTop b).mono (fun _ e => (derivative k e).differentiableAt)
  exact ⟨ExpClose.normalize (EnergyList.displacement s u j (d₀ c) (d₁ c) v l t₁ o.le i
    (by linarith only [t₀,y])),
    TangentTransfer.derivative s u j (d₀ c) (d₁ c) n v l t₁ o.le i
      (by linarith only [t₀]) g hf hg⟩

end Dipolar.OrbitExpansion
