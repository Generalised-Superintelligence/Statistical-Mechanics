module

public import Dipolar.PhaseEnergy

/-!
# Latent heat and a nonzero temperature derivative jump from unequal activity counts
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinCutoff
open Dipolar.UniformDeletion Dipolar.Coexistence
open Thermal Thermal.ExpClose Thermal.TwinSlopes
open Thermal.Crossing (separation separation_bounds)
open scoped Classical
open Dipolar.ThermalSeries
open Thermal.StripeSignal (stripe value signal_mean)
open Dipolar.PhaseEnergy (heat)
open Dipolar.ThermalDisplacement (level energy)
namespace Dipolar.LatentHeat

variable {h : ℕ} {t : Bool} {β γ A B Y a b : ℝ}
variable {J F G : ℝ → ℝ} {f : Pattern h t → Laws} {q₀ q₁ : Labels h t}
variable {d ρ : ℝ} {c : Choice h t} {q : Labels h t}

/-- The energy difference is that of the two period-averaged laws
in the specified family. The jump is a one-sided derivative gap in
the infinite-volume pressure at fixed exchange. -/
structure Law (h : ℕ) (t : Bool) (J : ℝ → ℝ) (f : Pattern h t → Laws)
    (B d : ℝ) : Prop where
  positive : 0 < B
  unequal : d ≠ 0
  placement : Close (wave B (z h t J)) (fun _ => d)
  derivative : Close (wave B (deriv (z h t J))) (fun _ => -B*d)
  latent : Close (wave B (heat J f)) (fun β => -(B + β⁻¹)*d)
  signed : ∀ᶠ β in atTop, d*heat J f β < 0 ∧ 0 < d*deriv J β⁻¹ ∧
    0 < HeatJump.jump (J β⁻¹) β ∧
    ¬ DifferentiableAt ℝ (fun x => Periodic.pressure 3 x (J β⁻¹)) β

def term (A d β : ℝ) := d*exp (-(β*A))

theorem derivative (A d β : ℝ) : HasDerivAt (term A d) (term A (-A*d) β) β := by
  convert (((hasDerivAt_id' β).mul_const A).neg.exp.const_mul d) using 1
  · rfl
  simp only [term, Pi.neg_apply]
  ring

theorem constant (A d β : ℝ) : wave A (term A d) β = d := by
  rw [wave, term, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem counted (s : level c q A γ ρ) (i : 0 < γ) (p : 0 < A) (l : 0 ≤ ρ) :
    EnergyList.Data c q A (A+γ) (term A ρ) := by
  obtain ⟨m,C,t⟩ := s
  refine ⟨?_,⟨ρ,l,fun _ _ => ⟨mul_nonneg l (exp_pos _).le,le_rfl⟩⟩,m,C,?_⟩
  · intro D g
    obtain ⟨S,_,e,y⟩ := t D
    by_cases u : g ∈ S
    · exact (e g u).2.ge
    exact (lt_add_of_pos_right _ i).le.trans (y g u)
  intro D
  obtain ⟨S,u,e,y⟩ := t D
  refine ⟨S,fun g v => (e g v).1,y,fun β b => ?_⟩
  rw [Finset.sum_congr rfl (g := fun _ => exp (-(β*A))) (fun g v => by rw [(e g v).2]),
    Finset.sum_const, nsmul_eq_mul, term, ← mul_assoc, ← sub_mul, abs_mul,
    abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg b.le p.le)))).trans u

theorem positive (k : Curve h t a b J f) (p : 0 < h) (x : d ≠ 0)
    (l : Close (wave B (z h t J)) (fun _ => d)) : 0 < B := by
  by_contra! hB
  have q : Close (wave B (z h t J)) (fun _ => 0) := by
    refine ⟨a,8,k.decay,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop b] with β u
    have o := k.positive.trans u
    have y := (k.atTemperature β⁻¹ ⟨inv_pos.mpr o,(inv_lt_inv₀ o k.positive).mpr u⟩).1
    have v := mul_pos o (separation_bounds p).1
    rw [inv_inv, le_div_iff₀ v] at y
    rw [sub_zero, wave, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos o.le hB))).trans ?_
    rw [z, abs_mul, abs_of_pos v, mul_comm (β*separation h), mul_comm β a]
    exact y
  exact x (tendsto_nhds_unique l.tends q.tends)

theorem leading (k : Curve h t a b J f) (p : 0 < h)
    (u : kind q₀ = false) (j : kind q₁ = true)
    (n : 0 < A) (v : A ≤ B) (l : B < Y) (y : B < 2*A)
    (d₀ : ∀ c : Choice h t, EnergyList.Data c q₀ A Y F)
    (d₁ : ∀ c : Choice h t, EnergyList.Data c q₁ A Y G)
    (hf : Differentiable ℝ F) (hg : Differentiable ℝ G)
    (e : F-G = term B d) (x : d ≠ 0) : Law h t J f B d := by
  obtain ⟨r,s⟩ := expansion k p u j n v l y d₀ d₁
    (Eventually.of_forall hf) (Eventually.of_forall hg)
  have g : deriv (term B d) = term B (-B*d) :=
    funext fun i => (derivative B d i).deriv
  rw [e,show wave B (term B d) = fun _ => d from funext (constant B d)] at r
  rw [e,g,show wave B (term B (-B*d)) = fun _ => -B*d from funext (constant B (-B*d))] at s
  have h₀ := PhaseEnergy.asymptotic k p r s
  exact ⟨n.trans_le v,x,r,s,h₀,PhaseEnergy.signed k p (n.trans_le v) x h₀⟩

theorem isolated (k : Curve h t a b J f) (p : 0 < h)
    (u : kind q₀ = false) (j : kind q₁ = true)
    {ρ₀ ρ₁ : ℝ} (i : 0 < γ) (s : 0 ≤ ρ₀) (t₀ : 0 ≤ ρ₁) (y : ρ₀-ρ₁ ≠ 0)
    (l : ∀ c : Choice h t, level c q₀ A γ ρ₀)
    (r : ∀ c : Choice h t, level c q₁ A γ ρ₁) :
    Law h t J f A (ρ₀-ρ₁) := by
  obtain ⟨c⟩ := exists_choice p t
  have n := positive k p y (B := A) (CrossingCoefficient.coefficient k i s t₀ u j (l c) (r c))
  exact leading k p u j n le_rfl (lt_add_of_pos_right _ i) (by linarith only [n])
    (fun c => counted (l c) i n s) (fun c => counted (r c) i n t₀)
    (fun β => (derivative _ _ β).differentiableAt) (fun β => (derivative _ _ β).differentiableAt)
    (funext fun β => by simp only [Pi.sub_apply, term, sub_mul]) y

end Dipolar.LatentHeat
