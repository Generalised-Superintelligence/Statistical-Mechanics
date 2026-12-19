module

public import Thermal.FieldStrength
public import Thermal.FieldModulus

/-!
# One pressure law for all temperatures and positive tail strengths
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Thermal.Grid
open Thermal.Replica
open Thermal.FieldStrength (interaction)
open Thermal.FieldEnvelope (Inequality)
open Thermal.FieldModulus (modulus factor)
namespace Thermal.FieldPressure

variable {d : ℕ} [NeZero d] {s J g T β : ℝ}

/-- A finite box with any exterior spin configuration. The zero-temperature
value uses the maximal score, including the magnetic field. -/
def finite (s J g T B : ℝ) (η : Spins (Site d)) (L : ℕ) :=
  if T = 0 then exteriorGround (interaction d s J g) B η L
  else exteriorPressure (interaction d s J g) T⁻¹ B η L

def normalized (d : ℕ) (s J g T : ℝ) :=
  if T = 0 then groundLimit d s (J/g) else pressureLimit d s (J/g) (T⁻¹*g)

def pressure (d : ℕ) (s J g T B : ℝ) := g * normalized d s J g T (B/g)

theorem limit (hs : (d:ℝ) < s) (pg : 0 < g) (t : 0 ≤ T)
    (B : ℝ) (η : ℕ → Spins (Site d)) :
    Tendsto (fun L => finite s J g T B (η L) L) atTop (𝓝 (pressure d s J g T B)) := by
  unfold finite pressure normalized
  rcases t.eq_or_lt with rfl|u
  · simp only [ite_true,FieldStrength.ground pg]
    exact (exterior_ground_converges d (J/g) hs (B/g) η).const_mul g
  · simp only [ite_eq_right u.ne',FieldStrength.pressure pg]
    exact (exterior_converges d (J/g) hs (mul_pos (inv_pos.mpr u) pg) (B/g) η).const_mul g

theorem unit_law (hs : (d:ℝ) < s) (u : s ≤ (d:ℝ)+1) (pg : 0 < g) (t : 0 ≤ T) :
    ContDiff ℝ 1 (normalized d s J g T) ∧
      Response.Bound (deriv (normalized d s J g T)) (mass d (s-1)) (4 * budget d (s-1) (J/g)) := by
  unfold normalized
  rcases t.eq_or_lt with rfl|p
  · rw [ite_eq_left rfl]
    exact (ground_no_jump d s (J/g) hs u).2
  · rw [ite_eq_right p.ne']
    exact (no_jump d s (J/g) _ hs u (mul_pos (inv_pos.mpr p) pg)).2

theorem regular (hs : (d:ℝ) < s) (u : s ≤ (d:ℝ)+1) (pg : 0 < g) (t : 0 ≤ T) :
    ContDiff ℝ 1 (pressure d s J g T) := by
  have k := (unit_law (J := J) hs u pg t).1
  exact contDiff_const.mul (k.comp (contDiff_id.div_const g))

theorem derivative (hs : (d:ℝ) < s) (u : s ≤ (d:ℝ)+1) (pg : 0 < g)
    (t : 0 ≤ T) (B : ℝ) :
    deriv (pressure d s J g T) B = deriv (normalized d s J g T) (B/g) := by
  have k := (unit_law (J := J) hs u pg t).1.differentiable one_ne_zero
  have h := (((k (B/g)).hasDerivAt).comp B ((hasDerivAt_id' B).div_const g)).const_mul g
  have eq : pressure d s J g T = (fun x => g * (normalized d s J g T ∘ (fun y => y/g)) x) := rfl
  rw [eq,h.deriv]
  field_simp

theorem scaled (hs : (d:ℝ) < s) (u : s ≤ (d:ℝ)+1) (pg : 0 < g) (t : 0 ≤ T) :
    Inequality d (s-1) (4 * budget d (s-1) (J/g)) (2/g)
      (deriv (pressure d s J g T)) := by
  intro R r a b
  rw [derivative hs u pg t,derivative hs u pg t]
  have h := (unit_law (J := J) hs u pg t).2 R r (a/g) (b/g)
  rw [show 2/g*R*(b-a) = 2*R*(b/g-a/g) by ring]
  exact h

#print axioms limit
#print axioms scaled

/-- For arbitrary exterior spins, the equilibrium magnetization agrees
with the derivative in physical units. -/
theorem spins (hs : (d:ℝ) < s) (u : s ≤ (d:ℝ)+1) (pg : 0 < g) (p : 0 < T)
    (B : ℝ) (η : ℕ → Spins (Site d)) :
    Tendsto (fun L => exteriorMean (interaction d s J g) T⁻¹ B (η L) L)
      atTop (𝓝 (deriv (pressure d s J g T) B)) := by
  rw [derivative hs u pg p.le]
  simp only [normalized,ite_eq_right p.ne',FieldStrength.mean pg]
  exact spin_limit d s (J/g) _ hs u (mul_pos (inv_pos.mpr p) pg) (B/g) η

theorem ground_spins (hs : (d:ℝ) < s) (u : s ≤ (d:ℝ)+1) (pg : 0 < g)
    (B : ℝ) (η : ℕ → Spins (Site d)) (σ : ∀ L, Spins (Box d L))
    (near : Tendsto (fun L => exteriorGround (interaction d s J g) B (η L) L -
      exteriorScore (interaction d s J g) L (η L) B (σ L) / Fintype.card (Box d L))
      atTop (𝓝 0)) :
    Tendsto (fun L => spinDensity d (σ L)) atTop (𝓝 (deriv (pressure d s J g 0) B)) := by
  rw [derivative hs u pg le_rfl,normalized,ite_eq_left rfl]
  apply ground_spin_limit d s (J/g) hs u (B/g) η
  have a := near.div_const g
  rw [zero_div] at a
  refine a.congr ?_
  intro L
  rw [FieldStrength.ground pg,FieldStrength.score_scale pg,mul_div_assoc,← mul_sub,
    mul_div_cancel_left₀ _ pg.ne']

/-- The constant is chosen before the temperature, field and exterior.
It covers the power modulus for d < s < d+1 and the logarithmic endpoint. -/
theorem classical (d : ℕ) [NeZero d] (s J g : ℝ) (hs : (d:ℝ) < s)
    (u : s ≤ (d:ℝ)+1) (pg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∃ P : ℝ → ℝ,
      ContDiff ℝ 1 P ∧
      (∀ B : ℝ, ∀ η : ℕ → Spins (Site d),
        Tendsto (fun L => finite s J g T B (η L) L) atTop (𝓝 (P B))) ∧
      (∀ B t : ℝ, 0 < t → t ≤ 1/2 →
        0 ≤ deriv P (B+t)-deriv P B ∧ deriv P (B+t)-deriv P B ≤ C * modulus (s-d) t) ∧
      (0 < T → ∀ B : ℝ, ∀ η : ℕ → Spins (Site d),
        Tendsto (fun L => exteriorMean (interaction d s J g) T⁻¹ B (η L) L)
          atTop (𝓝 (deriv P B))) ∧
      (T = 0 → ∀ B : ℝ, ∀ η : ℕ → Spins (Site d), ∀ σ : ∀ L, Spins (Box d L),
        Tendsto (fun L => exteriorGround (interaction d s J g) B (η L) L -
          exteriorScore (interaction d s J g) L (η L) B (σ L) / Fintype.card (Box d L))
          atTop (𝓝 0) →
        Tendsto (fun L => spinDensity d (σ L)) atTop (𝓝 (deriv P B))) := by
  let K := 4 * budget d (s-1) (J/g)
  refine ⟨factor d s K (2/g),FieldModulus.factor_pos ..,fun T t =>
    ⟨pressure d s J g T,regular hs u pg t,limit hs pg t,?_,spins hs u pg,?_⟩⟩
  · exact fun B _ p h => FieldModulus.estimate hs u (by positivity) (scaled hs u pg t) B p h
  · rintro rfl
    exact ground_spins hs u pg

#print axioms classical

/-- The limiting free energy in the sign convention of Problem 1.
The exterior may be chosen separately at every size. -/
theorem all_fields (d : ℕ) [NeZero d] (s J g β : ℝ) (hs : (d:ℝ) < s)
    (u : s ≤ (d:ℝ)+1) (pg : 0 < g) (p : 0 < β) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ B : ℝ, ∀ η : ℕ → Spins (Site d),
      Tendsto (fun L => -exteriorPressure (interaction d s J g) β B (η L) L)
        atTop (𝓝 (F B)) := by
  have t := inv_pos.mpr p
  refine ⟨_,(regular (J := J) hs u pg t.le).neg,fun B η => ?_⟩
  have h := (limit (J := J) hs pg t.le B η).neg
  simpa only [finite,ite_eq_right t.ne',inv_inv] using h

#print axioms all_fields

end Thermal.FieldPressure
