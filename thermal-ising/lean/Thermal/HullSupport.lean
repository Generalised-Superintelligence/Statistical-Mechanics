module

public import Thermal.FrequencyGain

/-!
# Comparing two gas laws on the same set of legal configurations
-/

@[expose] public section
noncomputable section
open Filter Topology Finset Real Thermal.Hulls Thermal.HullGas Thermal.FreezeHull
open Thermal.HullBounds Thermal.Occupancy
namespace Thermal.HullSupport

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable {G H : Model I Γ} {D : Finset I} {h z : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

omit [DecidableEq Γ] [DecidableEq I] in
theorem support (p : plans G D = plans H D) :
    expect G D 0 (fun A => score H 0 A - score G 0 A) ≤
      log (Z H D 0) - log (Z G D 0) := by
  have u := Gibbs.support 1 (fun A : ↥(plans G D) => score G 0 A)
    (fun A => score H 0 A) zero_lt_one
  have r : Gibbs.Z 1 (fun A : ↥(plans G D) => score H 0 A) = Z H D 0 := by
    simp only [Gibbs.Z, one_mul, Z, ← p]
    exact sum_attach (plans G D) (fun A => exp (score H 0 A))
  rw [Gibbs.free, Gibbs.free, r, ← raw, div_one, div_one] at u
  rw [physical, SourceTilt.mean]
  exact le_sub_iff_add_le'.mpr u

def incident (G : Model I Γ) (D : Finset I) (g : Γ) :=
  avg G (D \ G.fence g) (frozen G 0 g) (G.link g)

theorem pairs (G : Model I Γ) (D : Finset I) :
    expect G D 0 (fun A => ∑ g ∈ A, total (G.link g) A) =
      ∑ g, chance G D 0 g * incident G D g := by
  have e (g : Γ) := observation (0 : Γ → ℝ) (G.link g) 0 G D g
  simp only [pinned, G.diagonal, zero_add, sub_zero] at e
  unfold incident
  simp only [← e, present, sum_filter]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun A _ => ?_
  simp only [← sum_filter]
  rw [show univ.filter (fun g => g ∈ A) = A by ext; simp, mul_sum]

theorem identity {a : ℝ} (p : ∀ g k, H.link g k - G.link g k = a * G.link g k) :
    expect G D 0 (fun A => score H 0 A - score G 0 A) =
      ∑ g, (H.cost g - G.cost g + a/2 * incident G D g) * chance G D 0 g := by
  have e (A : Finset Γ) : score H 0 A - score G 0 A =
      total (fun g => H.cost g - G.cost g) A +
      a/2 * ∑ g ∈ A, total (G.link g) A := by
    rw [score, score, total, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    have f : total (H.link g) A - total (G.link g) A = a * total (G.link g) A := by
      simp only [total, ← sum_sub_distrib, p, mul_sum]
    linarith only [f]
  have u (z : Γ → ℝ) (f : Finset Γ → ℝ) :
      expect G D 0 (fun A => total z A + a/2 * f A) =
      avg G D 0 z + a/2 * expect G D 0 f := by
    unfold avg HullGas.expect
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [u, DistributedTest.formula, pairs, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem interaction (u : Dilute G valid η B) (w : valid D 0) {g : Γ}
    (b : G.body g ⊆ D) : |incident G D g| ≤ η * (B * size G g) := by
  obtain ⟨c,v,k,t⟩ := u.envelope w g b
  have r := (HullResponse.derivative G (D \ G.fence g) 0 (G.link g) (G.link g) 1).continuousAt
  have y : shift 0 (G.link g) 1 = frozen G 0 g := by ext; simp [shift, frozen]
  unfold incident
  rw [← y]
  apply le_of_tendsto (r.abs.continuousWithinAt (s := Set.Iio 1))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with x l p
  exact (DistributedTest.small u (u.freeze w g b x ⟨p,l⟩) k v).trans
    (mul_le_mul_of_nonneg_left t u.rare)

theorem charge (u : Dilute G valid η B) (w : valid D h) :
    ∑ g, chance G D h g * size G g ≤ D.card*η := by
  have v : HullResponse.dominated G D (fun _ => 1) (fun _ => 1) := by
    intro g _
    simp only [abs_one, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_pos.mpr (G.live g)
  have e := HullResponse.distribute v (fun g => chance G D h g * size G g)
    (fun g => mul_nonneg (nonneg ..) (zero_le_one.trans (HullBounds.one ..)))
    (fun g a => by rw [Occupancy.off G D h a, zero_mul])
  simp only [abs_one, one_mul] at e
  rw [← nsmul_eq_mul, ← sum_const]
  exact e.trans (sum_le_sum fun i p => u.frequency w i p)

/-- The cost of changing pair interactions is quadratic in the
occupation bound. A change in the single-body term costs only one
factor of the occupation bound. -/
theorem comparison {a L : ℝ} (u : Dilute G valid η B) (w : valid D 0)
    (p : plans G D = plans H D) (r : ∀ g k, H.link g k - G.link g k = a * G.link g k)
    (v : 0 ≤ L) (f : ∀ g, |H.cost g - G.cost g - z g| ≤ L * size G g) :
    (∑ g, z g * chance G D 0 g) - D.card * ((L + |a| *η*B)*η) ≤
      log (Z H D 0) - log (Z G D 0) := by
  refine le_trans ?_ (support p)
  rw [identity r, sub_le_comm, ← sum_sub_distrib]
  have e : 0 ≤ L + |a| *η*B :=
    add_nonneg v (mul_nonneg (mul_nonneg (abs_nonneg _) u.rare) u.cost)
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge u w) e)
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  by_cases b : G.body g ⊆ D
  · have k := mul_le_mul_of_nonneg_left (interaction u w b) (abs_nonneg a)
    have t : |a/2 * incident G D g| ≤ |a| *η*B * size G g := by
      rw [abs_mul, abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
      linarith only [k, mul_nonneg (abs_nonneg a) (abs_nonneg (incident G D g))]
    rw [← sub_mul, mul_comm (chance ..), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (f g)).1, (abs_le.mp t).1]) (nonneg ..)
  simp [Occupancy.off G D 0 b]

end Thermal.HullSupport
