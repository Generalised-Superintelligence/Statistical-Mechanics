module

public import Thermal.Field

/-!
# Field differentiability at zero temperature

Maximize the finite spin score. The pressure differs from this maximum
per site by at most log(2)/β uniformly in the volume and field. This gives
convergence of the ground-state pressures and lets the finite response
estimate pass to the same limit with β increasing along the boxes.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace Thermal.Grid

open Replica

def best {Ω : Type*} [Fintype Ω] [Nonempty Ω] (h : Ω → ℝ) :=
  univ.sup' univ_nonempty h

private lemma bound_free {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : Ω → ℝ) {β : ℝ} (temp : 0 < β) :
    best h ≤ Gibbs.free β h ∧
    Gibbs.free β h ≤ best h + log (Fintype.card Ω) / β := by
  obtain ⟨x,hx,eq⟩ := exists_mem_eq_sup' univ_nonempty h
  unfold Gibbs.free
  constructor
  · have h₁ : exp (β * best h) ≤ Gibbs.Z β h := by
      unfold best
      rw [eq]
      exact single_le_sum (f := fun i => exp (β * h i)) (fun _ _ => (exp_pos _).le) hx
    have l := log_le_log (exp_pos _) h₁
    rw [log_exp] at l
    rw [le_div_iff₀ temp, mul_comm]
    exact l
  · have h₂ : Gibbs.Z β h ≤ (Fintype.card Ω : ℝ) * exp (β * best h) := by
      have r := sum_le_card_nsmul univ (fun i => exp (β * h i))
        (exp (β * best h)) (fun i hi =>
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_sup' h hi) temp.le))
      simpa only [Gibbs.Z, card_univ, nsmul_eq_mul] using r
    have l := log_le_log (Gibbs.Zpos _ _) h₂
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at l
    field_simp
    linarith

variable {d : ℕ}

def groundBox (J : Site d → ℝ) (a : ℝ) (L : ℕ) :=
  best (score (matrix J L) a) / Fintype.card (Box d L)

lemma entropy_error (J : Site d → ℝ) (a : ℝ) (L : ℕ) [NeZero L]
    {β : ℝ} (temp : 0 < β) :
    groundBox J a L ≤ boxPressure J β a L ∧
      boxPressure J β a L ≤ groundBox J a L + log 2 / β := by
  have N := size (ι := Box d L)
  have h := bound_free (score (matrix J L) a) temp
  have logSize : log (Fintype.card (Spins (Box d L))) =
      (Fintype.card (Box d L) : ℝ) * log 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  rw [logSize] at h
  unfold groundBox boxPressure pressure
  refine ⟨div_le_div_of_nonneg_right h.1 N.le, ?_⟩
  refine (div_le_div_of_nonneg_right h.2 N.le).trans_eq ?_
  field_simp

variable (d : ℕ) [NeZero d]

def groundLimit (s J a : ℝ) := limUnder atTop (groundBox (physical d s J) a)

theorem ground_converges {s : ℝ} (J : ℝ) (hs : (d:ℝ) < s) (a : ℝ) :
    Tendsto (groundBox (physical d s J) a) atTop (𝓝 (groundLimit d s J a)) := by
  have ck : CauchySeq (groundBox (physical d s J) a) := by
    rw [Metric.cauchySeq_iff]
    intro ε p
    have err : Tendsto (fun b : ℝ => log 2 / b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    obtain ⟨β, small, temp⟩ := ((err.eventually (gt_mem_nhds
      (show (0:ℝ) < ε/3 by linarith))).and (eventually_gt_atTop 0)).exists
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp (converges d J hs temp a).cauchySeq (ε/3)
      (by linarith)
    refine ⟨n+1, fun k hk l hl => ?_⟩
    have : NeZero k := ⟨by omega⟩
    have : NeZero l := ⟨by omega⟩
    have short := hn k (by omega) l (by omega)
    rw [Real.dist_eq, abs_lt] at short ⊢
    have h₁ := entropy_error (physical d s J) a k temp
    have h₂ := entropy_error (physical d s J) a l temp
    constructor <;> linarith
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete ck
  unfold groundLimit
  rw [hp.limUnder_eq]
  exact hp

theorem ground_no_jump (s J : ℝ) (hs : (d:ℝ) < s) (upper : s ≤ (d:ℝ)+1) :
    (∀ a, Tendsto (groundBox (physical d s J) a) atTop (𝓝 (groundLimit d s J a))) ∧
    ContDiff ℝ 1 (groundLimit d s J) ∧
    Response.Bound (deriv (groundLimit d s J)) (mass d (s-1)) (4 * budget d (s-1) J) := by
  let β := fun n : ℕ => ((n+1 : ℕ) : ℝ)
  have pos (n : ℕ) : 0 < β n := by unfold β; positivity
  refine ⟨ground_converges d J hs, response d J hs upper pos ?_⟩
  intro a
  have div : Tendsto (fun n => log 2 / β n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have low := (ground_converges d J hs a).comp (tendsto_add_atTop_nat 1)
  have high := low.add div
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low high
  · exact fun n => (entropy_error _ a _ (pos n)).1
  · exact fun n => (entropy_error _ a _ (pos n)).2

end Thermal.Grid
#print axioms Thermal.Grid.ground_no_jump
