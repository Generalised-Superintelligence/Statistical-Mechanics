module

public import Thermal.DistributedTest

/-!
# Free energy of inserting one decorated hull

Conditioning on a hull deletes its fence and adds one interaction row
to the remaining system. Bound the two changes separately to recover
the isolated Boltzmann weight with an explicit relative error.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
open Thermal.HullRows Thermal.FreezeHull
namespace Thermal.InsertionCost

variable {I Γ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Γ]
variable {G : Model I Γ} {D : Finset I} {h : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

omit [DecidableEq I] [DecidableEq Γ] in
theorem between (G : Model I Γ) (D : Finset I) (h f : Γ → ℝ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      log (Z G D (fun g => h g + f g)) - log (Z G D h) =
        avg G D (shift h f t) f := by
  have d (t : ℝ) : HasDerivAt (fun u => log (Z G D (shift h f u)))
      (avg G D (shift h f t) f) t := by
    have e (u) : energy G D (shift h f u) = SourceTilt.tilt (energy G D h)
        (fun A : ↥(plans G D) => total f A) u := funext fun A => affine G h f u A
    simp only [HullTilt.log_eq,avg,physical]
    change HasDerivAt _ (SourceTilt.mean (energy G D (shift h f t))
      (fun A : ↥(plans G D) => total f A)) t
    simp only [e]
    exact SourceTilt.derivative ..
  obtain ⟨t,ht,r⟩ := exists_hasDerivAt_eq_slope
    (fun u => log (Z G D (shift h f u))) (fun u => avg G D (shift h f u) f)
    zero_lt_one (continuous_iff_continuousAt.mpr
      (fun u => (d u).continuousAt) |>.continuousOn) (fun u _ => d u)
  have a : shift h f 0 = h := by ext; simp [shift]
  have b : shift h f 1 = fun k => h k + f k := by ext; simp [shift]
  exact ⟨t,ht,by simpa [a,b] using r.symm⟩

omit [DecidableEq Γ] [DecidableEq I] in
theorem monotone (G : Model I Γ) (h : Γ → ℝ) {U : Finset I} (e : U ⊆ D) :
    log (Z G U h) ≤ log (Z G D h) := by
  apply log_le_log (positive ..)
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ b => (mem G).mpr (Model.grow ((mem G).mp b) e)) (fun _ _ _ => (exp_pos _).le)

theorem shift_cost (u : Dilute G valid η B) (w : valid D h) {g : Γ} (b : G.body g ⊆ D) :
    |log (Z G (D \ G.fence g) (frozen G h g)) - log (Z G D h)| ≤
      (2+B)*η*size G g := by
  obtain ⟨c,a,d,k⟩ := u.envelope w g b
  obtain ⟨t,ht,r⟩ := between G (D \ G.fence g) h (G.link g)
  have y := (DistributedTest.small u (u.freeze w g b t ht) d a).trans
    (mul_le_mul_of_nonneg_left k u.rare)
  refine (abs_sub_le _ (log (Z G (D \ G.fence g) h)) _).trans ?_
  rw [show frozen G h g = (fun k => h k + G.link g k) from rfl,r,
    abs_sub_comm (log (Z G _ h)),abs_of_nonneg (sub_nonneg.mpr (monotone G h sdiff_subset))]
  have z := PressureRemoval.erase u w (G.fence g)
  unfold size at *
  linarith only [y,z]

theorem probability (u : Dilute G valid η B) (w : valid D h) {g : Γ} (b : G.body g ⊆ D) :
    ∃ x : ℝ, |x - (G.cost g + h g)| ≤ (2+B)*η*size G g ∧ chance G D h g = exp x := by
  let t := log (Z G (D \ G.fence g) (frozen G h g)) - log (Z G D h)
  refine ⟨G.cost g + h g + t,by rw [add_sub_cancel_left]; exact shift_cost u w b,?_⟩
  rw [weight h b,factor,exp_add (G.cost g + h g),exp_sub,
    exp_log (positive ..),exp_log (positive ..),mul_div_assoc]

end Thermal.InsertionCost
