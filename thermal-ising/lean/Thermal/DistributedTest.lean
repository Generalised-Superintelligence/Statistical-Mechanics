module

public import Thermal.RemoteRows
public import Thermal.PressureRemoval

/-!
# A response inequality for a source with many components

An object can carry any number of readings. For a fixed external
field only its total score matters. Divide that score among the sites
of its body in proportion to their individual bounds. The resulting
test is local even when there is no preferred scalar field.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds
open Thermal.HullResponse Thermal.HullTests Thermal.DomainField

namespace Thermal.DistributedTest

variable {I Γ : Type*} [DecidableEq I] {G : Model I Γ} {D : Finset I}
variable {c : I → ℝ} {f h : Γ → ℝ}

theorem represent (d : dominated G D f c) :
    ∃ X, localTest G X ∧ agrees G D f (HullTilt.input D c X) := by
  let a (g : Γ) := ∑ i ∈ G.body g, c i
  let X (i : I) (g : Γ) := if G.body g ⊆ D ∧ i ∈ G.body g then f g / a g else 0
  refine ⟨X,?_,?_⟩
  · intro i g
    unfold X
    split
    next u =>
      rw [ite_eq_left u.2,abs_div]
      by_cases e : a g = 0
      · simp [e]
      exact (div_le_iff₀ (abs_pos.mpr e)).mpr (by
        rw [one_mul]; exact (d g u.1).trans (le_abs_self _))
    next => split <;> simp
  · intro g b
    have e : D.filter (fun i => i ∈ G.body g) = G.body g := by
      ext i; exact mem_filter.trans ⟨And.right,fun m => ⟨b m,m⟩⟩
    simp only [HullTilt.input,combine,X,b,true_and,mul_ite,mul_zero,← sum_filter,e,← sum_mul]
    change f g = a g * (f g / a g)
    by_cases h : a g = 0
    · have l : |f g| ≤ 0 := (d g b).trans h.le
      simp [abs_nonpos_iff.mp l]
    rw [mul_div_cancel₀ _ h]

variable [Fintype Γ] [DecidableEq Γ] {η B : ℝ}

omit [DecidableEq I] in
theorem formula (G : Model I Γ) (D : Finset I) (h f : Γ → ℝ) :
    avg G D h f = ∑ g, f g * chance G D h g := by
  simp only [avg,HullGas.expect,total,chance,sum_filter,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun A _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [show univ.filter (fun g => g ∈ A) = A by ext; simp]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem small {valid : Finset I → (Γ → ℝ) → Prop} (u : Dilute G valid η B)
    (p : valid D h) (d : dominated G D f c) (v : ∀ i, 0 ≤ c i) :
    |avg G D h f| ≤ η * ∑ i ∈ D, c i := by
  rw [formula]
  apply (abs_sum_le_sum_abs ..).trans
  simp only [abs_mul,abs_of_nonneg (nonneg ..)]
  refine (distribute d (chance G D h) (fun _ => nonneg ..) (fun _ b => Occupancy.off G D h b)).trans ?_
  rw [mul_comm η,sum_mul]
  exact sum_le_sum fun i m => mul_le_mul_of_nonneg_left
    ((sum_le_sum fun g _ => le_mul_of_one_le_right (nonneg ..) (one G g)).trans
      (u.frequency p i m)) (v i)

theorem along {valid : Finset I → (Γ → ℝ) → Prop} (u : Dilute G valid η B)
    (p : ∀ k, agrees G D f k → ∀ t ∈ Set.Ioo (0:ℝ) 1, valid D (shift 0 k t))
    (d : dominated G D f c) :
    let a := avg G D 0 f
    let m := 3*η * ∑ i ∈ D, (c i)^2
    let δ := log (Z G D f) - log (Z G D 0)
    a ≤ δ ∧ δ ≤ a + m/2 ∧ avg G D f f ≤ a + m := by
  obtain ⟨X,v,e⟩ := represent d
  have path := p _ e
  have r := HullTilt.partition u v path
  have b := HullTilt.gain u v path
  have s : shift 0 (HullTilt.input D c X) 1 = HullTilt.input D c X := by
    ext; simp [shift]
  have a : avg G D 0 f = HullTilt.linear G D 0 c X := by
    refine Eq.trans ?_ (expected G D 0 D c X)
    exact sum_congr rfl fun A m => congrArg (_ * ·) (total_eq e ((mem G).mp m))
  dsimp only at r ⊢
  rw [s] at r b
  rw [a,partition e,gain e]
  exact ⟨r.1,r.2,b⟩

theorem response (u : Dilute G (RemoteRows.valid G) η B)
    (p : RemoteRows.valid G D f) (d : dominated G D f c) :
    let a := avg G D 0 f
    let m := 3*η * ∑ i ∈ D, (c i)^2
    let δ := log (Z G D f) - log (Z G D 0)
    a ≤ δ ∧ δ ≤ a + m/2 ∧ avg G D f f ≤ a + m := by
  refine along u (fun k e t b => RemoteRows.change (RemoteRows.ray p b) ?_) d
  intro g w
  rw [shift,shift,e g w]

end Thermal.DistributedTest
