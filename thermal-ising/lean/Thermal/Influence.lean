module

public import Thermal.HullBounds

/-!
# Susceptibility by induction on the number of sites

When a site is covered, first empty that site, then clear the rest
of its covering object's fence, then change the source. The last
two steps take place in smaller regions. The same charge bound
controls deletion and the derivative used to vary a source.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.FreezeHull
open Thermal.Occupancy Thermal.HullResponse Thermal.HullBounds
namespace Thermal.Influence

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable {G : Model I Γ} {D : Finset I} {h z : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

theorem insertion (u : Dilute G valid η B) (w : valid D h) (obs : ∀ g, |z g| ≤ size G g)
    (ih : ∀ U ⊂ D, ∀ k, valid U k → stable G z η U k)
    {i : I} (m : i ∈ D) {g : Γ} (a : g ∈ choices G D i) :
    |pinned G D h z g - avg G (D.erase i) h z| ≤ 2 * size G g := by
  obtain ⟨b,c⟩ := (allowed G D i g).mp a
  have e := G.inside g c
  have sub : D \ G.fence g ⊆ D.erase i := by
    intro j hj
    obtain ⟨v,l⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨by rintro rfl; exact l e,v⟩
  have s : D \ G.fence g ⊂ D := ssubset_iff_exists_subset_erase.mpr ⟨i,m,sub⟩
  have v := vary u w b (ih _ s)
  have r : ∀ U ⊆ D.erase i, stable G z η U h :=
    fun U l => ih U (ssubset_iff_exists_subset_erase.mpr ⟨i,m,l⟩) h
      (u.restrict w (l.trans (erase_subset ..)))
  have d := delete u r (G.fence g)
  have j : D.erase i \ G.fence g = D \ G.fence g := by
    ext t
    exact ⟨fun l => mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp l).1).2,(mem_sdiff.mp l).2⟩,
      fun l => mem_sdiff.mpr ⟨sub l,(mem_sdiff.mp l).2⟩⟩
  rw [j,abs_sub_comm] at d
  have x : 0 ≤ size G g := zero_le_one.trans (one ..)
  have y := mul_le_mul_of_nonneg_right u.small x
  unfold pinned
  rw [add_sub_assoc]
  refine (abs_add_le ..).trans ((add_le_add (obs g)
    (abs_sub_le _ (avg G (D \ G.fence g) h z) _)).trans ?_)
  unfold size at *
  linarith only [d,v,y]

theorem site (u : Dilute G valid η B) (w : valid D h) (obs : ∀ g, |z g| ≤ size G g)
    (ih : ∀ U ⊂ D, ∀ k, valid U k → stable G z η U k)
    {i : I} (m : i ∈ D) :
    |avg G D h z - avg G (D.erase i) h z| ≤ 2*η := by
  rw [deletion G D h i z]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.frequency w i m) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro g a
  rw [abs_mul,abs_of_nonneg (nonneg ..),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (insertion u w obs ih m a) (nonneg ..)

theorem stability (u : Dilute G valid η B) (w : valid D h) (obs : ∀ g, |z g| ≤ size G g) :
    stable G z η D h := by
  induction D using Finset.strongInductionOn generalizing h with
  | _ D recStep =>
    have ih : ∀ U ⊂ D, ∀ k, valid U k → stable G z η U k := fun U sub k e => recStep U sub e
    refine ⟨fun i m => site u w obs ih m,fun i m => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.frequency w i m) (by norm_num : (0:ℝ) ≤ 3))
    rw [mul_sum]
    apply sum_le_sum
    intro g a
    rw [mul_left_comm (3:ℝ)]
    refine mul_le_mul_of_nonneg_left ((abs_sub_le _ (avg G (D.erase i) h z) _).trans ?_)
      (nonneg ..)
    have e := site u w obs ih m
    rw [abs_sub_comm] at e
    linarith only [insertion u w obs ih m a,e,small u,one G g]

theorem remove (u : Dilute G valid η B) (w : valid D h) (obs : ∀ g, |z g| ≤ size G g)
    (A : Finset I) :
    |avg G D h z - avg G (D \ A) h z| ≤ A.card * (2*η) :=
  delete u (fun _ l => stability u (u.restrict w l) obs) A

theorem susceptibility (u : Dilute G valid η B) (w : valid D h)
    (obs : ∀ g, |z g| ≤ size G g) {f : Γ → ℝ} {c : I → ℝ}
    (locality : dominated G D f c) (nn : ∀ i, 0 ≤ c i) :
    |response G D h f z| ≤ 3 * η * ∑ i ∈ D, c i :=
  bound h z locality nn (stability u w obs).2

end Thermal.Influence
