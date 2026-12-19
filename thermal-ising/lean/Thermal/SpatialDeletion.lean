module

public import Thermal.ObjectMean

/-!
# Deletion with a site dependent error

There are two costs for an insertion. The fence clears sites and
the interaction changes the source on sites that remain. We charge
both to the inserted object before averaging over its position.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Hulls Thermal.HullGas Thermal.Occupancy
open Thermal.ObjectMean
namespace Thermal.SpatialDeletion

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]

def Osc (G : Model I Γ) (F : Finset Γ → ℝ) (u : I → ℝ) :=
  ∀ g A, |F (insert g A) - F A| ≤ ∑ i ∈ G.fence g, u i

structure Control (G : Model I Γ) (valid : Finset I → (Γ → ℝ) → Prop) (u b d : I → ℝ) :
    Prop where
  nn : ∀ i, 0 ≤ b i
  shrink : ∀ {D h E}, valid D h → E ⊆ D → valid E h
  freeze : ∀ {D h}, valid D h → ∀ g, G.body g ⊆ D → ∀ t ∈ Set.Icc (0:ℝ) 1,
    valid (D \ G.fence g) (shift h (G.link g) t)
  pay : ∀ {D : Finset I} g, G.body g ⊆ D → ∃ c : I → ℝ,
    (∀ i, 0 ≤ c i) ∧ HullResponse.dominated G (D \ G.fence g) (G.link g) c ∧
    (∑ i ∈ G.fence g, u i) + (∑ i ∈ G.fence g, b i) +
      (∑ j ∈ D \ G.fence g, c j * (2*b j)) ≤ ∑ i ∈ G.fence g, d i
  localize : ∀ {D h}, valid D h → ∀ i ∈ D,
    ∑ g ∈ choices G D i, chance G D h g * (∑ k ∈ G.fence g, d k) ≤ b i

def Stable (G : Model I Γ) (F : Finset Γ → ℝ) (b : I → ℝ) (D : Finset I) (h : Γ → ℝ) :=
  (∀ i ∈ D, |HullGas.expect G D h F - HullGas.expect G (D.erase i) h F| ≤ b i) ∧
  (∀ i ∈ D, ∑ g ∈ choices G D i,
    chance G D h g * |pin G D h F g - HullGas.expect G D h F| ≤ 2*b i)

variable {G : Model I Γ} {valid : Finset I → (Γ → ℝ) → Prop} {u b d : I → ℝ}
variable {D : Finset I} {h : Γ → ℝ} {F : Finset Γ → ℝ}

omit [Fintype Γ] [DecidableEq I] in
theorem inherit_osc (o : Osc G F u) (g : Γ) : Osc G (fun A => F (insert g A)) u := by
  intro k A
  simpa only [Finset.insert_comm k g] using o k (insert g A)

omit [DecidableEq Γ] [DecidableEq I] in
theorem compare {F' : Finset Γ → ℝ} {c : ℝ} (a : ∀ A, |F' A - F A| ≤ c) :
    |HullGas.expect G D h F' - HullGas.expect G D h F| ≤ c := by
  unfold HullGas.expect
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ A ∈ plans G D, prob G D h A * c := by
      apply sum_le_sum
      intro A _
      rw [← mul_sub,abs_mul,abs_of_pos (live ..)]
      exact mul_le_mul_of_nonneg_left (a A) (live ..).le
    _ = c := by rw [← sum_mul,unit,one_mul]

theorem delete (s : Control G valid u b d) (ih : ∀ U ⊆ D, Stable G F b U h) (A : Finset I) :
    |HullGas.expect G D h F - HullGas.expect G (D \ A) h F| ≤ ∑ i ∈ A, b i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi step =>
    have e : D \ insert i A = (D \ A).erase i := by ext; simp; tauto
    rw [e,sum_insert hi,add_comm]
    refine (abs_sub_le _ (HullGas.expect G (D \ A) h F) _).trans (add_le_add step ?_)
    by_cases a : i ∈ D \ A
    · exact (ih _ sdiff_subset).1 i a
    · rw [erase_eq_of_notMem a,sub_self,abs_zero]
      exact s.nn i

theorem insertion (s : Control G valid u b d) (w : valid D h) (o : Osc G F u)
    (ih : ∀ U ⊂ D, ∀ k, valid U k → Stable G F b U k)
    {i : I} (m : i ∈ D) {g : Γ} (a : g ∈ choices G D i) :
    |pin G D h F g - HullGas.expect G (D.erase i) h F| ≤ ∑ k ∈ G.fence g, d k := by
  obtain ⟨p,q⟩ := (allowed G D i g).mp a
  have e := G.inside g q
  have sub : D \ G.fence g ⊆ D.erase i := by
    intro j hj
    obtain ⟨v,l⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨by rintro rfl; exact l e,v⟩
  have strict : D \ G.fence g ⊂ D := ssubset_iff_exists_subset_erase.mpr ⟨i,m,sub⟩
  have r : ∀ U ⊆ D.erase i, Stable G F b U h :=
    fun U l => ih U (ssubset_iff_exists_subset_erase.mpr ⟨i,m,l⟩) h
      (s.shrink w (l.trans (erase_subset ..)))
  have del := delete s r (G.fence g)
  have j : D.erase i \ G.fence g = D \ G.fence g := by
    ext t
    exact ⟨fun l => mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp l).1).2,(mem_sdiff.mp l).2⟩,
      fun l => mem_sdiff.mpr ⟨sub l,(mem_sdiff.mp l).2⟩⟩
  rw [j,abs_sub_comm] at del
  obtain ⟨c,v,l,k⟩ := s.pay g p
  obtain ⟨t,ht,et⟩ := between G (D \ G.fence g) h F (G.link g)
  have change : |HullGas.expect G (D \ G.fence g) (frozen G h g) F -
      HullGas.expect G (D \ G.fence g) h F| ≤ ∑ j ∈ D \ G.fence g, c j * (2*b j) := by
    rw [show frozen G h g = (fun k => h k + G.link g k) from rfl,et]
    exact ObjectMean.bound _ _ l v (ih _ strict _ (s.freeze w g p t ⟨ht.1.le,ht.2.le⟩)).2
  apply le_trans _ k
  rw [add_right_comm,add_assoc]
  refine (abs_sub_le _ (HullGas.expect G (D \ G.fence g) (frozen G h g) F) _).trans
    (add_le_add (compare (o g)) ?_)
  exact (abs_sub_le _ (HullGas.expect G (D \ G.fence g) h F) _).trans (add_le_add change del)

theorem stability (s : Control G valid u b d) (w : valid D h) (o : Osc G F u) :
    Stable G F b D h := by
  induction D using Finset.strongInductionOn generalizing h with
  | _ D recStep =>
    have ih : ∀ U ⊂ D, ∀ k, valid U k → Stable G F b U k := fun U sub k e => recStep U sub e
    have ins (i : I) (m : i ∈ D) :
        ∑ g ∈ choices G D i, chance G D h g *
          |pin G D h F g - HullGas.expect G (D.erase i) h F| ≤ b i := by
      exact (sum_le_sum fun g a => mul_le_mul_of_nonneg_left
        (insertion s w o ih m a) (nonneg ..)).trans (s.localize w i m)
    have site (i : I) (m : i ∈ D) :
        |HullGas.expect G D h F - HullGas.expect G (D.erase i) h F| ≤ b i := by
      rw [ObjectMean.erase G D h F i]
      refine (abs_sum_le_sum_abs ..).trans ?_
      simp only [abs_mul,abs_of_nonneg (nonneg ..)]
      exact ins i m
    refine ⟨site,fun i m => ?_⟩
    calc
      _ ≤ ∑ g ∈ choices G D i, chance G D h g *
          (|pin G D h F g - HullGas.expect G (D.erase i) h F| + b i) := by
        apply sum_le_sum
        intro g _
        refine mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
          (add_le_add le_rfl ?_)) (nonneg ..)
        rw [abs_sub_comm]
        exact site i m
      _ ≤ 2*b i := by
        simp only [mul_add,sum_add_distrib,← sum_mul,two_mul]
        exact add_le_add (ins i m) (mul_le_of_le_one_left (s.nn i) (occupied ..))

theorem remove (s : Control G valid u b d) (w : valid D h) (o : Osc G F u) (A : Finset I) :
    |HullGas.expect G D h F - HullGas.expect G (D \ A) h F| ≤ ∑ i ∈ A, b i :=
  delete s (fun _ a => stability s (s.shrink w a) o) A

theorem pinned_valid (s : Control G valid u b d) (w : valid D h) {g : Γ} (a : G.body g ⊆ D) :
    valid (D \ G.fence g) (frozen G h g) := by
  have e := s.freeze w g a 1 ⟨zero_le_one,le_rfl⟩
  rwa [show shift h (G.link g) 1 = frozen G h g by ext; simp [shift,frozen]] at e

end Thermal.SpatialDeletion
