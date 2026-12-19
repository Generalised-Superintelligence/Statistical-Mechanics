module

public import Thermal.InsertionCost

/-!
# Counting isolated activities by deleting sites

For a site with occupation probability p the logarithmic cost is
−log(1−p). Charge this cost to the hulls covering the site, then
delete the site. A hull pays once, independently of its volume.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
namespace Thermal.VacancyScan

variable {I Γ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Γ]
variable {G : Model I Γ} {D : Finset I} {h : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

def singles (G : Model I Γ) (D : Finset I) (a : Γ → ℝ) :=
  ∑ g ∈ univ.filter (fun g => G.body g ⊆ D), a g

omit [DecidableEq Γ] in
theorem split (G : Model I Γ) (D : Finset I) (i : I) (a : Γ → ℝ) :
    singles G D a = singles G (D.erase i) a + ∑ g ∈ choices G D i, a g := by
  let S := univ.filter (fun g => G.body g ⊆ D)
  have x : S.filter (fun g => i ∈ G.body g) = choices G D i := by
    ext; simp [S,choices]
  have y : S.filter (fun g => i ∉ G.body g) = univ.filter (fun g => G.body g ⊆ D.erase i) := by
    ext g
    simp only [S,mem_filter,mem_univ,true_and]
    constructor
    · exact fun ⟨b,d⟩ j k => mem_erase.mpr ⟨fun t => d (t ▸ k),b k⟩
    · exact fun k => ⟨k.trans (erase_subset ..),fun t => notMem_erase _ _ (k t)⟩
  unfold singles
  rw [add_comm,← x,← y,sum_filter_add_sum_filter_not]

omit [DecidableEq Γ] in
theorem empty (G : Model I Γ) (h a : Γ → ℝ) :
    log (Z G ∅ h) = 0 ∧ singles G ∅ a = 0 := by
  classical
  have e : plans G ∅ = {∅} := by
    ext A
    rw [mem_singleton]
    constructor
    · intro k
      exact eq_empty_iff_forall_notMem.mpr fun g b =>
        (G.live g).ne_empty (subset_empty.mp (((mem G).mp k).1 _ b))
    · rintro rfl; exact HullGas.empty ..
  have w : univ.filter (fun g => G.body g ⊆ ∅) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun g b =>
      (G.live g).ne_empty (subset_empty.mp (mem_filter.mp b).2)
  simp only [singles,w,sum_empty,Z,e,sum_singleton,score,exp_zero,log_one,and_self]

theorem deletion (u : Dilute G valid η B) (w : valid D h) (i : I) :
    let p := ∑ g ∈ choices G D i, chance G D h g
    let d := log (Z G D h) - log (Z G (D.erase i) h)
    p ≤ d ∧ d ≤ exp (2*η)*p := by
  dsimp only
  let x := Z G D h
  let y := Z G (D.erase i) h
  have a : 0 < x := positive ..
  have b : 0 < y := positive ..
  have p := ratio G D h i
  have l : x/y ≤ exp (2*η) := by
    rw [← log_le_iff_le_exp (div_pos a b),log_div a.ne' b.ne']
    exact PressureRemoval.site u w i
  have r : ∑ g ∈ choices G D i, chance G D h g = 1-y/x := by
    dsimp only [x,y]; linarith only [p]
  constructor
  · rw [r]
    have z := log_le_sub_one_of_pos (div_pos b a)
    rw [log_div b.ne' a.ne'] at z
    change 1-y/x ≤ log x - log y
    linarith only [z]
  rw [← log_div a.ne' b.ne']
  refine (log_le_sub_one_of_pos (div_pos a b)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (sum_nonneg fun g _ => nonneg ..))
  rw [r]
  change x/y - 1 ≤ x/y * (1-y/x)
  exact le_of_eq (by field_simp)

theorem scan (u : Dilute G valid η B) (w : valid D h) {l r : Γ → ℝ} {ε : ℝ}
    (lo : ∀ E ⊆ D, ∀ i ∈ E, ∑ g ∈ choices G E i, l g ≤ ∑ g ∈ choices G E i, chance G E h g)
    (hi : ∀ E ⊆ D, ∀ i ∈ E, ∑ g ∈ choices G E i, chance G E h g ≤
      (∑ g ∈ choices G E i, r g) + ε) :
    singles G D l ≤ log (Z G D h) ∧
      log (Z G D h) ≤ exp (2*η) * (singles G D r + D.card * ε) := by
  induction D using Finset.induction_on with
  | empty => simp [(empty G h l).1,(empty G h l).2,(empty G h r).2]
  | @insert i D a ih =>
    have t := subset_insert i D
    have m := mem_insert_self i D
    obtain ⟨p,q⟩ := ih (u.restrict w t) (fun E b => lo E (b.trans t))
      (fun E b => hi E (b.trans t))
    obtain ⟨x,y⟩ := deletion u w i
    rw [erase_insert a] at x y
    rw [split G _ i l,split G _ i r,erase_insert a,card_insert_of_notMem a,Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [p,(lo _ (Subset.refl _) i m).trans x]
    linarith only [q,y.trans (mul_le_mul_of_nonneg_left (hi _ (Subset.refl _) i m) (exp_pos _).le)]

end Thermal.VacancyScan
