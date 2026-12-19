module

public import Thermal.SpatialDeletion

/-!
# Correlations by revealing occupied sites

Expose only the sites read by one of the tests. At each step the
unseen sites carry a gas of the same kind. The deletion estimate for
the other test pays for the change of its conditional expectation.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Hulls Thermal.HullGas Thermal.Occupancy
open Thermal.ObjectMean Thermal.SpatialDeletion
namespace Thermal.Reveal

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]

def Reads (G : Model I Γ) (D S : Finset I) (H : Finset Γ → ℝ) :=
  ∀ g, G.body g ⊆ D → Disjoint (G.body g) S → ∀ A, H (insert g A) = H A

def cov (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) (F H : Finset Γ → ℝ) :=
  HullGas.expect G D h (F * H) - HullGas.expect G D h F * HullGas.expect G D h H

variable {G : Model I Γ} {valid : Finset I → (Γ → ℝ) → Prop} {u b d : I → ℝ}
variable {D S : Finset I} {h : Γ → ℝ} {F H : Finset Γ → ℝ} {M R : ℝ}

omit [Fintype Γ] [DecidableEq I] in
theorem constant (p : Reads G D S H) (q : Disjoint D S)
    {A : Finset Γ} (e : ∀ g ∈ A, G.body g ⊆ D) : H A = H ∅ := by
  induction A using Finset.induction_on with
  | empty => rfl
  | @insert g A _ ih =>
    have a := e g (mem_insert_self ..)
    exact (p g a (q.mono_left a) A).trans (ih fun k m => e k (mem_insert_of_mem m))

omit [DecidableEq I] in
theorem outside (p : Reads G D S H) (q : Disjoint D S) : cov G D h F H = 0 := by
  have a (A) (w : A ∈ plans G D) := constant p q ((mem G).mp w).1
  have r : HullGas.expect G D h H = H ∅ := by
    calc
      _ = ∑ A ∈ plans G D, prob G D h A * H ∅ :=
        sum_congr rfl fun A w => by rw [a A w]
      _ = _ := by rw [← sum_mul,unit,one_mul]
  rw [cov,r,sub_eq_zero,HullGas.expect,HullGas.expect,sum_mul]
  exact sum_congr rfl fun A w => by rw [Pi.mul_apply,a A w,mul_assoc]

omit [Fintype Γ] in
theorem smaller (p : Reads G D S H) {E : Finset I} {i : I} (l : E ⊆ D.erase i) :
    Reads G E (S.erase i) H := by
  intro g z e
  apply p g ((z.trans l).trans (erase_subset ..))
  exact disjoint_left.mpr fun j a c =>
    disjoint_left.mp e a (mem_erase.mpr ⟨(mem_erase.mp (l (z a))).1,c⟩)

omit [Fintype Γ] [DecidableEq I] in
theorem fixed (p : Reads G D S H) (g : Γ) : Reads G D S (fun A => H (insert g A)) := by
  intro k z e A
  simpa only [Finset.insert_comm k g] using p k z e (insert g A)

omit [DecidableEq Γ] [DecidableEq I] in
theorem bounded (G : Model I Γ) (D : Finset I) (h : Γ → ℝ)
    (q : ∀ A, |H A| ≤ M) : |HullGas.expect G D h H| ≤ M := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ A ∈ plans G D, prob G D h A * M := by
      apply sum_le_sum
      intro A _
      rw [abs_mul,abs_of_pos (live ..)]
      exact mul_le_mul_of_nonneg_left (q A) (live ..).le
    _ = M := by rw [← sum_mul,unit,one_mul]

omit [DecidableEq Γ] [DecidableEq I] in
theorem recenter (q : ∀ A, |H A| ≤ M) (a : |cov G D h F H| ≤ R) (c : ℝ) :
    |HullGas.expect G D h (F * H) - c * HullGas.expect G D h H| ≤
    R + |HullGas.expect G D h F - c| * M := by
  refine (abs_sub_le _ (HullGas.expect G D h F * HullGas.expect G D h H) _).trans
    (add_le_add a ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (bounded G D h q) (abs_nonneg _)

theorem combine (s : Control G valid u b d) (w : valid D h) (o : Osc G F u)
    (q : ∀ A, |H A| ≤ M) {i : I} (m : i ∈ D)
    (e : |cov G (D.erase i) h F H| ≤ R)
    (a : ∀ g ∈ choices G D i,
      |cov G (D \ G.fence g) (frozen G h g)
        (fun A => F (insert g A)) (fun A => H (insert g A))| ≤ R) :
    |cov G D h F H| ≤ R + 3*M*b i := by
  let c := HullGas.expect G D h F
  let p := vacant G D h i
  let t := choices G D i
  have nn := (abs_nonneg _).trans (q ∅)
  have st := stability s w o
  have j : |HullGas.expect G (D.erase i) h (F * H) - c * HullGas.expect G (D.erase i) h H| ≤
      R + b i * M := by
    refine (recenter q e c).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ nn))
    rw [abs_sub_comm]
    exact st.1 i m
  have k : ∀ g ∈ t, |pin G D h (F * H) g - c * pin G D h H g| ≤
      R + |pin G D h F g - c| * M := fun g x =>
    recenter (fun A => q (insert g A)) (a g x) c
  have rel : cov G D h F H =
      p * (HullGas.expect G (D.erase i) h (F*H) - c * HullGas.expect G (D.erase i) h H) +
      ∑ g ∈ t, chance G D h g * (pin G D h (F*H) g - c * pin G D h H g) := by
    rw [cov,ObjectMean.split G D h (F*H) i,ObjectMean.split G D h H i]
    simp only [p,t,c,mul_add,mul_sum,mul_sub,sum_sub_distrib]
    rw [show ∑ g ∈ choices G D i, chance G D h g * (HullGas.expect G D h F * pin G D h H g) =
        ∑ g ∈ choices G D i, HullGas.expect G D h F * (chance G D h g * pin G D h H g)
      from sum_congr rfl fun _ _ => mul_left_comm ..]
    ring
  rw [rel]
  refine (abs_add_le ..).trans ?_
  calc
    _ ≤ p * (R + b i * M) +
        ∑ g ∈ t, chance G D h g * (R + |pin G D h F g - c| * M) := by
      rw [abs_mul,abs_of_nonneg (free ..)]
      refine add_le_add (mul_le_mul_of_nonneg_left j (free ..)) ((abs_sum_le_sum_abs ..).trans ?_)
      refine sum_le_sum fun g x => ?_
      rw [abs_mul,abs_of_nonneg (nonneg ..)]
      exact mul_le_mul_of_nonneg_left (k g x) (nonneg ..)
    _ ≤ R + 3*M*b i := by
      have one : p + ∑ g ∈ t, chance G D h g = 1 := probabilities ..
      have small : p ≤ 1 :=
        (le_add_of_nonneg_right (sum_nonneg fun g (_ : g ∈ t) => nonneg G D h g)).trans one.le
      have t₁ := mul_le_of_le_one_left (mul_nonneg (s.nn i) nn) small
      have t₂ : (∑ g ∈ t, chance G D h g * |pin G D h F g - c|) * M ≤ (2*b i)*M :=
        mul_le_mul_of_nonneg_right (st.2 i m) nn
      simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul]
      linarith only [congrArg (fun x => x * R) one,t₁,t₂]

theorem decay (s : Control G valid u b d) (w : valid D h) (o : Osc G F u)
    (p : Reads G D S H) (q : ∀ A, |H A| ≤ M) :
    |cov G D h F H| ≤ 3*M*∑ i ∈ S, b i := by
  induction D using Finset.strongInductionOn generalizing h F H S with
  | _ D ih =>
    by_cases dis : Disjoint D S
    · rw [outside p dis,abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) ((abs_nonneg _).trans (q ∅)))
        (sum_nonneg fun i _ => s.nn i)
    obtain ⟨i,m,r⟩ := not_disjoint_iff.mp dis
    rw [← add_sum_erase S b r,add_comm,mul_add]
    apply combine s w o q m
    · exact ih _ (erase_ssubset m) (s.shrink w (erase_subset ..)) o
        (smaller p (Subset.refl _)) q
    · intro g a
      obtain ⟨z,l⟩ := (allowed G D i g).mp a
      have sub : D \ G.fence g ⊆ D.erase i := by
        intro j y
        obtain ⟨x,k⟩ := mem_sdiff.mp y
        exact mem_erase.mpr ⟨by rintro rfl; exact k (G.inside g l),x⟩
      have e := ssubset_iff_exists_subset_erase.mpr ⟨i,m,sub⟩
      exact ih _ e (pinned_valid s w z) (inherit_osc o g)
        (fixed (smaller p sub) g) (fun A => q (insert g A))

end Thermal.Reveal
