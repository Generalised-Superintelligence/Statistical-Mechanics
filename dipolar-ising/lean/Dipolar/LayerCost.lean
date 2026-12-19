module

public import Dipolar.FrozenShape

/-!
# Cost of removing all objects of area at least N

Scan the sites of the domain once. At each site forbid every large
body meeting it. The resulting catalogues are hereditary, so the
one-site second moment estimate applies throughout the scan.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.MarkInteraction Dipolar.StaticField
open Thermal Thermal.Hulls Thermal.HullGas Thermal.ShapeSum Thermal.FillingCode
open Thermal.Catalogue Dipolar.FrozenShape

namespace Dipolar.LayerCost

variable {W Γ Ξ : Type*} [Zero W] [Fintype Γ] [DecidableEq Γ] [DecidableEq Ξ]
variable {G : Model Site Γ} {T : Γ → Site → W} {m : W → ℝ} {v r : Site → ℝ}
variable {D : Finset Site} {h : Γ → ℝ} {s : Γ → Ξ} {n : Ξ → ℕ} {K τ : ℝ} {N : ℕ}

def toll (K τ : ℝ) (N : ℕ) := budget K τ / (N:ℝ)^2

def shorter (G : Model Site Γ) (D : Finset Site) (h : Γ → ℝ) (N : ℕ) :=
  ∑ A ∈ (plans G D).filter (fun A => ∀ g ∈ A, (G.body g).card < N), exp (score G h A)

theorem first (G : Model Site Γ) (D : Finset Site) (h : Γ → ℝ) (N : ℕ) :
    remain G D h (admit G D N ∅) = 1 := by
  unfold remain HullGas.expect
  refine Eq.trans ?_ (unit G D h)
  apply sum_congr rfl
  intro A t
  have p : A ⊆ admit G D N ∅ := fun g w => mem_filter.mpr ⟨mem_univ _,
    ((mem G).mp t).1 _ w,Or.inr (by simp)⟩
  simp [keep,p]

theorem last (G : Model Site Γ) (D : Finset Site) (h : Γ → ℝ) (N : ℕ) :
    remain G D h (admit G D N D) = shorter G D h N / Z G D h := by
  have e (A : Finset Γ) (w : A ∈ plans G D) :
      A ⊆ admit G D N D ↔ ∀ g ∈ A, (G.body g).card < N := by
    have a := ((mem G).mp w).1
    constructor
    · intro t g b
      obtain ⟨i,x⟩ := G.live g
      exact (mem_filter.mp (t b)).2.2.resolve_right
        (fun z => disjoint_left.mp z x (a g b x))
    exact fun t g b => mem_filter.mpr ⟨mem_univ _,a g b,Or.inl (t g b)⟩
  rw [Catalogue.partition,shorter,filter_congr e]

theorem base (G : Model Site Γ) (D : Finset Site) (h : Γ → ℝ) (N : ℕ) :
    0 < shorter G D h N :=
  sum_pos (fun _ _ => exp_pos _) ⟨∅,mem_filter.mpr ⟨HullGas.empty ..,by simp⟩⟩

theorem le (G : Model Site Γ) (D : Finset Site) (h : Γ → ℝ) (N : ℕ) :
    shorter G D h N ≤ Z G D h :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => (exp_pos _).le)

variable (u : System G T m v r) (p : valid m v r G T D h)
variable (a : ShapePrice.Suppressed G T m v r s n τ)
variable (b : ∀ g k, s g = s k → G.body g = G.body k)
variable (l : Layout G s n K) (e : ratio K τ < 1) (x : 0 < N)

include u p a b l e x

theorem one (A : Finset Site) (i : Site) :
    ∑ g ∈ affected G N i, probOf G D h (admit G D N A) g ≤ toll K τ N := by
  have w := FrozenShape.conditional u p a b (closed G D N A)
  have q := ShapeSum.weighted l.count l.base (exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 64) e i (fun _ => Catalogue.norm ..)
    (fun _ => sq_nonneg _) (body l) w
  rw [toll,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ q
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun g => N ≤ (G.body g).card) (hit G i))
    (fun _ _ _ => mul_nonneg (Catalogue.norm ..) (sq_nonneg _)))
  exact sum_le_sum fun g d => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (mem_filter.mp d).2) _) (Catalogue.norm ..)

theorem scan (w : 2*budget K τ ≤ 1) (A : Finset Site) :
    -log (remain G D h (admit G D N A)) ≤ A.card * (2*toll K τ N) := by
  induction A using Finset.induction_on with
  | empty => simp [first]
  | @insert i A f ih =>
    let H := admit G D N A
    let X := remain G D h H
    let Y := remain G D h (H \ affected G N i)
    have q : X - Y ≤ toll K τ N * X :=
      (missing G D h H (affected G N i)).trans
        (mul_le_mul_of_nonneg_right (one u p a b l e x A i) (Catalogue.positive ..).le)
    have v : 1 - Y/X ≤ toll K τ N := by
      rw [sub_le_comm]
      exact (le_div_iff₀ (Catalogue.positive ..)).mpr (by linarith only [q])
    have t := nonnegative l.base e
    have g : 2*toll K τ N ≤ 1 := by
      have r : (1:ℝ) ≤ N := by exact_mod_cast x
      exact (mul_le_mul_of_nonneg_left
        (div_le_self t (one_le_pow₀ r)) (by norm_num : (0:ℝ) ≤ 2)).trans w
    have z := PressureRemoval.log_price (Catalogue.positive ..) (Catalogue.positive ..)
        v g (div_nonneg t (sq_nonneg _))
    rw [FrozenShape.next,card_insert_of_notMem f,Nat.cast_add,Nat.cast_one]
    unfold Y X H at *
    linarith only [z,ih]

theorem compare (w : 2*budget K τ ≤ 1) :
    |log (Z G D h) - log (shorter G D h N)| ≤ D.card * (2*toll K τ N) := by
  have q := scan u p a b l e x w D
  rw [last,log_div (base ..).ne' (HullGas.positive ..).ne',neg_sub] at q
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (base ..) (le ..)))]
  exact q

end Dipolar.LayerCost
