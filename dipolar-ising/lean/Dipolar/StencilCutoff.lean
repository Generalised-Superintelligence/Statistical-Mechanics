module

public import Dipolar.StencilBudget

/-!
# From rational arrays to an exclusion for all finite changes
-/

@[expose] public section
noncomputable section
open Finset Dipolar.EdgeIntervals
open Dipolar.Stencil (Data c w weights amounts)
open Dipolar.HermiteWeights (short long H)
open Dipolar.TriangleLift (small step)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (E)
open Dipolar.RunEnergy (U)
open Dipolar.RunSeries (line)
open Dipolar.StaggeredSelection (zetaThree)
open scoped Classical
open Dipolar.StencilBounds (upper lower credit)
open Dipolar.MixedWeights (Admissible mass score)
open Dipolar.MixedMany (Scheme total)
open Dipolar.MixedAxis (reserve)
open Dipolar.StencilBudget (pair many earned tail)
open Dipolar.PlaneKernel (Site)
open Dipolar.MixedStripe (columns)
open Dipolar.RunEnergy (expense)
open Dipolar.ColumnCriterion (Test)
open Dipolar.MixedBudget (Pays)
namespace Dipolar.StencilCutoff

def check (h : ℕ) (z : Table) (cost : ℕ) :=
  let a : ℤ := if h ≤ 4 then 13180000 else 19770000
  let b : ℤ := if h ≤ 4 then 5616000 else 5924000
  decide ((4*upper h z - b)*(h:ℤ)^2+a ≤ cost*(h:ℤ)^2)

def threshold (Q : ℕ) : ℤ :=
  if Q ≤ 3 then 4600000 else if Q = 4 then 4900000 else 5500000

variable {h b j i Q k n : ℕ} {z : Table} {A : Data}

theorem below (v : Verified h z b) (p : 3 ≤ h) (t : check h z n = true) :
    unit * E h (s h) < (n:ℝ) := by
  have r := (StencilBounds.bounds v).2
  have e := mul_lt_mul_of_pos_left (StencilBounds.cutoff p) Stencil.positive
  have u : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  simp only [check,decide_eq_true_eq] at t
  split_ifs at t e with g
  · have l : (4*(upper h z:ℝ) - 5616000) * (h:ℝ)^2 + 13180000 ≤ n*(h:ℝ)^2 := by
      exact_mod_cast t
    norm_num [unit] at r e ⊢
    field_simp at e
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (h:ℝ))
    linarith only [e,l,mul_le_mul_of_nonneg_right r (sq_nonneg (h:ℝ))]
  have l : (4*(upper h z:ℝ) - 5924000) * (h:ℝ)^2 + 19770000 ≤ n*(h:ℝ)^2 := by
    exact_mod_cast t
  norm_num [unit] at r e ⊢
  field_simp at e
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (h:ℝ))
  linarith only [e,l,mul_le_mul_of_nonneg_right r (sq_nonneg (h:ℝ))]

theorem simple (v : Verified h z b) (p : 3 ≤ h) (f : A.n < h)
    (u : tail h z A = true) (a : pair A = true) (d : Pays h (weights A))
    (t : check h z (earned A 2) = true) : Test h := by
  apply MixedEstimate.test p (StencilBudget.two v f u a) d
  exact lt_of_mul_lt_mul_left (by rw [StencilBudget.score_eq];exact below v p t) Stencil.positive.le

theorem strict (p : 9 ≤ h) : E h (s h) < 4*s h-5 := by
  have t := StencilBounds.cutoff (by omega : 3 ≤ h)
  rw [ite_eq_right (by omega : ¬ h ≤ 4)] at t
  have c : (9:ℝ) ≤ h := by exact_mod_cast p
  have e : 1977/100/(h:ℝ)^2 ≤ 1/4 := by field_simp;nlinarith
  linarith only [t,e]

theorem thin (v : Verified h z b) (m : Q ≤ 5) (t : threshold Q ≤ lower h z)
    (r : 2 ≤ k) (l : k < Q) :
    LayerPrice.worst k ≤ s h ∧ 4*s h - 5 < 4*(s h-LayerPrice.worst k)*k := by
  have g : (threshold Q:ℝ) ≤ unit * s h := (Int.cast_le.mpr t).trans (StencilBounds.bounds v).1
  have i : 3 ≤ Q := by omega
  interval_cases Q <;> interval_cases k <;>
    norm_num [LayerPrice.worst,LayerPrice.H,sum_range_succ,threshold,unit] at g ⊢ <;>
    constructor <;> linarith only [g]

theorem ranked (v : Verified h z b) (p : 9 ≤ h) (m : 0 < Q) (l : Q ≤ 5) (f : A.n < h)
    (u : tail h z A = true) (a : many A Q = true) (d : Pays h (weights A))
    (t : check h z (earned A Q) = true) (r : threshold Q ≤ lower h z) : Test h := by
  have e : E h (s h) < total Q (weights A) (amounts A) :=
    lt_of_mul_lt_mul_left (by rw [StencilBudget.total_eq];exact below v (by omega) t)
      Stencil.positive.le
  have g (w : ℕ) (s₁ : w = h ∨ w = h+1) :
      RunCatalog.Cut w (s h) (ColumnCriterion.Cutoff h w) := by
    intro D _ q
    rw [ColumnCriterion.Cutoff,ite_eq_right (by omega : h ≠ 2)] at q
    by_contra b
    by_cases k : Q ≤ (columns D).card
    · exact e.not_ge ((MixedMany.bound s₁ m k (StencilBudget.scheme v f u a) d).trans q)
    obtain ⟨i,v₁,j,v₂,p₁⟩ := MixedEstimate.occupied b
    have c : 2 ≤ (columns D).card := by
      have n := card_le_card (show {i,j} ⊆ columns D from insert_subset v₁ (singleton_subset_iff.mpr v₂))
      rwa [card_pair p₁] at n
    obtain ⟨x,y⟩ := thin v l r c (by omega)
    exact ((strict p).trans (y.trans_le (LayerPrice.apply_bound (by omega) s₁ x
      (fun _ z => LayerPrice.basic z c)))).not_ge q
  exact ⟨g _ (.inl rfl),g _ (.inr rfl)⟩

end Dipolar.StencilCutoff
