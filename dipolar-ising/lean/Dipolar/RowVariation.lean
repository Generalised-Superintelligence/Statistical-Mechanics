module

public import Dipolar.LocalPenalty

/-!
# Variation of a nonzero integer row with zero sum

A segment joins opposite signs. Its complement has the opposite
increment because the endpoints agree. Each part contributes at
least two to the sum of squared increments.
-/

@[expose] public section
noncomputable section
open Finset
namespace Dipolar.RowVariation

def integral (f : ℤ → ℝ) := ∀ i : ℤ, ∃ n : ℤ, f i = n

def slope (f : ℤ → ℝ) (i : ℤ) := f (i+1) - f i

variable {l r i j : ℤ} {f : ℤ → ℝ} {B : Finset ℤ}

theorem telescope (v : l ≤ r) (f : ℤ → ℝ) :
    ∑ i ∈ Ico l r, slope f i = f r - f l := by
  rw [Int.Ico_eq_finset_map,sum_map]
  let g (i : ℕ) := f (l+i)
  have q : l+((r-l).toNat:ℤ) = r := by omega
  simpa only [slope,g,Function.Embedding.trans_apply,Nat.castEmbedding_apply,addLeftEmbedding_apply,
    Nat.cast_succ,← add_assoc,Nat.cast_zero,add_zero,q] using sum_range_sub g (r-l).toNat

theorem integer (v : integral f) : integral (slope f) := by
  intro i
  obtain ⟨n,e⟩ := v (i+1)
  obtain ⟨m,b⟩ := v i
  exact ⟨n-m,by rw [slope,e,b,Int.cast_sub]⟩

theorem norm {a : ℝ} (v : ∃ n : ℤ, a = n) : |a| ≤ a^2 := by
  obtain ⟨n,rfl⟩ := v
  have h : |n| ≤ n^2 := by
    rcases le_or_gt 0 n with w|w
    · rw [abs_of_nonneg w]; nlinarith
    · rw [abs_of_neg w]; nlinarith
  exact_mod_cast h

theorem unit {a : ℝ} (v : ∃ n : ℤ, a = n) (w : a ≠ 0) : 1 ≤ a^2 := by
  have b := norm v
  have e := (abs_pos.mpr w)
  nlinarith only [e,b,sq_abs a]

theorem both (z : ∑ i ∈ B, f i = 0) (e : ∃ i ∈ B, f i ≠ 0) :
    (∃ i ∈ B, 0 < f i) ∧ ∃ i ∈ B, f i < 0 := by
  obtain ⟨i,m,v⟩ := e
  constructor
  · by_contra! a
    exact (sum_neg' a ⟨i,m,(a i m).lt_of_ne v⟩).ne z
  · by_contra! a
    exact (sum_pos' a ⟨i,m,(a i m).lt_of_ne v.symm⟩).ne' z

theorem distance (p : integral f) (m : 0 < f i) (n : f j < 0) :
    2 ≤ |f i - f j| := by
  obtain ⟨x,r⟩ := p i
  obtain ⟨y,s⟩ := p j
  have h : 0 < x := by exact_mod_cast (r ▸ m : 0 < (x:ℝ))
  have u : y < 0 := by exact_mod_cast (s ▸ n : (y:ℝ) < 0)
  rw [r,s]
  exact_mod_cast (show (2:ℤ) ≤ |x-y| from le_trans (by omega) (le_abs_self _))

theorem segment (a : i ∈ Ico l r) (b : j ∈ Ico l r) (c : i ≤ j)
    (e : 2 ≤ |f j - f i|) (w : f l = f r) (p : integral f) :
    4 ≤ ∑ t ∈ Ico l r, slope f t ^ 2 := by
  have h : Ico i j ⊆ Ico l r := by
    intro t v
    rw [mem_Ico] at v a b ⊢
    omega
  have m (A : Finset ℤ) : |∑ t ∈ A, slope f t| ≤ ∑ t ∈ A, slope f t ^ 2 :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => norm (integer p t))
  have z := sum_sdiff h (f := slope f)
  rw [telescope c,telescope ((mem_Ico.mp a).1.trans (mem_Ico.mp a).2.le)] at z
  have y : ∑ t ∈ (Ico l r \ Ico i j), slope f t = -(f j - f i) := by linarith only [z,w]
  have u := m (Ico l r \ Ico i j)
  have v := m (Ico i j)
  rw [y,abs_neg] at u
  rw [telescope c] at v
  rw [← sum_sdiff h]
  linarith only [u,v,e]

theorem lower (z : ∑ i ∈ Ico l r, f i = 0) (e : ∃ i ∈ Ico l r, f i ≠ 0)
    (w : f l = f r) (p : integral f) : 4 ≤ ∑ t ∈ Ico l r, slope f t ^ 2 := by
  obtain ⟨⟨i,a,m⟩,⟨j,b,n⟩⟩ := both z e
  have d := distance p m n
  rcases le_total j i with c|c
  · exact segment b a c d w p
  · rw [abs_sub_comm] at d
    exact segment a b c d w p

end Dipolar.RowVariation
