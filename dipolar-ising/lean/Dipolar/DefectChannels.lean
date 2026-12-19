module

public import Dipolar.FilterSwap
public import Dipolar.PeriodPath

/-!
# Two types of local readings supported on the bad sites

The first is the spin mean over a period stencil. The second is
disagreement, with sign, across one period. Both vanish on a perfect
periodic background. The energy formulas count even isolated changes
against the infinite exterior.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FiniteFilter Dipolar.FilteredPairs Dipolar.PeriodPath

namespace Dipolar.DefectChannels

def zero (S : Finset Site) (n : ℕ) (y : Config) (i : Site) :=
  mean S y i = 0 ∧ ∀ u, Move n u → step u y i = 0

def clean (S : Finset Site) (n : ℕ) (x : Config) := ∀ i, zero S n x i

def supported (S : Finset Site) (n : ℕ) (D : Finset Site) (y : Config) :=
  ∀ i ∉ D, zero S n y i

def mass (S D : Finset Site) (y : Config) (a : Site) :=
  ∑ i ∈ D, mean S y i * mean S y (a+i)

def jumps (D : Finset Site) (y : Config) (r : PeriodPath.Pair) :=
  ∑ i ∈ D, step (-r.first) y i * step r.next y (r.offset+i)

variable {n : ℕ} {S F D : Finset Site} {x y : Config}

def residual (p : 0 < n) (D : Finset Site) (y : Config) (a : Site) :=
  ((tail p a).map (jumps D y)).sum

theorem first (s : clean S n x) (h : supported S n D y) (a : Site) (v : Agrees F x y) :
    average S (loss F x y) a = mass S D y a := by
  have z := FilteredPairs.box v S a
  simp only [(s _).1,zero_mul,sub_zero] at z
  exact z.unique (hasSum_sum_of_ne_finset_zero (s := D)
    fun i hi => by rw [(h i hi).1,zero_mul])

theorem second (s : clean S n x) (h : supported S n D y)
    (p : 0 < n) (a : Site) (v : Agrees F x y) :
    loss F x y a = core p (loss F x y) a + residual p D y a := by
  have r : (tail p a).map (sample (loss F x y)) = (tail p a).map (jumps D y) := by
    refine List.map_congr_left fun z hz => ?_
    have e := opposite (estimate p a z hz).1
    have w := delta v z.offset z.first z.next
    simp only [(s _).2 _ e,zero_mul,sub_zero] at w
    exact w.unique (hasSum_sum_of_ne_finset_zero (s := D) fun i hi =>
      by rw [(h i hi).2 _ e,zero_mul])
  have z := PeriodPath.exact p (loss F x y) a
  rw [r] at z
  exact z

theorem mass_bound (S D : Finset Site) (y : Config) (a : Site) :
    |mass S D y a| ≤ D.card := by
  apply (abs_sum_le_sum_abs ..).trans
  have h (i : Site) : |mean S y i * mean S y (a+i)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (mean_bound ..) (mean_bound ..) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := D) fun i _ => h i

theorem jumps_bound (D : Finset Site) (y : Config) (r : PeriodPath.Pair) :
    |jumps D y r| ≤ (D.card:ℝ)*4 := by
  apply (abs_sum_le_sum_abs ..).trans
  have h (i : Site) : |step (-r.first) y i * step r.next y (r.offset+i)| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (step_bound ..) (step_bound ..) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := D) fun i _ => h i

theorem residual_bound (p : 0 < n) (D : Finset Site) (y : Config) (a : Site) :
    |residual p D y a| ≤ LatticeDecay.scale a ^ 2 * (D.card * 4) := by
  have h (L : List PeriodPath.Pair) :
      |(L.map (jumps D y)).sum| ≤ (L.length:ℝ) * (D.card * 4) := by
    induction L with
    | nil => simp
    | cons r l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le ..).trans ((add_le_add (jumps_bound ..) ih).trans (le_of_eq (by ring)))
  apply (h (tail p a)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have v : (↑(tail p a).length : ℝ) ≤ (LatticeDecay.size a : ℝ)^2 := by exact_mod_cast short p a
  exact v.trans (pow_le_pow_left₀ (by positivity) (by unfold LatticeDecay.scale; linarith) _)

end Dipolar.DefectChannels
