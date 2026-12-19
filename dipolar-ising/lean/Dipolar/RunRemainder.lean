module

public import Dipolar.LengthSpacing

/-!
# A discrete boundary problem for the energy of a run

After subtraction of the bulk and line terms, the second difference of
the energy is exactly the inverse cube. Both boundary conditions are at
infinity. This gives rational bounds without Euler–Maclaurin remainders.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
open Dipolar.StaggeredSelection (cube)
open Finset
namespace Dipolar.RunRemainder

def R (n : ℕ) := 4 * (π^2 / 6 - ∑ k ∈ range n, tail k)
def constant (J : ℝ) := 4*J - 4*(π^2 / 6)

theorem exact_energy (w n : ℕ) (J : ℝ) :
    U w J n = constant J + n * line w + R n := by
  rw [U,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  unfold R constant
  ring

theorem truncate (n : ℕ) :
    ∑ k ∈ range n, tail k = (∑ k ∈ range n, 1 / (↑(k+1:ℕ):ℝ)^2) + n*tail n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,RunLength.delta,cube]
    push_cast
    field_simp
    ring

theorem vanishes : Tendsto R atTop (𝓝 0) := by
  have b : HasSum (fun k : ℕ => 1/(↑(k+1:ℕ):ℝ)^2) (π^2/6) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 1).mpr (by simpa using hasSum_zeta_two)
  have t : Tendsto (fun n : ℕ => (n:ℝ) * tail n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _)
        (le_trans (by unfold CubeBounds.lo; positivity) (CubeBounds.lower n))
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply (mul_le_mul_of_nonneg_left (CubeBounds.upper hn) (Nat.cast_nonneg _)).trans
    unfold CubeBounds.hi
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have e := ((tendsto_const_nhds (x := π^2/6)).sub (b.tendsto_sum_nat.add t)).const_mul 4
  simp only [add_zero,sub_self,mul_zero] at e
  exact e.congr fun n => by simp only [R,truncate]

theorem difference (n : ℕ) : R n - R (n+1) = 4 * tail n := by
  rw [R,R,sum_range_succ]
  ring

def curv (f : ℕ → ℝ) (n : ℕ) := f n - 2 * f (n+1) + f (n+2)

theorem source (n : ℕ) : curv R n = 4 / ((n:ℝ)+1)^3 := by
  unfold curv
  have t := difference (n+1)
  rw [RunLength.delta,cube,Nat.cast_add_one] at t
  linear_combination difference n - t

private lemma boundary {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 0))
    (h : ∀ n : ℕ, 0 < n → f (n+1) ≤ f n) {n : ℕ} (p : 0 < n) : 0 ≤ f n := by
  have m : Antitone (fun j : ℕ => f (j+n)) :=
    antitone_nat_of_succ_le fun j => by rw [Nat.add_right_comm];exact h _ (by omega)
  simpa only [Function.comp_def,zero_add] using m.le_of_tendsto
    (t.comp (tendsto_add_atTop_nat n)) 0

/-- Summing a second-difference inequality twice from infinity. -/
theorem compare {f g : ℕ → ℝ} (t : Tendsto f atTop (𝓝 0)) (u : Tendsto g atTop (𝓝 0))
    (h : ∀ n : ℕ, 0 < n → curv f n ≤ curv g n) {n : ℕ} (p : 0 < n) : f n ≤ g n := by
  let d (k : ℕ) := g k - f k
  have vd : Tendsto d atTop (𝓝 0) := by simpa [d] using u.sub t
  have dd : Tendsto (fun k => d k - d (k+1)) atTop (𝓝 0) := by
    simpa only [sub_zero,Function.comp_def] using vd.sub (vd.comp (tendsto_add_atTop_nat 1))
  refine sub_nonneg.mp (boundary vd (fun k hk => sub_nonneg.mp (boundary dd ?_ hk)) p)
  intro i hi
  have c := h i hi
  unfold curv at c
  dsimp [d]
  linarith

end Dipolar.RunRemainder
