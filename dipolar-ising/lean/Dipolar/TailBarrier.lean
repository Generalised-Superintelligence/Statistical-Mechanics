module

public import Dipolar.RunRemainder

/-!
# Explicit two-sided bounds for the run remainder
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
open Dipolar.RunRemainder
namespace Dipolar.TailBarrier

def lower (n : ℕ) := 2/(n:ℝ) - 1/(3*(n:ℝ)^3)
def upper (n : ℕ) := lower n + 1/(5*(n:ℝ)^5)

variable {n : ℕ}

private lemma limits : Tendsto lower atTop (𝓝 0) ∧ Tendsto upper atTop (𝓝 0) := by
  have t (k : ℕ) (hk : k ≠ 0) (b : ℝ) :
      Tendsto (fun n : ℕ => b / (n:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)
  have l : Tendsto lower atTop (𝓝 0) := by
    simpa only [sub_zero,div_div,pow_one] using!
      (t 1 one_ne_zero 2).sub (t 3 (by decide) (1/3))
  exact ⟨l, by simpa only [zero_add,div_div] using! l.add (t 5 (by decide) (1/5))⟩

private lemma below (n : ℕ) (p : 0 < n) : curv lower n ≤ curv R n := by
  rw [source,curv]
  unfold lower
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
private lemma above (n : ℕ) (p : 0 < n) : curv R n ≤ curv upper n := by
  rw [source,curv]
  unfold upper lower
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem sandwich (p : 0 < n) :
    0 ≤ R n - (2/(n:ℝ) - 1/(3*(n:ℝ)^3)) ∧
    R n - (2/(n:ℝ) - 1/(3*(n:ℝ)^3)) ≤ 1/(5*(n:ℝ)^5) := by
  refine ⟨sub_nonneg.mpr (compare limits.1 vanishes below p),?_⟩
  have e := compare vanishes limits.2 above p
  unfold upper lower at e
  linarith only [e]

theorem rough (p : 0 < n) :
    1/(n:ℝ) ≤ R n ∧ |R n - 2/(n:ℝ)| ≤ 1/(n:ℝ)^3 := by
  obtain ⟨l,h⟩ := sandwich p
  have m : (1:ℝ) ≤ n := by exact_mod_cast p
  have a : 1/(5*(n:ℝ)^5) ≤ 1/(3*(n:ℝ)^3) := by
    gcongr <;> norm_num
  have b : 1/(3*(n:ℝ)^3) ≤ 1/(n:ℝ)^3 := by gcongr; nlinarith [pow_pos (by positivity : (0:ℝ)<n) 3]
  have c : 1/(n:ℝ)^3 ≤ 1/(n:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    simpa using pow_le_pow_right₀ m (by decide : 1 ≤ 3)
  rw [abs_le]
  have d : 2/(n:ℝ) = 2 * (1/n) := by ring
  constructor
  · linarith
  constructor <;> linarith

end Dipolar.TailBarrier
