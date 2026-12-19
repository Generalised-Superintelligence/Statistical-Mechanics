module

public import Continuum.CountComparison

/-!
# Local spectral shift from a one-sided rank-one majorant
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
namespace Continuum.ShiftBudget

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι : Type*} {v : ι → H} {J : Set ℝ} {r : ℝ}

def tail (v : ι → H) (S : Finset ι) (i : ι) := if i ∈ S then 0 else v i

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem summable (p : Summable (mass v)) (S : Finset ι) :
    Summable (mass (tail v S)) := by
  apply p.of_nonneg_of_le (fun i => sq_nonneg _)
  intro i
  by_cases h : i ∈ S <;> simp [mass,tail,h]

theorem ignore (p : Summable (mass v)) (S : Finset ι) (x : H)
    (h : ∀ i : S, ⟪v i,x⟫_ℂ = 0) :
    quad (GramSeries.op v) x = quad (GramSeries.op (tail v S)) x := by
  apply (GramSeries.form p x).unique
  apply (GramSeries.form (summable p S) x).congr_fun
  intro i
  by_cases a : i ∈ S
  · simp [tail,a,show ⟪v i,x⟫_ℂ = 0 from h ⟨i,a⟩]
  · simp [tail,a]

theorem truncate (s : Spectrum A) (t : Spectrum B) (p : Summable (mass v))
    (m : ∀ x, quad A x - quad B x ≤ quad (GramSeries.op v) x)
    (S : Finset ι) (hJ : volume J ≠ ⊤) :
    (∫ y in J, max (count s.level y - count t.level y) 0) ≤
      volume.real J * S.card + ∑' i, mass (tail v S) i := by
  obtain ⟨u,e⟩ := PositiveTrace.add t (summable p S)
  have z (x : H) : quad (B+GramSeries.op (tail v S)) x =
      quad B x + quad (GramSeries.op (tail v S)) x := by
    simp only [quad,add_apply,inner_add_right,Complex.add_re]
  have k (x : H) (h : ∀ i : S, ⟪v i,x⟫_ℂ = 0) :
      quad A x ≤ quad (B + GramSeries.op (tail v S)) x := by
    rw [z,← ignore p S x h]
    linarith only [m x]
  have l (y : ℝ) : count t.level y ≤ count u.level y := by
    apply CountComparison.mono
    intro x
    rw [z]
    exact le_add_of_nonneg_right (GramSeries.positive (summable p S) x)
  have a := LevelCount.integrable s.finite s.positive
  have b := LevelCount.integrable t.finite t.positive
  have c := LevelCount.integrable u.finite u.positive
  have cb : Integrable (fun y => count u.level y - count t.level y) := c.sub b
  have g : IntegrableOn (fun _ => (S.card:ℝ)) J := integrableOn_const hJ
  calc
    _ ≤ ∫ y in J, (S.card:ℝ) + (count u.level y - count t.level y) := by
      apply integral_mono (a.sub b).pos_part.integrableOn (g.add cb.integrableOn)
      intro y
      have w := CountComparison.interlace s u (fun i : S => v i) k y
      rw [Fintype.card_coe] at w
      simp only [Pi.add_apply,Pi.sub_apply]
      exact max_le (by linarith only [w]) (add_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (l y)))
    _ ≤ volume.real J * S.card + ∫ y, count u.level y - count t.level y := by
      rw [integral_add g cb.integrableOn,setIntegral_const,smul_eq_mul]
      exact add_le_add le_rfl (setIntegral_le_integral cb
        (Eventually.of_forall fun y => sub_nonneg.mpr (l y)))
    _ = _ := by
      rw [integral_sub c b,LevelCount.integral u.finite u.positive,
        LevelCount.integral t.finite t.positive]
      change _ + (u.total - t.total) = _
      rw [e,add_sub_cancel_left]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem cap (p : Summable (mass v)) (a : 0 < r) :
    r * (above p a).card + (∑' i, mass (tail v (above p a)) i) =
      ∑' i, min r (mass v i) := by
  let S := above p a
  let f := (↑S : Set ι).indicator (fun _ => r)
  have h : HasSum f (r * S.card) := by
    have g : (∑ i ∈ S, f i) = r * S.card := by
      rw [Finset.sum_congr rfl (g := fun _ => r)
        (fun i h => indicator_of_mem (show i ∈ (↑S : Set ι) from h) _),Finset.sum_const,
        nsmul_eq_mul,mul_comm]
    rw [← g]
    exact hasSum_sum_of_ne_finset_zero (fun i j => indicator_of_notMem j _)
  change r * S.card + (∑' i, mass (tail v S) i) = _
  rw [← (h.add (summable p S).hasSum).tsum_eq]
  apply tsum_congr
  intro i
  by_cases k : i ∈ S
  · rw [min_eq_left ((LevelCount.mem _).mp k).le]
    simp [f,tail,k,mass]
  · have u : mass v i ≤ r := le_of_not_gt (mt (LevelCount.mem _).mpr k)
    rw [min_eq_right u]
    simp [f,tail,k,mass]

end Continuum.ShiftBudget
