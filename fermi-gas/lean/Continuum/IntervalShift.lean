module

public import Continuum.IntervalTransport

/-!
# The scalar spectrum of the weighted interval resolvent
-/

@[expose] public section
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped InnerProductSpace
open Continuum.Band (Window kernel data)
open Continuum.SignedDuality (spec weightOf)
open Continuum.ResolventPath (res)
open Continuum.RealResolvent (test)
namespace Continuum.IntervalShift

variable {z : ℝ}

theorem eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (s : PositiveTrace.Spectrum A)
    (p : PencilBound.Effect A) (h : -1 < z) (i : s.I) :
    res (z • A) (s.basis i) =
      (Complex.ofReal (1+z*s.level i))⁻¹ • s.basis i := by
  simpa only [one_smul,one_mul] using RadialLog.eigen s p h
    (show (1:ℝ) ∈ SquareFTC.unit by simp [SquareFTC.unit]) i

theorem level_formula {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (s : PositiveTrace.Spectrum A)
    (p : PencilBound.Effect A) (h : -1 < z) (i : s.I) :
    (s.level i : ℂ) * ⟪s.basis i, res (z • A) (s.basis i)⟫_ℂ =
      Complex.ofReal (test z (s.level i)) := by
  rw [eigen s p h i,inner_smul_right,inner_self_eq_norm_sq_to_K,
    s.basis.orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one,
    test,Complex.ofReal_div,div_eq_mul_inv]

theorem sample_formula (D Γ : Window ℝ) (h : -1 < z) :
    IntervalTransport.sample D D Γ z =
      Complex.ofReal (Band.trace D Γ (test z)) := by
  rw [SignedDuality.exchange D Γ (CutTrace.resolvent h)]
  let s := spec D Γ
  have t := TraceWeight.value s (res (z • kernel Γ D))
  change TraceWeight.pair s (res (z • kernel Γ D)) = _
  rw [← t.tsum_eq]
  change (∑' i : s.I, (s.level i : ℂ) *
      ⟪s.basis i,res (z • kernel Γ D) (s.basis i)⟫_ℂ) =
      Complex.ofReal (∑' i : s.I, test z (s.level i))
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  exact level_formula s (SignedDuality.effect D Γ) h i

theorem trace_difference (D Γ : Window ℝ) (h : -1 < z) :
    (1+z) • IntervalTransport.sample D D Γ z -
        IntervalTransport.sample D D Γ 0 =
      Complex.ofReal ((1+z)*Band.trace D Γ (test z) - Band.trace D Γ id) := by
  rw [sample_formula D Γ h,sample_formula D Γ (by norm_num : -1 < (0:ℝ))]
  have e : test 0 = id := by funext t; simp [test]
  rw [e, ← Complex.coe_smul,smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub]

theorem substitution (D Γ : Window ℝ) (h : -1 < z) :
    (1+z) • IntervalTransport.sample D D Γ z -
        IntervalTransport.sample D D Γ 0 =
      Complex.ofReal (Band.trace D Γ (fun t => (1+z)*(t/(1+z*t))-t)) := by
  rw [trace_difference D Γ h]
  congr 1
  let d := data D Γ
  have k := (CutTrace.resolvent h).sum d.level d.interval d.powers
  have m := (FermiSpectrum.trace d).summable
  unfold Band.trace RenyiTrace.total
  change (1+z)*(∑' i : d.I, test z (d.level i)) - (∑' i : d.I, d.level i) =
    ∑' i : d.I, ((1+z)*test z (d.level i)-d.level i)
  rw [Summable.tsum_sub (k.mul_left _) m,tsum_mul_left]

end Continuum.IntervalShift
