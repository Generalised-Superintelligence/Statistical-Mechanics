module

public import Continuum.TraceTests

/-!
# Normalized spectral shifts from rank-one Fourier expansions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
open Continuum.LevelCount (mark count)
open Continuum.SpectrumCount (domain density Light)
open Continuum.SpectrumTrace (Test)
open Continuum.PositiveTrace (Spectrum)
open Continuum.RankExpansion (Resolves)
open ContinuousLinearMap InnerProductSpace
namespace Continuum.RankShift

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι : Type*} {w : ι → ℝ} {x y : ι → H} {q : ℝ}

def signal (s : Spectrum A) (t : Spectrum B) (c : ℝ) (u : ℝ) : ℂ :=
  c * (density s.level u - density t.level u)

def difference (s : Spectrum A) (t : Spectrum B) (c : ℝ) (f : ℝ → ℝ) :=
  c*((∑' i, f (s.level i)) - (∑' i, f (t.level i)))

variable (s : Spectrum A) (t : Spectrum B) (c : ℝ)

omit [CompleteSpace H] in
theorem finite : Integrable (signal s t c) domain :=
  ((SpectrumCount.density_finite s.finite s.positive).sub'
    (SpectrumCount.density_finite t.finite t.positive)).const_mul _

theorem interval (d : Resolves (A-B) w x y) (a : 0 < q) (b : q ≤ 1)
    (h : Summable fun i => w i^q) (l : ℝ) {r : ℝ} (k : 0 < r) :
    (∫ u in Icc l (l+r), ‖signal s t c u‖ ∂domain) ≤
      (|c| * (2*∑' i, w i^q)) * r^(1-q) := by
  let J := Icc l (l+r) ∩ Ioo (0:ℝ) 1
  have z : volume J < ⊤ := (measure_mono inter_subset_left).trans_lt (by simp)
  have n : volume.real J ≤ r := by
    refine (measureReal_mono (show J ⊆ Icc l (l+r) from inter_subset_left) (by simp)).trans ?_
    rw [Real.volume_real_Icc,add_sub_cancel_left,max_eq_left k.le]
  simp only [signal,norm_mul,Complex.norm_real,Real.norm_eq_abs,density,
    ← Complex.ofReal_sub,integral_const_mul,domain,Measure.restrict_restrict measurableSet_Icc]
  rw [mul_assoc,mul_comm (2*_)]
  exact mul_le_mul_of_nonneg_left (RankExpansion.shift d s t z.ne n k a b h) (abs_nonneg _)

theorem tails (d : Resolves (A-B) w x y) (a : 0 < q) (b : q ≤ 1)
    (h : Summable fun i => w i^q) {M : ℝ} (v : |c| * (2*∑' i, w i^q) ≤ M) :
    Tails domain (signal s t c) q M := by
  have e (l : ℝ) {r : ℝ} (k : 0 < r) :=
    (interval s t c d a b h l k).trans (mul_le_mul_of_nonneg_right v (by positivity))
  refine ⟨ae_restrict_mem measurableSet_Ioo,measurable_const.mul
    ((SpectrumCount.density_measurable s.finite).sub
      (SpectrumCount.density_measurable t.finite)),finite s t c,?_,?_⟩
  · intro r k
    simpa only [zero_add] using e 0 k.1
  intro r k
  simpa only [sub_add_cancel] using e (1-r) k.1

structure Admissible {A : H →L[ℂ] H} (s : Spectrum A) : Prop where
  upper : ∀ i, s.level i ≤ 1
  light : Light s.level

omit [CompleteSpace H]

theorem levels (u : Admissible s) (i : s.I) : s.level i ∈ Icc (0:ℝ) 1 :=
  ⟨s.positive i,u.upper i⟩

theorem formula (u : Admissible s) (v : Admissible t)
    {f : ℝ → ℝ} (p : Test f)
    (h : SpectrumTrace.Finite s.level f) (j : SpectrumTrace.Finite t.level f) :
    Integrable (fun y => Complex.ofReal (deriv f y)*signal s t c y) domain ∧
    coefficient domain (signal s t c) f = Complex.ofReal (difference s t c f) := by
  have eq (y : ℝ) : Complex.ofReal (deriv f y)*signal s t c y =
      c*(Complex.ofReal (deriv f y)*density s.level y -
        Complex.ofReal (deriv f y)*density t.level y) := by
    rw [signal,mul_left_comm,mul_sub]
  unfold SpectrumTrace.Finite at h j
  constructor
  · simp_rw [eq]
    exact (h.sub' j).const_mul _
  rw [difference,Complex.ofReal_mul,Complex.ofReal_sub,
    ← SpectrumTrace.evaluate s.finite (levels s u) p h,
    ← SpectrumTrace.evaluate t.finite (levels t v) p j]
  simp_rw [coefficient,eq,integral_const_mul,integral_sub h j]

theorem ordinary (u : Admissible s) :
    Tails domain (density s.level) 1 (∑' i, s.level i) :=
  TraceTests.ordinary s.finite (levels s u)

theorem resolvent (u : Admissible s) (v : Admissible t) {z : ℝ} (a : -1 < z) :
    Integrable (fun y => Complex.ofReal (deriv (test z) y)*signal s t c y) domain ∧
    coefficient domain (signal s t c) (test z) = Complex.ofReal (difference s t c (test z)) :=
  formula s t c u v (TraceTests.resolvent a) (LogResolvent.test_finite (ordinary s u) a)
    (LogResolvent.test_finite (ordinary t v) a)

theorem logarithm (u : Admissible s) (v : Admissible t) {z : ℝ} (a : -1 < z) :
    Integrable (fun y => Complex.ofReal (deriv (ell z) y)*signal s t c y) domain ∧
    coefficient domain (signal s t c) (ell z) = Complex.ofReal (difference s t c (ell z)) :=
  formula s t c u v (TraceTests.logarithm a) (LogResolvent.log_finite (ordinary s u) a)
    (LogResolvent.log_finite (ordinary t v) a)

theorem entropy (u : Admissible s) (v : Admissible t) {α : ℝ} (a : 0 < α) :
    Integrable (fun y => Complex.ofReal (deriv (Renyi.entropy α) y)*signal s t c y) domain ∧
    coefficient domain (signal s t c) (Renyi.entropy α) =
      Complex.ofReal (difference s t c (Renyi.entropy α)) :=
  formula s t c u v (TraceTests.entropy a)
    (SpectrumCount.derivative s.finite s.positive u.light a)
    (SpectrumCount.derivative t.finite t.positive v.light a)

universe v
/-- The constants are independent of the Hilbert space, the spectra and the
number of terms in the expansion. In a boundary scaling, c is the reciprocal
of the area. -/
theorem reduction {α : ℝ} (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ (k m A₀ M : ℝ), 0 < k → 0 ≤ m → 0 ≤ A₀ → 0 ≤ M →
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {L N : E →L[ℂ] E} (a : Spectrum L) (b : Spectrum N) {ι : Type v}
        {w : ι → ℝ} {x y : ι → E} {c r : ℝ}, 1 ≤ r →
        Admissible a → Admissible b → Resolves (L-N) w x y →
        (Summable fun i => w i^q) →
        |c| * (2*∑' i, w i^q) ≤ M*Real.log (2+r) →
        ((∀ z : ℝ, -1 < z → |difference a b c (test z)| ≤ A₀*r^(-k)*price z^m) ∨
         (∀ z : ℝ, -1 < z → |difference a b c (ell z)| ≤ A₀*r^(-k)*price z^m)) →
        |difference a b c (Renyi.entropy α)| ≤ K*r^(-η) := by
  obtain ⟨q,h,d⟩ := LogAllowance.reduction p
  refine ⟨q,h,?_⟩
  intro k m A₀ M j l e g
  obtain ⟨η,K,r',v',z⟩ := d k m A₀ M j l e g
  refine ⟨η,K,r',v',?_⟩
  intro E _ _ _ L N a b ι w x y c r t u v w' n f o
  have y' := z t (tails a b c w' h.1 h.2.le n f)
  have eq := (entropy a b c u v p).2
  rw [← Real.norm_eq_abs,← Complex.norm_real,← eq]
  refine (y' ?_).2
  rcases o with o|o
  · left
    intro r h
    rw [(resolvent a b c u v h).2,Complex.norm_real,Real.norm_eq_abs]
    exact o _ h
  right
  intro r h
  rw [(logarithm a b c u v h).2,Complex.norm_real,Real.norm_eq_abs]
  exact o _ h

end Continuum.RankShift
