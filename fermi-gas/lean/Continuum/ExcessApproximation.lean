module

public import Continuum.FibreMoment
public import Continuum.WeightedPolynomial

/-!
# Controlled polynomial approximation of the balanced Rényi observable
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.Band (Window Dom data finite)
open Continuum.ScaledMixed (scale)
open Continuum.SectionCoordinates (Plane split preserves)
open Continuum.Cylinder (product interval base)
open Continuum.RoundWindow (reference)
open Continuum.BallChord (band radius)
open Continuum.IntervalExcess (line)
open Continuum.UniversalExcess (scalar)
open Continuum.CountKernel (unitMass)
open Continuum.PowerEnvelope (moment)
open Continuum.TraceExcess (weight value)
open Continuum.VarianceResolvent (variance)
open Continuum.Renyi (entropy)
open Continuum.FibreMoment (mass)
namespace Continuum.ExcessApproximation

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {q ε C : ℝ} {P Q : Polynomial ℝ} {y : Plane n}

def balanced (α x : ℝ) := entropy α x - variance x * weight α

theorem regular (p : 0 < α) : ContinuousOn (entropy α) (Icc 0 1) := by
  unfold entropy
  by_cases e : α = 1
  · simp only [e,ite_true]
    exact (Real.continuous_mul_log.neg.sub
      (Real.continuous_mul_log.comp ((continuous_const (y:=(1:ℝ))).sub continuous_id))).continuousOn
  simp only [ite_eq_right e]
  refine (ContinuousOn.log ?_ ?_).div_const _
  · exact ((continuous_id.rpow_const (fun _ => Or.inr p.le)).add
      (((continuous_const (y:=(1:ℝ))).sub continuous_id).rpow_const fun _ => Or.inr p.le)).continuousOn
  intro x h
  rcases h.1.eq_or_lt with k|k
  · simp [← k,Real.zero_rpow p.ne']
  exact (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos k _)
    (Real.rpow_nonneg (sub_nonneg.mpr h.2) _)).ne'

theorem approximate (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial ℝ,
      ∀ x ∈ Icc (0:ℝ) 1, |balanced α x - x * P.eval x| ≤ ε * x^q := by
  obtain ⟨u,C,t,k,h⟩ := Renyi.admissible p
  let q := min u 1/2
  have m : q ∈ Ioo (0:ℝ) 1 :=
    ⟨half_pos (lt_min t zero_lt_one),by unfold q; linarith [min_le_right u 1]⟩
  have d : q < u := by unfold q;linarith [min_le_left u 1]
  have z (x : ℝ) (l : x ∈ Icc (0:ℝ) 1) : |entropy α x| ≤ C*x^u :=
    (abs_of_nonneg (h x l).1).le.trans (h x l).2
  refine ⟨q,m,fun ε e => ?_⟩
  obtain ⟨P,a⟩ := WeightedPolynomial.approximate m d k (regular p) z e
  refine ⟨P - (1-Polynomial.X) * Polynomial.C (weight α),fun x w => ?_⟩
  rw [balanced,variance,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C]
  convert a x w using 2
  ring

variable (D Γ : Window E)

theorem series (p : 0 < α) :
    HasSum (fun j => balanced α ((data D Γ).level j)) (value α D Γ) := by
  have h := (RenyiTrace.bounds (data D Γ) (Renyi.admissible p)).2.hasSum
  have k : Summable (fun j => variance ((data D Γ).level j)) :=
    (FermiSpectrum.count (data D Γ) D.measurable Γ.measurable).summable
  exact h.sub (k.hasSum.mul_right (weight α))

theorem moment_series (m : ℕ) :
    Summable (fun j => (data D Γ).level j ^ (m+1)) := by
  simpa only [Real.rpow_natCast] using
    (data D Γ).powers (↑(m+1:ℕ)) (by positivity)

theorem polynomial (P : Polynomial ℝ) :
    Summable (fun j => (data D Γ).level j * P.eval ((data D Γ).level j)) := by
  induction P using Polynomial.induction_on' with
  | add P Q u v =>
    simp only [Polynomial.eval_add,mul_add]
    exact u.add v
  | monomial m a =>
    apply ((moment_series D Γ m).mul_left a).congr
    intro i
    rw [Polynomial.eval_monomial,pow_succ]
    ring

def evaluate (P : Polynomial ℝ) := Band.trace D Γ (fun x => x*P.eval x)

theorem comparison (p : 0 < α) (u : 0 < q)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |balanced α x - x*P.eval x| ≤ ε*x^q) :
    ‖value α D Γ - evaluate D Γ P‖ ≤ ε * moment D Γ q := by
  refine ((series D Γ p).sub (polynomial D Γ P).hasSum).norm_le_of_bounded
    (((data D Γ).powers q u).hasSum.mul_left ε) (fun j => ?_)
  rw [Real.norm_eq_abs]
  exact h _ ((data D Γ).interval j)

theorem add (P Q : Polynomial ℝ) :
    evaluate D Γ (P+Q) = evaluate D Γ P + evaluate D Γ Q := by
  unfold evaluate Band.trace RenyiTrace.total
  simp only [Polynomial.eval_add,mul_add]
  exact Summable.tsum_add (polynomial D Γ P) (polynomial D Γ Q)

theorem term (m : ℕ) (a : ℝ) :
    evaluate D Γ (Polynomial.monomial m a) = a * Band.trace D Γ (fun x => x^(m+1)) := by
  unfold evaluate Band.trace RenyiTrace.total
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp only
  rw [Polynomial.eval_monomial,pow_succ]
  ring

end Continuum.ExcessApproximation
