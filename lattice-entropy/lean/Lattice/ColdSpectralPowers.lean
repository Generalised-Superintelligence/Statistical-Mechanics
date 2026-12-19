module

public import Lattice.LatticeFourier
public import Continuum.CutTrace
public import Continuum.WeightExpansion

@[expose] public section

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open ContinuousLinearMap InnerProductSpace Set MeasureTheory
open Continuum.CutTrace (Represents Profile)
open Continuum.PositiveTrace (Spectrum)

namespace Lattice.ColdSpectral

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H} {S : (ℝ → ℝ) → ℝ}

/-- Every positive integral power is an admissible spectral test. -/
theorem power_profile {k : ℕ} (hk : 0 < k) :
    Profile.{u} (fun x => x^k) := by
  refine ⟨zero_pow hk.ne',?_⟩
  intro ι e he light
  simpa only [Real.rpow_natCast] using light (k:ℝ) (by exact_mod_cast hk)

omit [CompleteSpace H] in
theorem eigen_power (s : Spectrum B) (k : ℕ) (i : s.I) :
    (B^k) (s.basis i) = ((s.level i:ℂ)^k) • s.basis i := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,s.eigen,map_smul,ih,smul_smul,mul_comm,pow_succ]

/-- A represented contraction has absolutely summable basis diagonal
moments, with the same value on every Hilbert basis. -/
theorem power_hasSum (h : Represents B S) (k : ℕ) (hk : 0 < k)
    {J : Type v} (b : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪b j,(B^k) (b j)⟫_ℂ) (S (fun x => x^k) : ℂ) := by
  obtain ⟨s,a,hs⟩ := h
  have sum : Summable (fun i => s.level i^k) :=
    (power_profile.{u} hk).sum s.level (Continuum.RankShift.levels s a) a.light
  have eq : B^k = Continuum.DiagonalTrace.series s.basis (fun i => s.level i^k) := by
    apply ContinuousLinearMap.ext
    intro x
    refine ((s.basis.hasSum_repr x).mapL (B^k)).unique ?_
    refine (Continuum.DiagonalTrace.action s.basis sum x).congr_fun fun i => ?_
    rw [s.basis.repr_apply_apply,map_smul,eigen_power,smul_comm,Complex.ofReal_pow]
  rw [eq,← hs _ (power_profile hk)]
  exact Continuum.DiagonalTrace.trace s.basis sum (fun i => pow_nonneg (s.positive i) _) b

theorem power_summable (h : Represents B S) (k : ℕ) (hk : 0 < k)
    {J : Type v} (b : HilbertBasis J ℂ H) :
    Summable (fun j => ⟪b j,(B^k) (b j)⟫_ℂ) :=
  (power_hasSum h k hk b).summable

theorem power_trace (h : Represents B S) (k : ℕ) (hk : 0 < k)
    {J : Type v} (b : HilbertBasis J ℂ H) :
    (∑' j, ⟪b j,(B^k) (b j)⟫_ℂ) = (S (fun x => x^k) : ℂ) :=
  (power_hasSum h k hk b).tsum_eq

/-- An operator has a bounded trace weight if its two-sided products
can all be evaluated by cyclic basis-diagonal sums. -/
def TraceClass (A : H →L[ℂ] H) : Prop :=
  ∃ F : (H →L[ℂ] H) →L[ℂ] ℂ, Continuum.TraceWeight.Represents A F

theorem traceClass_of_represents (h : Represents B S) : TraceClass B := by
  obtain ⟨s,_,_⟩ := h
  exact ⟨Continuum.TraceWeight.pair s,Continuum.WeightExpansion.represents s⟩

omit [CompleteSpace H] in
/-- Projection compression commutes with taking any strictly positive
power of a one-sided product. -/
theorem compress_power {A P : H →L[ℂ] H} (hp : P*P = P) (k : ℕ) (hk : 0 < k) :
    (P*A)^k * P = (P*A*P)^k := by
  cases k with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (P*A) (n+1),pow_succ (P*A*P) (n+1)]
      calc
        (P*A)^(n+1)*(P*A)*P = ((P*A)^(n+1)*P)*(P*A*P) := by
          simp only [mul_assoc]
          rw [← mul_assoc P P (A*P),hp]
        _ = (P*A*P)^(n+1)*(P*A*P) := by rw [ih (by omega)]

/-- With a trace class A, cyclic trace identifies every positive power
of PA with the corresponding power of PAP. -/
theorem compressed_hasSum {A P : H →L[ℂ] H} (hp : P*P = P)
    (hA : TraceClass A) (hB : Represents (P*A*P) S) (k : ℕ) (hk : 0 < k)
    {J : Type u} (b : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪b j,((P*A)^k) (b j)⟫_ℂ) (S (fun x => x^k) : ℂ) := by
  obtain ⟨F,hF⟩ := hA
  cases k with
  | zero => omega
  | succ n =>
    let R := (P*A)^n
    have hleft := hF b P R
    have hboth := hF b P (R*P)
    have hpower : (P*A)^(n+1) = P*A*R := by rw [pow_succ']
    have hc : (P*A*P)^(n+1) = P*A*(R*P) := by
      rw [← compress_power hp (n+1) (Nat.succ_pos n),hpower,mul_assoc]
    have a := power_hasSum hB (n+1) (Nat.succ_pos n) b
    have hsum : HasSum (fun j => ⟪b j,((P*A*P)^(n+1)) (b j)⟫_ℂ) (F (R*P)) := by
      rw [mul_assoc,hp] at hboth
      simpa only [hc,mul_apply_eq_comp] using hboth
    have value := hsum.unique a
    rw [← value,hpower]
    simpa only [mul_apply_eq_comp] using hleft

omit [CompleteSpace H] in
theorem left_projection_power {A P : H →L[ℂ] H} (hp : P*P = P) (n : ℕ) (hn : 0 < n) :
    P*(P*A)^n = (P*A)^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ',← mul_assoc,← mul_assoc,hp]

/-- A trace class hypothesis on A itself is unnecessary for powers
of order at least two. Its compressed operator then supplies the
trace class factor. -/
theorem compressed_higher_hasSum {A P : H →L[ℂ] H} (hp : P*P = P)
    (hB : Represents (P*A*P) S) (k : ℕ) (hk : 2 ≤ k)
    {J : Type u} (b : HilbertBasis J ℂ H) :
    HasSum (fun j => ⟪b j,((P*A)^k) (b j)⟫_ℂ) (S (fun x => x^k) : ℂ) := by
  obtain ⟨F,hF⟩ := traceClass_of_represents hB
  cases k with
  | zero => omega
  | succ n =>
    let R := (P*A)^n
    have hpow : (P*A)^(n+1) = (P*A*P)*R := by
      rw [pow_succ']
      change (P*A)*R = (P*A*P)*R
      rw [mul_assoc (P*A) P R,show P*R = R from left_projection_power hp n (by omega)]
    have hc : (P*A*P)^(n+1) = (P*A*P)*(R*P) := by
      rw [← compress_power hp (n+1) (Nat.succ_pos n),hpow,mul_assoc]
    have hPB : P*(P*A*P) = P*A*P := by
      rw [← mul_assoc,← mul_assoc,hp]
    have hmid := hF b P R
    have hboth := hF b 1 (R*P)
    have hsum2 : HasSum (fun j => ⟪b j,((P*A)^(n+1)) (b j)⟫_ℂ) (F (R*P)) := by
      rw [hpow]
      have hmid' : HasSum (fun j => ⟪b j,(P*(P*A*P)*R) (b j)⟫_ℂ) (F (R*P)) := hmid
      rwa [hPB] at hmid'
    have hsum3 : HasSum (fun j => ⟪b j,((P*A*P)^(n+1)) (b j)⟫_ℂ) (F (R*P)) := by
      rw [hc]
      rw [mul_one] at hboth
      exact hboth
    rw [← (hsum3.unique (power_hasSum hB (n+1) (Nat.succ_pos n) b))]
    exact hsum2

#print axioms power_hasSum
#print axioms compressed_hasSum
#print axioms compressed_higher_hasSum

end Lattice.ColdSpectral
