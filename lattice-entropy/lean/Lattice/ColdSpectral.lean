module

public import Lattice.ColdSpectralPowers
public import Lattice.ColdTelescope
public import Lattice.ColdPolynomial
public import Lattice.ColdCumulant

@[expose] public section

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate Polynomial
open ContinuousLinearMap InnerProductSpace Set MeasureTheory Polynomial
open Lattice.Symbol
open Lattice.LatticeFourier (Torus basis multiplier multiplier_projection)
open Lattice.ColdTelescope
open Continuum.CutTrace (Represents Profile)
open Continuum.BlockRotation (partitions)
open Lattice.ColdCumulant (coefficient)

namespace Lattice.ColdSpectral

variable {d : Type*} [Fintype d]
variable {ι : Type*} [DecidableEq ι]
variable {B A P : Torus d →L[ℂ] Torus d}
variable {S : (ℝ → ℝ) → ℝ}

theorem power_finite_trace (h : Represents B S) (k : ℕ) (hk : 0 < k) :
    ColdTelescope.Finite (B^k) ∧ tr (B^k) = (S (fun x => x^k) : ℂ) := by
  have hs := power_hasSum h k hk (basis d)
  exact ⟨finite_of_hasSum hs,tr_of_hasSum hs⟩

omit [DecidableEq ι] in
theorem word_constant (l : List ι) :
    word (fun _ : ι => P) A l = (P*A)^l.length := by
  simp only [word,List.map_const',List.prod_replicate]

omit [DecidableEq ι] in
/-- All words containing a trace class operator have summable diagonals,
even for arbitrary bounded multipliers. -/
theorem word_finite (hA : TraceClass A) (M : ι → Torus d →L[ℂ] Torus d)
    (l : List ι) (hl : 0 < l.length) : ColdTelescope.Finite (word M A l) := by
  obtain ⟨F,hF⟩ := hA
  cases l with
  | nil => simp at hl
  | cons i l =>
    rw [word_cons]
    exact finite_of_hasSum (hF (basis d) (M i) (word M A l))

omit [DecidableEq ι] in
/-- The nonempty word of a fixed projection has the same trace as
the compressed spectral moment. -/
theorem word_finite_trace (hp : P*P = P) (hA : TraceClass A)
    (hB : Represents (P*A*P) S) (l : List ι) (hl : 0 < l.length) :
    ColdTelescope.Finite (word (fun _ : ι => P) A l) ∧
    tr (word (fun _ : ι => P) A l) = (S (fun x => x^l.length) : ℂ) := by
  rw [word_constant]
  have hs := compressed_hasSum hp hA hB l.length hl (basis d)
  exact ⟨finite_of_hasSum hs,tr_of_hasSum hs⟩

omit [DecidableEq ι] in
theorem word_higher_finite_trace (hp : P*P = P)
    (hB : Represents (P*A*P) S) (l : List ι) (hl : 2 ≤ l.length) :
    ColdTelescope.Finite (word (fun _ : ι => P) A l) ∧
    tr (word (fun _ : ι => P) A l) = (S (fun x => x^l.length) : ℂ) := by
  rw [word_constant]
  have hs := compressed_higher_hasSum hp hB l.length hl (basis d)
  exact ⟨finite_of_hasSum hs,tr_of_hasSum hs⟩

omit [DecidableEq ι] in
/-- The filled torus multiplier is an idempotent projection, so the
spectral moment identification applies to its constant words. -/
theorem sea_word_finite_trace {E : Set (UnitAddTorus d)} (m : MeasurableSet E)
    (hA : TraceClass A)
    (hB : Represents (multiplier (sea m)*A*multiplier (sea m)) S)
    (l : List ι) (hl : 0 < l.length) :
    ColdTelescope.Finite (word (fun _ : ι => multiplier (sea m)) A l) ∧
    tr (word (fun _ : ι => multiplier (sea m)) A l) =
      (S (fun x => x^l.length) : ℂ) :=
  word_finite_trace (multiplier_projection m) hA hB l hl

private theorem partition_length_pos {s : Finset ι} (hs : s.Nonempty)
    {l : List (Finset ι)} (hl : l ∈ partitions s) : 0 < l.length := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨b,hb,_⟩ := ((Continuum.BlockRotation.member s l).mp hl).2.2 i hi
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hb)

theorem cumulant_eval (s : Finset ι) (x : ℝ) :
    (ColdPolynomial.cumulant s).eval x =
      ∑ l ∈ partitions s, coefficient l * x^l.length := by
  rw [ColdPolynomial.cumulant,Polynomial.eval_finsetSum]
  simp only [coefficient,eval_mul,eval_C,eval_pow,eval_X]

/-- The real cumulant polynomial is in the represented trace test class
as soon as the partitioned set is nonempty. -/
theorem cumulant_profile {s : Finset ι} (hs : s.Nonempty) :
    Profile (ColdPolynomial.cumulant s).eval := by
  refine ⟨?_,?_⟩
  · rw [cumulant_eval]
    exact Finset.sum_eq_zero fun l hl => by rw [zero_pow (partition_length_pos hs hl).ne',mul_zero]
  · intro J e he light
    have hsum : Summable (fun i : J => ∑ l ∈ partitions s, coefficient l * e i^l.length) :=
      summable_sum (fun l hl =>
        ((power_profile (partition_length_pos hs hl)).sum e he light).mul_left (coefficient l))
    exact hsum.congr fun i => (cumulant_eval s (e i)).symm

/-- Applying the represented trace to a cumulant polynomial is exactly
the finite linear combination of the represented moments. -/
theorem cumulant_functional (h : Represents B S) {s : Finset ι} (hs : s.Nonempty) :
    S (ColdPolynomial.cumulant s).eval =
      ∑ l ∈ partitions s, coefficient l * S (fun x => x^l.length) := by
  obtain ⟨sp,a,repr⟩ := h
  rw [← repr _ (cumulant_profile hs)]
  simp_rw [cumulant_eval]
  rw [Summable.tsum_finsetSum (fun l hl =>
    ((power_profile (partition_length_pos hs hl)).sum sp.level
      (Continuum.RankShift.levels sp a) a.light).mul_left (coefficient l))]
  apply Finset.sum_congr rfl
  intro l hl
  rw [tsum_mul_left,repr _ (power_profile (partition_length_pos hs hl))]

/-- For every nonempty partitioned label set, the finite word sum is
the spectral Bernoulli cumulant of the compressed operator. -/
theorem partition_trace (hp : P*P = P) (hA : TraceClass A)
    (hB : Represents (P*A*P) S) (s : Finset ι) (hs : s.Nonempty) :
    (∑ l ∈ partitions s, (coefficient l:ℂ)*tr (word (fun _ : Finset ι => P) A l)) =
      (S (ColdPolynomial.cumulant s).eval : ℂ) := by
  rw [cumulant_functional hB hs,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [(word_finite_trace hp hA hB l (partition_length_pos hs hl)).2,Complex.ofReal_mul]

/-- The torus-sea version for every cumulant order n≥3. The proof also
holds for first and second cumulants. -/
theorem sea_partition_trace [Fintype ι] {E : Set (UnitAddTorus d)} (m : MeasurableSet E)
    (hA : TraceClass A)
    (hB : Represents (multiplier (sea m)*A*multiplier (sea m)) S)
    (hn : 3 ≤ Fintype.card ι) :
    (∑ l ∈ partitions (Finset.univ : Finset ι),
      (coefficient l:ℂ)*tr (word (fun _ : Finset ι => multiplier (sea m)) A l)) =
      (S (ColdPolynomial.cumulant (Finset.univ : Finset ι)).eval : ℂ) := by
  apply partition_trace (multiplier_projection m) hA hB
  rw [← Finset.card_pos,Finset.card_univ]
  omega

#print axioms power_finite_trace
#print axioms sea_word_finite_trace
#print axioms sea_partition_trace

end Lattice.ColdSpectral
