module

public import Lattice.SitePowerFinite
public import Lattice.LatticeFourier
public import Lattice.SiteTraceTranslate
public import Lattice.LayerTransfer
public import Lattice.InsertionBound
public import Lattice.InsertionLimitUniform
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Strong operator limits for polynomial insertion tests. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Polynomial
open scoped Classical
open Lattice.Symbol Lattice.Crystal Lattice.SiteChange
namespace Lattice.TraceLimit

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem compression_eq (ha : Occupation a) (S : Finset (d → ℤ)) :
    SitePower.compressionMatrix (LatticeFourier.op ha) S = compression (coeff a) S := by
  ext i j
  exact LatticeFourier.entry ha i j

theorem cost_power (ha : Occupation a) (A : Finset (d → ℤ)) (x : d → ℤ)
    (hx : x ∉ A) (k : ℕ) :
    cost (SiteTrace.trace ha (fun t => t^k)) A x =
      (SitePower.moment (LatticeFourier.op ha) (A : Set (d → ℤ)) x k).re := by
  rw [cost, SiteTrace.trace_pow, SiteTrace.trace_pow, ← compression_eq ha, ← compression_eq ha,
    ← Complex.sub_re]
  have hd : (fun a b : d → ℤ => Fintype.decidablePiFintype a b) = Classical.decEq _ := Subsingleton.elim _ _
  rw [hd]
  exact congrArg Complex.re (SitePower.matrix_trace_insertion (LatticeFourier.op ha) A x hx k)

theorem cost_polynomial (ha : Occupation a) (p : ℝ[X]) (A : Finset (d → ℤ)) (x : d → ℤ)
    (hx : x ∉ A) :
    cost (SiteTrace.trace ha p.eval) A x =
      ∑ k ∈ p.support, p.coeff k *
        (SitePower.moment (LatticeFourier.op ha) (A : Set (d → ℤ)) x k).re := by
  rw [cost, SiteTrace.trace_polynomial_coefficients, SiteTrace.trace_polynomial_coefficients,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← mul_sub, ← SiteTrace.trace_pow ha, ← SiteTrace.trace_pow ha, ← cost, cost_power ha _ _ hx]

def polynomialMoment (ha : Occupation a) (p : ℝ[X]) (P : Set (d → ℤ)) (x : d → ℤ) : ℝ :=
  ∑ k ∈ p.support, p.coeff k * (SitePower.moment (LatticeFourier.op ha) P x k).re

theorem polynomial_tendsto {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t)))
    {A : ℕ → Finset (d → ℤ)} {P : Set (d → ℤ)}
    (m : InsertionLimit.Matches A P) (x : d → ℤ) (hx : ∀ n, x ∉ A n)
    (p : ℝ[X]) :
    Tendsto (fun n => cost (SiteTrace.trace (hb n) p.eval) (A n) x)
      atTop (𝓝 (polynomialMoment ha p P x)) := by
  simp only [cost_polynomial _ _ _ _ (hx _), polynomialMoment]
  apply tendsto_finsetSum
  intro k _
  exact (Complex.continuous_re.continuousAt.tendsto.comp
    (SitePower.tendsto_moment (LatticeFourier.strong hb ha lim)
      (fun n => LatticeFourier.op_norm (hb n)) m x k)).const_mul _

theorem polynomial_crossover {b : ℕ → UnitAddTorus d → ℝ}
    (hb : ∀ n, Occupation (b n)) (ha : Occupation a)
    (lim : ∀ᵐ t, Tendsto (fun n => b n t) atTop (𝓝 (a t))) (p : ℝ[X]) :
    InsertionLimit.Crossover (fun n => SiteTrace.trace (hb n) p.eval) (SiteTrace.trace ha p.eval) := by
  apply InsertionLimit.crossover_of_limits (fun P => polynomialMoment ha p P 0)
  · exact fun P _ A hA mA => polynomial_tendsto hb ha lim mA 0 hA p
  · exact fun P _ A hA mA =>
      polynomial_tendsto (fun _ => ha) ha (ae_of_all _ (fun _ => tendsto_const_nhds)) mA 0 hA p

#print axioms polynomial_crossover

end Lattice.TraceLimit
