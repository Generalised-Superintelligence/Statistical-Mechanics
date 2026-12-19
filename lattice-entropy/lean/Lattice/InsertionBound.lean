module

public import Lattice.InsertionBoundMatrix
public import Lattice.SiteTrace
public import Lattice.InsertionTest

/-! Site insertion bounds for lattice occupation compressions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus Matrix
open scoped Classical ComplexOrder MatrixOrder
open Lattice.Crystal Lattice.Symbol
open Continuum.Renyi (entropy)
namespace Lattice.InsertionBound

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def siteEmbedding (S : Finset (d → ℤ)) (x : d → ℤ) :
    (S : Type _) ↪ (insert x S : Finset (d → ℤ)) where
  toFun i := ⟨i.val,Finset.mem_insert_of_mem i.property⟩
  inj' := fun _ _ h => Subtype.ext
    (congrArg (fun y : (insert x S : Finset (d → ℤ)) => y.val) h)

private theorem siteSize (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    Fintype.card (insert x S : Finset (d → ℤ)) = Fintype.card S + 1 := by
  rw [Fintype.card_coe,Fintype.card_coe,Finset.card_insert_of_notMem hx]

/-- The finite occupation trace changes by at most the variation of a scalar
test when one lattice site is inserted. -/
theorem trace_insert (ha : Occupation a) {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, f t = ∫ u in Ioc 0 t, g u)
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |SiteTrace.trace ha f (insert x S) - SiteTrace.trace ha f S| ≤
      ∫ t in Ioc (0:ℝ) 1, |g t| := by
  let e := siteEmbedding S x
  let hA := (Gram.positive ha (insert x S)).isHermitian
  have hA' : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1 := SiteTrace.eigenvalue_mem ha (insert x S)
  have hB' : ∀ i, (hA.submatrix e).eigenvalues i ∈ Icc (0:ℝ) 1 := SiteTrace.eigenvalue_mem ha S
  exact matrix_single hA e (siteSize S x hx) hA' hB' hg hf

theorem trace_insert_centered (ha : Occupation a) {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, f t = ∫ u in Ioc 0 t, g u)
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |SiteTrace.trace ha f (insert x S) - SiteTrace.trace ha f S - f z| ≤
      ∫ t in Ioc (0:ℝ) 1, |g t| := by
  let e := siteEmbedding S x
  let hA := (Gram.positive ha (insert x S)).isHermitian
  have hA' : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1 := SiteTrace.eigenvalue_mem ha (insert x S)
  have hB' : ∀ i, (hA.submatrix e).eigenvalues i ∈ Icc (0:ℝ) 1 := SiteTrace.eigenvalue_mem ha S
  exact matrix_single_centered hA e (siteSize S x hx) hA' hB' hg hf hz

/-- The variation of the difference of two tests bounds the error in their
respective insertion responses. -/
theorem trace_insert_difference (ha : Occupation a) {f f' g g' : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (0:ℝ) 1)) (hg' : IntegrableOn g' (Ioc (0:ℝ) 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, f t = ∫ u in Ioc 0 t, g u)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, f' t = ∫ u in Ioc 0 t, g' u)
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |(SiteTrace.trace ha f (insert x S) - SiteTrace.trace ha f S) -
      (SiteTrace.trace ha f' (insert x S) - SiteTrace.trace ha f' S)| ≤
      ∫ t in Ioc (0:ℝ) 1, |g t-g' t| := by
  have h : ∀ t ∈ Icc (0:ℝ) 1, f t - f' t = ∫ u in Ioc 0 t, g u-g' u := by
    intro t ht
    have k : Ioc 0 t ⊆ Ioc (0:ℝ) 1 := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
    rw [hf t ht,hf' t ht,integral_sub (hg.mono_set k) (hg'.mono_set k)]
  have q := trace_insert ha (f := fun t => f t-f' t) (g := fun t => g t-g' t)
    (hg.sub hg') h S x hx
  rw [SiteTrace.trace_sub, SiteTrace.trace_sub] at q
  convert q using 1
  congr 1
  ring

/-- Subtracting the bulk occupation integral preserves the same variation
bound, by applying the centered estimate at each occupation value. -/
theorem excess_insert (ha : Occupation a) {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, f t = ∫ u in Ioc 0 t, g u)
    (hbulk : Integrable (fun u => f (a u)))
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |SiteTrace.excess ha f (insert x S) - SiteTrace.excess ha f S| ≤
      ∫ t in Ioc (0:ℝ) 1, |g t| := by
  let c := SiteTrace.trace ha f (insert x S) - SiteTrace.trace ha f S
  have e : SiteTrace.excess ha f (insert x S) - SiteTrace.excess ha f S =
      c - ∫ u, f (a u) := by
    unfold SiteTrace.excess c
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    ring
  have econst : (∫ _ : UnitAddTorus d, c) = c := by simp
  rw [e,← Real.norm_eq_abs,← econst,← integral_sub (integrable_const c) hbulk]
  have q : Integrable (fun _ : UnitAddTorus d => ∫ t in Ioc (0:ℝ) 1, |g t|) :=
    integrable_const _
  refine (norm_integral_le_of_norm_le q (ae_of_all _ fun u => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact trace_insert_centered ha hg hf S x hx (ha.bounds u)
  · simp


theorem excess_insert_difference (ha : Occupation a) {f f' g g' : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (0:ℝ) 1)) (hg' : IntegrableOn g' (Ioc (0:ℝ) 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, f t = ∫ u in Ioc 0 t, g u)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, f' t = ∫ u in Ioc 0 t, g' u)
    (hbulk : Integrable (fun u => f (a u))) (hbulk' : Integrable (fun u => f' (a u)))
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |(SiteTrace.excess ha f (insert x S) - SiteTrace.excess ha f S) -
      (SiteTrace.excess ha f' (insert x S) - SiteTrace.excess ha f' S)| ≤
      ∫ t in Ioc (0:ℝ) 1, |g t-g' t| := by
  have h : ∀ t ∈ Icc (0:ℝ) 1, f t - f' t = ∫ u in Ioc 0 t, g u-g' u := by
    intro t ht
    have k : Ioc 0 t ⊆ Ioc (0:ℝ) 1 := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
    rw [hf t ht,hf' t ht,integral_sub (hg.mono_set k) (hg'.mono_set k)]
  have q := excess_insert ha (f := fun t => f t-f' t) (g := fun t => g t-g' t)
    (hg.sub hg') h (hbulk.sub hbulk') S x hx
  rw [SiteTrace.excess_sub ha f f' (insert x S) hbulk hbulk',
    SiteTrace.excess_sub ha f f' S hbulk hbulk'] at q
  convert q using 1
  congr 1
  ring

theorem bulk_integrable_continuous (ha : Occupation a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) : Integrable (fun t => f (a t)) := by
  have hm : Measurable (fun t => f (a t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp
      (ha.meas.subtype_mk (h := ha.bounds))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun t => hC (a t) (ha.bounds t))

theorem entropy_trace_insert (ha : Occupation a) {α : ℝ} (p : 0 < α)
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |SiteTrace.trace ha (entropy α) (insert x S) - SiteTrace.trace ha (entropy α) S| ≤
      2 * Real.log 2 := by
  have h := trace_insert ha
    ((InsertionTest.derivative_integrable p).mono_set Ioc_subset_Icc_self)
    (fun t ht => InsertionTest.integral_formula p ht) S x hx
  rw [setIntegral_congr_set Ioc_ae_eq_Icc,InsertionTest.total_variation p] at h
  exact h

theorem entropy_excess_insert (ha : Occupation a) {α : ℝ} (p : 0 < α)
    (hbulk : Integrable (fun u => entropy α (a u)))
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |SiteTrace.excess ha (entropy α) (insert x S) - SiteTrace.excess ha (entropy α) S| ≤
      2 * Real.log 2 := by
  have h := excess_insert ha
    ((InsertionTest.derivative_integrable p).mono_set Ioc_subset_Icc_self)
    (fun t ht => InsertionTest.integral_formula p ht) hbulk S x hx
  rw [setIntegral_congr_set Ioc_ae_eq_Icc,InsertionTest.total_variation p] at h
  exact h

theorem entropy_excess_insert_all (ha : Occupation a) {α : ℝ} (p : 0 < α)
    (S : Finset (d → ℤ)) (x : d → ℤ) (hx : x ∉ S) :
    |SiteTrace.excess ha (entropy α) (insert x S) - SiteTrace.excess ha (entropy α) S| ≤
      2 * Real.log 2 :=
  entropy_excess_insert ha p (bulk_integrable_continuous ha
    (Continuum.ExcessApproximation.regular p)) S x hx

#print axioms excess_insert_difference
#print axioms entropy_excess_insert_all
#print axioms trace_insert
#print axioms trace_insert_difference
#print axioms excess_insert
#print axioms entropy_trace_insert
#print axioms entropy_excess_insert

end Lattice.InsertionBound
