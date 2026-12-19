module

public import Lattice.ColdFrame
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Dilations of a bounded Fermi sea with no missing Fourier modes
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical Pointwise
open Lattice.Crystal (latticeCast)
open Lattice.Symbol (coeff filled)
open Lattice.ColdFrame (phaseAt)
open Lattice.Atoms (region)
namespace Lattice.GenericSea

variable {d : Type*} [Fintype d] {Γ : Set (d → ℝ)} {r : ℝ} {b : d → ℝ}

def frequency (h : d → ℤ) (k : EuclideanSpace ℝ d) : ℝ :=
  -inner ℝ ((2 * Real.pi) • WithLp.toLp 2 (latticeCast h)) k

def transform (Γ : Set (d → ℝ)) (h : d → ℤ) :=
  complexMGF (frequency h) (volume.restrict (region Γ))

theorem entire (bd : Bornology.IsBounded Γ) (h : d → ℤ) :
    AnalyticOnNhd ℂ (transform Γ h) univ := by
  have e : integrableExpSet (frequency h) (volume.restrict (region Γ)) = univ := by
    apply Set.eq_univ_of_forall
    intro t
    have c : Continuous (fun k => Real.exp (t * frequency h k)) := by
      unfold frequency
      fun_prop
    exact (c.continuousOn.integrableOn_compact (Atoms.bounded bd).isCompact_closure).mono_set
      subset_closure
  intro z _
  exact analyticAt_complexMGF (by rw [e,interior_univ]; exact mem_univ _)

theorem origin (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (v : volume Γ ≠ 0) (h : d → ℤ) :
    transform Γ h 0 ≠ 0 := by
  have a : volume.real (region Γ) ≠ 0 :=
    (ENNReal.toReal_pos (by rwa [Atoms.size m]) (Atoms.bounded bd).measure_lt_top.ne).ne'
  simp [transform,complexMGF,a]

/-- The exceptional set for one frequency consists of isolated zeros. -/
theorem zeros (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (v : volume Γ ≠ 0) (h : d → ℤ) :
    IsClosed {z | transform Γ h z = 0} ∧ IsDiscrete {z | transform Γ h z = 0} := by
  let Z := {z : ℂ | transform Γ h z = 0}
  have ok : Zᶜ ∈ codiscrete ℂ := by
    rcases (entire bd h).eqOn_zero_or_eventually_ne_zero_of_preconnected
        isPreconnected_univ with no|ok
    · exact (origin m bd v h (no (mem_univ 0))).elim
    · exact ok
  exact compl_mem_codiscrete_iff.mp ok

theorem scale (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ) (p : 0 < r)
    (sub : r • Γ ⊆ Wrapped.cell b) (h : d → ℤ) :
    transform Γ h (r * Complex.I) =
      (r ^ Module.finrank ℝ (EuclideanSpace ℝ d))⁻¹ •
        coeff (filled (Wrapped.block b (r • Γ))) h := by
  rw [ColdFrame.coeff_wave (m.const_smul_of_ne_zero p.ne') (bd.smul₀ r) sub]
  change _ = _ • ∫ k in region (r • Γ), phaseAt (latticeCast h) k
  rw [ColdFrame.region_smul,← volume.setIntegral_comp_smul_of_pos _ _ p]
  unfold transform complexMGF
  apply integral_congr_ae
  apply ae_of_all
  intro k
  change Complex.exp (r * Complex.I * frequency h k) = phaseAt (latticeCast h) (r • k)
  unfold phaseAt Continuum.FourierRows.phase frequency
  rw [real_inner_smul_right]
  push_cast
  congr 1
  ring

variable [Nonempty d]

/-- Two points with different coordinates bound all dilations fitting in
one period cell, including when the cell is allowed to move. -/
theorem bounded (v : volume Γ ≠ 0) :
    ∃ R : ℝ, ∀ r : ℝ, 0 < r → ∀ b, r • Γ ⊆ Wrapped.cell b → r ≤ R := by
  have nt : Γ.Nontrivial :=
    by_contra fun a => v ((Set.not_nontrivial_iff.mp a).measure_zero volume)
  obtain ⟨x,hx,y,hy,diff⟩ := nt
  obtain ⟨i,k⟩ := Function.ne_iff.mp diff
  refine ⟨1/|x i-y i|,?_⟩
  intro r p b sub
  have a := sub (Set.smul_mem_smul_set hx) i
  have c := sub (Set.smul_mem_smul_set hy) i
  simp only [mem_Ioc,Pi.smul_apply,smul_eq_mul] at a c
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr k)),← abs_of_pos p,← abs_mul,mul_sub]
  exact abs_le.mpr ⟨by linarith [a.1,c.2],by linarith [a.2,c.1]⟩

/-- Only finitely many admissible dilations can erase one specified mode. -/
theorem finite (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (v : volume Γ ≠ 0) (h : d → ℤ) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ r : ℝ, 0 < r → r ∉ B →
      ∀ b, r • Γ ⊆ Wrapped.cell b → coeff (filled (Wrapped.block b (r • Γ))) h ≠ 0 := by
  obtain ⟨R,limit⟩ := bounded v
  obtain ⟨closed,disc⟩ := zeros m bd v h
  let f := fun r : ℝ => (r:ℂ) * Complex.I
  have cf : Continuous f := by unfold f; fun_prop
  have inj : Function.Injective f :=
    fun _ _ t => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero t)
  refine ⟨Icc 0 R ∩ f ⁻¹' {z | transform Γ h z = 0},
    (isCompact_Icc.inter_right (closed.preimage cf)).finite
      ((disc.preimage cf.continuousOn inj).mono inter_subset_right),?_⟩
  intro r p good b sub vanish
  apply good
  refine ⟨⟨p.le,limit r p b sub⟩,?_⟩
  change transform Γ h (r * Complex.I) = 0
  rw [scale m bd p sub,vanish,smul_zero]

/-- The exceptional dilations depend only on the sea. Outside this
countable set, every Fourier mode is visible whenever the dilated sea
fits inside one period cell. -/
theorem generic (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (v : volume Γ ≠ 0) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ r : ℝ, 0 < r → r ∉ B →
      ∀ b, r • Γ ⊆ Wrapped.cell b → ∀ h, coeff (filled (Wrapped.block b (r • Γ))) h ≠ 0 := by
  choose B small showMode using finite m bd v
  refine ⟨⋃ h, B h,countable_iUnion fun h => (small h).countable,?_⟩
  intro r p good b sub h
  exact showMode h r p (fun u => good (mem_iUnion.mpr ⟨h,u⟩)) b sub

#print axioms finite
#print axioms generic

end Lattice.GenericSea
