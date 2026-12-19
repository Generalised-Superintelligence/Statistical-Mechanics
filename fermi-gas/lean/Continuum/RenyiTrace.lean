module

public import Continuum.SpectralAction
public import Continuum.FermiSpectrum
public import Continuum.Renyi

/-!
# Existence and uniqueness of the entropy trace

Every positive order is allowed, including the logarithmic test at
order one. Neither set needs interior or regular boundary.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
open Continuum.FourierTrace
open Continuum.FermiSpectrum Continuum.SpectralAction Continuum.Renyi
namespace Continuum.RenyiTrace

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable {d : volume D < ⊤} {g : volume Γ < ⊤}
variable {f : ℝ → ℝ} {α : ℝ}

def Measures (d : volume D < ⊤) (g : volume Γ < ⊤) (f : ℝ → ℝ) (r : ℝ) :=
  ∃ B : Space D →L[ℂ] Space D, Represents (FourierTrace.correlation d g) f B ∧
    ∀ {J : Type u} (b : HilbertBasis J ℂ (Space D)), HasSum (diagonal B b) (r : ℂ)

variable (s : Decomposition d g)
def total (f : ℝ → ℝ) := ∑' i, f (s.level i)

theorem bounds (p : Admissible f) :
    (∀ i, 0 ≤ f (s.level i)) ∧ Summable (fun i => f (s.level i)) := by
  obtain ⟨q,C,h,_,v⟩ := p
  have w i := v (s.level i) (s.interval i)
  exact ⟨fun i => (w i).1,((s.powers q h).mul_left C).of_nonneg_of_le
    (fun i => (w i).1) (fun i => (w i).2)⟩

include s in
theorem operator (p : Admissible f) :
    ∃! B : Space D →L[ℂ] Space D, Represents (FourierTrace.correlation d g) f B := by
  obtain ⟨_,h⟩ := bounds s p
  exact ⟨_,represents s.basis s.eigen (symmetric d g) h,
    fun _ w => unique s.basis s.eigen w (represents s.basis s.eigen (symmetric d g) h)⟩

theorem basis (p : Admissible f) {B : Space D →L[ℂ] Space D}
    (q : Represents (FourierTrace.correlation d g) f B)
    {J : Type*} (b : HilbertBasis J ℂ (Space D)) :
    HasSum (diagonal B b) (total s f : ℂ) := by
  obtain ⟨u,h⟩ := bounds s p
  rw [unique s.basis s.eigen q (represents s.basis s.eigen (symmetric d g) h)]
  exact DiagonalTrace.trace s.basis h u b

theorem measured (p : Admissible f) : Measures d g f (total s f) := by
  obtain ⟨B,q,_⟩ := operator s p
  exact ⟨B,q,fun b => basis s p q b⟩

theorem sum_eq {r : ℝ} (p : Measures d g f r) :
    HasSum (fun i => f (s.level i)) r := by
  obtain ⟨B,q,w⟩ := p
  have v := (w s.basis).mapL Complex.reCLM
  refine v.congr_fun fun i => ?_
  rw [FourierTrace.diagonal,q _ _ (s.eigen i),inner_smul_right,inner_self_eq_norm_sq_to_K,
    s.basis.orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one]
  rfl

theorem exists_unique (a : MeasurableSet D) (bd : Bornology.IsBounded D)
    (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ) (p : 0 < α) :
    ∃! r : ℝ, Measures (D := D) (Γ := Γ) bd.measure_lt_top bg.measure_lt_top (entropy α) r := by
  obtain ⟨v⟩ := exists_decomposition a bd m bg
  exact ⟨_,measured v (admissible p),fun _ q => (sum_eq v q).tsum_eq.symm⟩

end Continuum.RenyiTrace
