module

public import Continuum.PhaseModulation
public import Continuum.TraceCover

/-!
# Uniform power bounds on arbitrary windows covered by translates
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.FermiSpectrum
open Continuum.GramSeries (quad)
open Continuum.PhaseModulation
open Continuum.PositiveTrace (Spectrum)
open Continuum.RenyiTrace
namespace Continuum.FermiCover

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ U : Set E}
variable {ι : Type*} [Fintype ι] {q : ℝ}

def Covers (U D : Set E) (a : ι → E) := ∀ x ∈ D, ∃ i, x-a i ∈ U

theorem compare (u : MeasurableSet U) (h : MeasurableSet D)
    (du : volume U < ⊤) (d : volume D < ⊤) (g : volume Γ < ⊤)
    {a : ι → E} (p : Covers U D a) (f : Space Γ) :
    quad (FourierTrace.correlation g d) f ≤
      ∑ i, quad (FourierTrace.correlation g du) (shift (a i) f) := by
  let R (V : Set E) (v : Space Γ) := V.indicator fun x => ‖value v x‖^2
  let F (i : ι) (x : E) := R U (shift (a i) f) (x-a i)
  have c (i : ι) (_ : i ∈ Finset.univ) : Integrable (F i) :=
    ((PhaseModulation.integrable du g _).integrable_indicator u).comp_sub_right (a i)
  have j (x : E) (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ F i x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  have l : (∫ x, R D f x) ≤ ∫ x, ∑ i, F i x := by
    apply integral_mono ((PhaseModulation.integrable d g f).integrable_indicator h)
      (integrable_finsetSum _ c)
    intro x
    by_cases b : x ∈ D
    · obtain ⟨i,v⟩ := p x b
      refine le_trans ?_ (Finset.single_le_sum (j x) (Finset.mem_univ i))
      change D.indicator _ x ≤ U.indicator _ (x-a i)
      rw [indicator_of_mem b,indicator_of_mem v]
      simp only [← translate,sub_add_cancel]
      exact le_rfl
    rw [indicator_of_notMem b]
    exact Finset.sum_nonneg (j x)
  have t (i : ι) : (∫ x, F i x) =
      quad (FourierTrace.correlation g du) (shift (a i) f) := by
    rw [PhaseModulation.energy,← integral_indicator u]
    exact integral_sub_right_eq_self (R U (shift (a i) f)) (a i)
  rw [integral_finsetSum _ c] at l
  simp_rw [t] at l
  rw [PhaseModulation.energy,← integral_indicator h]
  exact l

def spectrum (h : MeasurableSet D) (bd : Bornology.IsBounded D)
    (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ)
    (s : Decomposition (D := D) (Γ := Γ) bd.measure_lt_top bg.measure_lt_top) :
    Spectrum (FourierTrace.correlation bd.measure_lt_top bg.measure_lt_top) where
  I := s.I
  basis := s.basis
  level := s.level
  positive := fun i => (s.interval i).1
  finite := (FermiSpectrum.trace s).summable
  eigen := s.eigen
  compact := WaveTail.compact_gram h bd m bg
  symm := FermiSpectrum.symmetric _ _

theorem bound (h : MeasurableSet D) (bd : Bornology.IsBounded D)
    (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ)
    (u : MeasurableSet U) (bu : Bornology.IsBounded U)
    (s : Decomposition (D := D) (Γ := Γ) bd.measure_lt_top bg.measure_lt_top)
    (t : Decomposition (D := U) (Γ := Γ) bu.measure_lt_top bg.measure_lt_top)
    {a : ι → E} (p : Covers U D a) (z : 0 < q) (v : q < 1) :
    (∑' j, s.level j ^ q) ≤ Fintype.card ι * ∑' j, t.level j ^ q := by
  obtain ⟨x⟩ := exists_decomposition m bg h bd
  obtain ⟨y⟩ := exists_decomposition m bg u bu
  have k : Renyi.Admissible (fun r => r ^ q) :=
    ⟨q,1,z,zero_le_one,fun _ l => ⟨Real.rpow_nonneg l.1 _,by simp⟩⟩
  have e := FourierDuality.transport s x k (Real.zero_rpow z.ne')
  have l := FourierDuality.transport t y k (Real.zero_rpow z.ne')
  have g := (TraceCover.bound (fun _ : ι => spectrum m bg u bu y)
    (fun i => shift (Γ := Γ) (a i)) (spectrum m bg h bd x)
    (fun _ => PhaseModulation.bound _ _) (compare u h _ _ _ p)
    z v (fun _ => y.powers q z)).2
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at g
  unfold total at e l
  rw [e,l]
  exact g

end Continuum.FermiCover
