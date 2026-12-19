module

public import Continuum.FermiCover
public import Continuum.RankExpansion

/-!
# A uniform trace bound and the error from discarding small eigenvalues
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
open Continuum.FermiCover (Covers)
namespace Continuum.WindowPower

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ U : Set E}
variable {q α : ℝ}

theorem scale (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ)
    (u : MeasurableSet U) (bu : Bornology.IsBounded U) (z : 0 < q) (v : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (D : Set E) (_ : MeasurableSet D) (bd : Bornology.IsBounded D)
      (a : ι → E), Covers U D a →
      ∀ V : ℝ, Measures (D := D) (Γ := Γ) bd.measure_lt_top bg.measure_lt_top
        (fun x => x^q) V → V ≤ Fintype.card ι * C := by
  obtain ⟨t⟩ := exists_decomposition u bu m bg
  refine ⟨∑' j, t.level j^q,tsum_nonneg (fun j => Real.rpow_nonneg (t.interval j).1 _),?_⟩
  intro ι _ D h bd a p V k
  obtain ⟨s⟩ := exists_decomposition h bd m bg
  rw [← (sum_eq s k).tsum_eq]
  exact FermiCover.bound h bd m bg u bu s t p z v

theorem admissible {f : ℝ → ℝ} (h : Renyi.Admissible f) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ C*x^q := by
  obtain ⟨p,C,a,c,e⟩ := h
  refine ⟨min p (1/2),C,lt_min a (by norm_num),
    lt_of_le_of_lt (min_le_right ..) (by norm_num),c,?_⟩
  intro x k
  refine ⟨(e x k).1,(e x k).2.trans (mul_le_mul_of_nonneg_left ?_ c)⟩
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp k.1 k.2 (min_le_left ..)
    (fun _ h => (a.ne' h).elim)

theorem entropy (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ)
    (u : MeasurableSet U) (bu : Bornology.IsBounded U) (z : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (D : Set E) (_ : MeasurableSet D) (bd : Bornology.IsBounded D)
      (a : ι → E), Covers U D a →
      ∀ V : ℝ, Measures (D := D) (Γ := Γ) bd.measure_lt_top bg.measure_lt_top
        (Renyi.entropy α) V → V ≤ Fintype.card ι * C := by
  obtain ⟨q,C,p,r,c,v⟩ := admissible (Renyi.admissible z)
  obtain ⟨t⟩ := exists_decomposition u bu m bg
  refine ⟨C * ∑' j, t.level j^q,mul_nonneg c
    (tsum_nonneg fun j => Real.rpow_nonneg (t.interval j).1 _),?_⟩
  intro ι _ D h bd a w V k
  obtain ⟨s⟩ := exists_decomposition h bd m bg
  rw [← (sum_eq s k).tsum_eq,mul_left_comm _ C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (FermiCover.bound h bd m bg u bu s t w p r) c)
  rw [← tsum_mul_left]
  exact (sum_eq s k).summable.tsum_le_tsum (fun i => (v _ (s.interval i)).2)
    ((s.powers q p).mul_left C)

theorem below {d : volume D < ⊤} {g : volume Γ < ⊤} (s : Decomposition d g)
    {δ r : ℝ} (z : 0 < δ) (p : 0 < q) (k : q < r) :
    (∑' i, if s.level i ≤ δ then s.level i^r else 0) ≤
      δ^(r-q) * ∑' i, s.level i^q := by
  rw [← tsum_mul_left]
  have t (i : s.I) : (if s.level i ≤ δ then s.level i^r else 0) ≤
      δ^(r-q) * s.level i^q := by
    have a := (s.interval i).1
    split
    next l =>
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow a l (sub_nonneg.mpr k.le)) (Real.rpow_nonneg a q))
      rw [← Real.rpow_add_of_nonneg a (sub_nonneg.mpr k.le) p.le,sub_add_cancel]
    next => positivity
  have h := (s.powers q p).mul_left (δ^(r-q))
  exact (h.of_nonneg_of_le (fun i => by split;exact Real.rpow_nonneg (s.interval i).1 _;exact le_rfl)
    t).tsum_le_tsum t h

end Continuum.WindowPower
