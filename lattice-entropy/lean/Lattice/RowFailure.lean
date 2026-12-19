module

public import Lattice.RowSamples

/-!
# Quantitative failure of every fixed logarithm and area term
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff
open Lattice.Atoms (region)
open Lattice.ConvexSample (sites)
open Lattice.BadAlternation (Z X)
open Lattice.BadUniversal (Sea Statistic Test Split discrepancy)
open Lattice.BadLimits (corrected leading constantTerm)
open Lattice.BadLower (real_large)
open Lattice.RowSamples (Pair)
open Lattice.RowGap (gap scale)
open Lattice.RowMarginal (spread)
open Lattice.Symbol (sea)
open Lattice.LayerTransfer (variance)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Continuum.TraceExcess (weight)
namespace Lattice.RowFailure

variable {D Γ : Set X} {bd : Bornology.IsBounded D} {N M : ℕ → ℕ}
    {S : Finset (Patch (region D))} {A : Partition S}

def FitsPoorly (bd : Bornology.IsBounded D) (q : Statistic) (δ : ℝ) : Prop :=
  ∀ a b ε : ℝ, 2*ε < δ → ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
    ε < |q (sites bd (n:ℝ) 0) / (n:ℝ) - (a * Real.log (n:ℝ) + b)|

/-- Bounded residuals on one subsequence fix the logarithmic coefficient. -/
theorem rigid {y : ℕ → ℝ} {c s ε : ℝ} (hn : StrictMono N)
    (t : Tendsto (y ∘ N) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, |y n + s * Real.log (n:ℝ)| ≤ ε) : s = 0 := by
  have l : Tendsto (fun j => Real.log (N j:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (real_large hn.tendsto_atTop)
  have e := (l.inv_tendsto_atTop.const_mul ε)
  rw [mul_zero] at e
  have u := t.mul (l.inv_tendsto_atTop)
  rw [mul_zero] at u
  have z := (u.add_const s).abs
  rw [zero_add] at z
  have g : |s| ≤ 0 := by
    apply le_of_tendsto_of_tendsto z e
    filter_upwards [l.eventually (eventually_gt_atTop 0),hn.tendsto_atTop.eventually h] with i a b
    have p : 0 < Real.log (N i:ℝ) := a
    have r := mul_le_mul_of_nonneg_right b (inv_nonneg.mpr p.le)
    rw [← abs_of_pos (inv_pos.mpr p),← abs_mul,add_mul,mul_inv_cancel_right₀ p.ne'] at r
    rwa [abs_of_pos (inv_pos.mpr p)] at r
  exact abs_nonpos_iff.mp g

theorem no_fit {q : Statistic} {c s δ : ℝ} (hn : StrictMono N) (hm : StrictMono M)
    (v : Split N M (corrected bd q s) c δ) : FitsPoorly bd q δ := by
  intro a b ε l K
  by_contra! h
  obtain ⟨t,d,hgap,u⟩ := v
  have z : ∀ᶠ n : ℕ in atTop,
      |(corrected bd q s n - b) + (s-a)*Real.log (n:ℝ)| ≤ ε := by
    filter_upwards [eventually_ge_atTop K] with n hn'
    convert h n hn' using 2
    unfold corrected
    ring
  have eq := rigid (y:=fun n => corrected bd q s n - b) hn (t.sub_const b) z
  simp only [eq,zero_mul,add_zero] at z
  have c₀ := le_of_tendsto ((t.sub_const b).abs) (hn.tendsto_atTop.eventually z)
  have d₀ := le_of_tendsto ((u.sub_const b).abs) (hm.tendsto_atTop.eventually z)
  linarith only [l,hgap,(abs_le.mp c₀).1,(abs_le.mp d₀).2]

def Separated (bd : Bornology.IsBounded D) (N M : ℕ → ℕ) (E : Sea)
    (q : Statistic) (s c : ℝ) : Prop :=
  Split N M (corrected bd q s) c (gap E) ∧ FitsPoorly bd q (gap E)

def AllSeas (bd : Bornology.IsBounded D) (A : Partition S) (N M : ℕ → ℕ) : Prop :=
  ∀ {Γ : Set X} {b : X} {r : ℝ}, ∀ o : IsOpen Γ, Bornology.IsBounded Γ →
    Γ.Nonempty → Smooth (region Γ) → Momentum.Interior b Γ r → 0 < r →
    ∃ T : Finset (Patch (region Γ)), ∃ G : Partition T,
    let E := Wrapped.block b Γ
    0 < gap E ∧ volume.real Γ ^ 2 * (2*r) / (1-2*r) / 5 ≤ gap E ∧
    Separated bd N M E (SiteTrace.trace (sea (Wrapped.measurable b o.measurableSet))
      variance) (leading A G) (constantTerm A G b) ∧
    ∀ α : ℝ, 0 < α →
      Separated bd N M E (ColdEntropy.statistic b o.measurableSet α)
        (weight α * leading A G)
        (weight α * constantTerm A G b + ColdConstant.prediction A G α)

theorem every (h : Pair bd A N M) (op : IsOpen D) (sm : Smooth (region D)) :
    AllSeas bd A N M := by
  intro Γ b r o d ne g i p
  have charts : ∃ T : Finset (Patch (region Γ)), Nonempty (Partition T) :=
    Continuum.GraphVariance.chart (D:=ColdFrame.window o.measurableSet d) g
  obtain ⟨T,⟨G⟩⟩ := charts
  obtain ⟨pos,lb⟩ := RowStrip.interior o ne i p
  refine ⟨T,G,div_pos (pos.trans_le lb) (by norm_num),div_le_div_of_nonneg_right lb
    (by norm_num),?_,?_⟩
  · have v := ColdVariance.mean_limit A G op bd sm i p o d g
    simp_rw [ColdVariance.prediction_cycles] at v
    have t := RowSamples.transfer h (Wrapped.measurable b o.measurableSet)
      (q:=SiteTrace.trace (sea (Wrapped.measurable b o.measurableSet)) variance)
      (Or.inl rfl) (leading A G) (constantTerm A G b) v
    exact ⟨t,no_fit h.first h.second t⟩
  intro α ha
  have v := RowSamples.transfer h (Wrapped.measurable b o.measurableSet)
    (q:=ColdEntropy.statistic b o.measurableSet α) (Or.inr ⟨α,ha,rfl⟩)
    (weight α * leading A G)
    (weight α * constantTerm A G b + ColdConstant.prediction A G α)
    (by
      apply (ColdEntropy.two_terms A G op bd sm i p o d g ha).congr
      intro L
      rw [ColdEntropy.prediction,ColdVariance.prediction_cycles]
      unfold constantTerm leading ColdEntropy.statistic
      ring)
  exact ⟨v,no_fit h.first h.second v⟩

#print axioms every

/-- The constant may depend on the band and the test. Once chosen, it
works for every cooling schedule and both observables. -/
def CoolingLimits (bd : Bornology.IsBounded D) (A : Partition S) (N M : ℕ → ℕ) :=
  ∀ {g : UnitAddTorus (Fin 2) → ℝ}, ∀ hg : ContDiff ℝ ∞ (LevelChart.lift g),
    SlabResponse.Regular g 0 → ∃ x : LevelChart.Coordinates g,
    ∀ {a : ℝ → ℝ}, CrystalDefect.Test a → ∃ b : ℝ, gap (Cooling.seaSet g 0) ≤ b ∧
      ∀ {T : ℕ → ℝ} {Q : ℕ → Finset Z → ℝ}, (∀ i, 0 ≤ T i) →
        Tendsto T atTop (𝓝 0) →
        (∀ i, CrystalTrace.Observable (Cooling.valid (WarmMoment.measurable_of_smooth hg) 0
          (T i)) a (Q i)) →
        Tendsto (CrystalDefect.error bd x (area A) a (scale N) T (fun _ => 0) Q) atTop (𝓝 0) ∧
        Tendsto (CrystalDefect.error bd x (area A) a (scale M) T (fun _ => 0) Q) atTop (𝓝 b)

/-- One cut and one pair of sequences. No regularity is needed for
the comparison with the shift mean. The geometric expansion holds
on the first sequence for all smooth interior seas and all orders.
On the second sequence the gap is at least a fifth of the variance
of the occupied fraction of the vertical slice. -/
theorem common :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Smooth (region D) ∧ BadWindow.SmoothInfinite (region D) ∧
      ∃ S : Finset (Patch (region D)), ∃ A : Partition S, ∃ N M : ℕ → ℕ,
        StrictMono N ∧ StrictMono M ∧
        (∀ {E : Sea} (m : MeasurableSet E) {q : Statistic}, Test m q →
          Split N M (discrepancy bd q) 0 (spread E / 5)) ∧
        AllSeas bd A N M ∧ CoolingLimits bd A N M := by
  obtain ⟨D,bd,op,conn,sm,si,S,A,N,M,p⟩ := RowSamples.fixed
  refine ⟨D,bd,op,conn,sm,si,S,A,N,M,p.first,p.second,p.cold,every p op sm,?_⟩
  intro g hg reg
  obtain ⟨x⟩ := LevelChart.exists_coordinates hg reg
  exact ⟨x,fun {_} t => RowSamples.cooling p op conn.nonempty sm
    (WarmMoment.measurable_of_smooth hg) hg reg x t⟩

#print axioms common

end Lattice.RowFailure
