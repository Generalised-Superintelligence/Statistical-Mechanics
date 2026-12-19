module

public import Lattice.BadLower
public import Lattice.RuleCompact
public import Lattice.OuterVariance

/-!
# Two sequences that distinguish every sea with a visible horizontal mode
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical Pointwise
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.ShiftTrace (mean)
open Lattice.ColdComparison (model)
open Lattice.Sampling (volumeLoss)
open Lattice.BadDisk (horizontal horizontalSecond)
open Lattice.BadResidual (Available Periodic)
open Lattice.BadTranslate
open Lattice.ColdVariance (halfArea)
open Lattice.BadAlternation (osc Z X)
open Lattice.InsertionLimit (exhaust exhaust_eventually)
open Lattice.BadTwo (Scales)
open Lattice.Sampling (crossingDefect)
open Lattice.SamplingFloor (error)
open Lattice.LayerTransfer (variance)
open Lattice.BadLower (real_large)
open Lattice.LocalRule (Rule)
namespace Lattice.BadUniversal

/-- Both sequences of integers are fixed before the statistic is chosen. -/
def Split (N M : ℕ → ℕ) (q : ℕ → ℝ) (a δ : ℝ) : Prop :=
  Tendsto (q ∘ N) atTop (𝓝 a) ∧ ∃ b : ℝ, a + δ ≤ b ∧ Tendsto (q ∘ M) atTop (𝓝 b)

theorem Split.no_limit {N M : ℕ → ℕ} {q : ℕ → ℝ} {a δ : ℝ}
    (h : Split N M q a δ) (hn : StrictMono N) (hm : StrictMono M) (p : 0 < δ) :
    ¬ ∃ b : ℝ, Tendsto q atTop (𝓝 b) := by
  rintro ⟨b,t⟩
  obtain ⟨u,c,k,v⟩ := h
  have l := tendsto_nhds_unique (t.comp hn.tendsto_atTop) u
  have r := tendsto_nhds_unique (t.comp hm.tendsto_atTop) v
  linarith

theorem Split.add {N M : ℕ → ℕ} {q y : ℕ → ℝ} {a b δ : ℝ}
    (h : Split N M q a δ) (hn : StrictMono N) (hm : StrictMono M)
    (t : Tendsto (fun n => y n - q n) atTop (𝓝 b)) :
    Split N M y (a+b) δ := by
  obtain ⟨u,c,k,v⟩ := h
  refine ⟨?_,c+b,by linarith,?_⟩
  · simpa only [Function.comp_def,add_sub_cancel] using u.add (t.comp hn.tendsto_atTop)
  simpa only [Function.comp_def,add_sub_cancel] using v.add (t.comp hm.tendsto_atTop)

abbrev Sea := Set (UnitAddTorus (Fin 2))
abbrev Statistic := Finset Z → ℝ

def gap (E : Sea) : ℝ := Sampling.weight (coeff (filled E)) horizontal / 20

def Test {E : Sea} (m : MeasurableSet E) (q : Statistic) : Prop :=
  q = SiteTrace.trace (sea m) variance ∨
  ∃ α : ℝ, 0 < α ∧ q = SiteTrace.trace (sea m) (entropy α)

theorem test_rule {E : Sea} (m : MeasurableSet E) {q : Statistic} (h : Test m q) :
    Nonempty (Rule q) := by
  rcases h with rfl | ⟨α,p,rfl⟩
  · exact ⟨OuterVariance.varianceRule (sea m)⟩
  exact ⟨TraceLimit.entropy_trace_rule (sea m) p⟩

variable {D : Set X} (bd : Bornology.IsBounded D)

def discrepancy (q : Statistic) (n : ℕ) := error q bd (n:ℝ) 0

def Universal (N M : ℕ → ℕ) : Prop :=
  ∀ {E : Sea} (m : MeasurableSet E) {q : Statistic}, Test m q →
    Split N M (discrepancy bd q) 0 (gap E)

/-- A fixed model admits a common pair of subsequences for variance and
all positive orders, even if the occupied set is only measurable. -/
theorem refine_scales {S : Finset (Patch (region D))} (A : Partition S)
    (op : IsOpen D) (sm : Smooth (region D)) {N M : ℕ → ℕ} (u : Scales bd N M) :
    ∃ n m : ℕ → ℕ, StrictMono n ∧ StrictMono m ∧ Universal bd n m := by
  obtain ⟨φ,k,t⟩ := RuleCompact.common op bd sm (BadLower.unit u.posm)
    (θ:=fun _ => 0) (fun _ => zero_cell)
  obtain ⟨f,hf,n⟩ := strictMono_subseq_of_tendsto_atTop u.largen
  obtain ⟨g,hg,m⟩ := strictMono_subseq_of_tendsto_atTop (u.largem.comp k.tendsto_atTop)
  refine ⟨N ∘ f,(M ∘ φ) ∘ g,n,m,?_⟩
  intro E me q h
  obtain ⟨r⟩ := test_rule me h
  obtain ⟨b,l⟩ := t q r
  refine ⟨?_,b,?_,l.comp hg.tendsto_atTop⟩
  · rcases h with rfl | ⟨α,p,rfl⟩
    · exact (BadLower.good_variance op sm u me).comp hf.tendsto_atTop
    exact (BadLower.good_entropy op sm u me p).comp hf.tendsto_atTop
  rw [zero_add]
  apply le_of_forall_pos_le_add
  intro ε p
  rw [← sub_le_iff_le_add]
  apply ge_of_tendsto l
  rcases h with rfl | ⟨α,a,rfl⟩
  · exact k.tendsto_atTop.eventually (BadLower.bad_variance A op sm u me p)
  exact k.tendsto_atTop.eventually (BadLower.bad_entropy A op sm u me a p)

theorem universal :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Smooth (region D) ∧ BadWindow.SmoothInfinite (region D) ∧
      ∃ N M : ℕ → ℕ, StrictMono N ∧ StrictMono M ∧ Universal bd N M := by
  obtain ⟨D,bd,op,conn,sm,si,N,M,u⟩ := BadTwo.scales
  obtain ⟨S,⟨A⟩⟩ := Continuum.GraphVariance.chart
    (D:=ColdFrame.window op.measurableSet bd) sm
  exact ⟨D,bd,op,conn,sm,si,refine_scales bd A op sm u⟩

#print axioms universal

end Lattice.BadUniversal
