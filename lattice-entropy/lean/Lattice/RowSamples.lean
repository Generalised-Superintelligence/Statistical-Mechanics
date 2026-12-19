module

public import Lattice.RowGap
public import Lattice.BadLimits

/-!
# One spatial cut and two sequences chosen before the Fermi sea
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff
open Lattice.Atoms (region vec)
open Lattice.Crystal (crossings)
open Lattice.ConvexSample (sites)
open Lattice.BadAlternation (Z X)
open Lattice.Rescale (areaInv)
open Lattice.RootLayer (Layer)
open Lattice.LayerPair (rate)
open Lattice.LayerExit (Joint)
open Lattice.CoolCriterion (exits)
open Lattice.ColdVariance (halfArea)
open Lattice.BadUniversal (Sea Statistic Test Split discrepancy)
open Lattice.BadLower (defect real_large)
open Lattice.BadTranslate (zero_cell)
open Lattice.RowRate (Spaced)
open Lattice.RowMarginal (terms spread)
open Lattice.Sampling (weight volumeLoss)
open Lattice.Symbol (coeff filled sea projection)
open Lattice.LayerTransfer (variance)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Continuum.Directions (width)
open Lattice.RowGap (gap scale)
namespace Lattice.RowSamples

variable {D : Set X} {bd : Bornology.IsBounded D} {N M : ℕ → ℕ}
    {S : Finset (Patch (region D))} {A : Partition S}

/-- The patterns, the entropy limits and the uniform lower bound all
refer to the same two sequences of integer dilations. -/
structure Pair (bd : Bornology.IsBounded D) (A : Partition S) (N M : ℕ → ℕ) : Prop where
  first : StrictMono N
  second : StrictMono M
  pos : ∀ i, 0 < M i
  spaced : Spaced bd M
  accurate : ∀ h, exits bd (area A) (scale N) (fun _ => 0) h 0
  joint : ∃ (f : RootNormal.Field D) (σ : Measure (Layer (Fin 2))),
    Joint bd A (scale M) (fun _ => 0) f σ
  cold : ∀ {E : Sea} (m : MeasurableSet E) {q : Statistic}, Test m q →
    Split N M (discrepancy bd q) 0 (gap E)

theorem refine_pair (A : Partition S) (op : IsOpen D) (ne : D.Nonempty)
    (sm : Smooth (region D)) (u : RowTurns.Scales bd N M) :
    ∃ a b, Pair bd A a b := by
  obtain ⟨φ,k,t⟩ := RuleCompact.common op bd sm (BadLower.unit u.posm)
    (θ:=fun _ => 0) (fun _ => zero_cell)
  obtain ⟨l,h,n⟩ := strictMono_subseq_of_tendsto_atTop u.largen
  obtain ⟨g,z,m⟩ := strictMono_subseq_of_tendsto_atTop (u.largem.comp k.tendsto_atTop)
  obtain ⟨f⟩ := RootNormal.select bd sm
  obtain ⟨a,σ,w,r⟩ := LayerExit.joint A op bd ne sm (real_large m.tendsto_atTop)
    (θ:=fun _ => 0) (fun _ => zero_cell) f
  let b := ((M ∘ φ) ∘ g) ∘ a
  have ps : ∀ j, 0 < b j := fun _ => u.posm _
  have s : Spaced bd b := RowRate.select u ((k.comp (z.comp w)).tendsto_atTop)
  have r' : Joint bd A (scale b) (fun _ => 0) f σ := r
  refine ⟨N ∘ l,b,n,m.comp w,ps,s,?_,⟨f,σ,r'⟩,?_⟩
  · intro i
    exact (RowGap.zero A op sm u i).comp h.tendsto_atTop
  intro E me q v
  obtain ⟨rule⟩ := BadUniversal.test_rule me v
  obtain ⟨c,y⟩ := t q rule
  have tm : Tendsto (discrepancy bd q ∘ b) atTop (𝓝 c) := y.comp (z.comp w).tendsto_atTop
  refine ⟨?_,c,?_,tm⟩
  · rcases v with rfl|⟨α,p,rfl⟩
    · exact (BadLower.good_variance op sm u.toScales me).comp h.tendsto_atTop
    exact (BadLower.good_entropy op sm u.toScales me p).comp h.tendsto_atTop
  rw [zero_add]
  exact RowGap.lower s ps r' op sm (m.comp w).tendsto_atTop me v tm

theorem fixed :
    ∃ D : Set X, ∃ bd : Bornology.IsBounded D, IsOpen D ∧ IsConnected D ∧
      Smooth (region D) ∧ BadWindow.SmoothInfinite (region D) ∧
      ∃ S : Finset (Patch (region D)), ∃ A : Partition S, ∃ N M, Pair bd A N M := by
  obtain ⟨D,bd,op,conn,sm,si,N,M,u⟩ := RowTurns.scales
  obtain ⟨S,⟨A⟩⟩ := Continuum.GraphVariance.chart
    (D:=ColdFrame.window op.measurableSet bd) sm
  exact ⟨D,bd,op,conn,sm,si,S,A,refine_pair A op conn.nonempty sm u⟩

variable (p : Pair bd A N M)

include p

theorem transfer {E : Sea} (m : MeasurableSet E) {q : Statistic} (t : Test m q) (s a : ℝ)
    (limit : Tendsto (fun L : ℝ => areaInv (Fin 2) L * ShiftTrace.mean q (sites bd L) -
      (s*Real.log L + a)) atTop (𝓝 0)) :
    Split N M (BadLimits.corrected bd q s) a (gap E) := by
  have z := (limit.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).add_const a
  have r : Tendsto (fun n => BadLimits.corrected bd q s n - discrepancy bd q n) atTop
      (𝓝 a) := by
    rw [zero_add] at z
    apply z.congr
    intro n
    simp only [Function.comp_apply,BadLimits.corrected,BadLimits.plane,discrepancy,SamplingFloor.error]
    ring
  simpa only [zero_add] using (p.cold m t).add p.first p.second r

/-- One lower bound applies to all cooling schedules and both definitions
of the boundary trace. The limiting cost is independent of the schedule. -/
theorem cooling (op : IsOpen D) (ne : D.Nonempty) (sm : Smooth (region D))
    {g : UnitAddTorus (Fin 2) → ℝ} (mg : Measurable g)
    (hg : ContDiff ℝ ∞ (LevelChart.lift g)) (reg : SlabResponse.Regular g 0)
    (x : LevelChart.Coordinates g) {a : ℝ → ℝ} (test : CrystalDefect.Test a) :
    ∃ b : ℝ, gap (Cooling.seaSet g 0) ≤ b ∧
      ∀ {T : ℕ → ℝ} {Q : ℕ → Finset Z → ℝ}, (∀ i, 0 ≤ T i) →
        Tendsto T atTop (𝓝 0) → (∀ i, CrystalTrace.Observable (Cooling.valid mg 0 (T i)) a (Q i)) →
        Tendsto (CrystalDefect.error bd x (area A) a (scale N) T (fun _ => 0) Q) atTop (𝓝 0) ∧
        Tendsto (CrystalDefect.error bd x (area A) a (scale M) T (fun _ => 0) Q) atTop (𝓝 b) := by
  obtain ⟨f,σ,j⟩ := p.joint
  have w := EdgeLaw.smooth mg hg reg x A op bd ne sm
  obtain ⟨r⟩ := CrystalIncrement.exists_insertion mg test
  have v := j.traces mg hg reg x
  have b := (CrystalIncrement.compare v w hg j.pairs (real_large p.second.tendsto_atTop)
    (fun _ => zero_cell) test r).2.1
  have c := RowGap.comparison p.spaced p.pos j (Cooling.sea_meas mg 0)
  refine ⟨_,c.trans b,?_⟩
  intro T Q s t o
  have l := CrystalDefect.result hg w test (real_large p.first.tendsto_atTop) s t
    (θ:=fun _ => 0) (fun _ => zero_cell) o
  exact ⟨l.agrees.mpr (fun h _ => p.accurate h),CrystalIncrement.limit v hg test s t o r⟩

#print axioms fixed
#print axioms cooling

end Lattice.RowSamples
