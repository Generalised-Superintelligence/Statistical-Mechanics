module

public import Continuum.UnitaryTrace
public import Continuum.TraceReduction

/-!
# An operator and its spectral trace on the test class
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.SpectrumCount (Light)
open Continuum.OrthogonalJoin (embed)
open WithLp
open Continuum.Copies (Pair left right block)
open Continuum.Mixer (turn anti UnitaryMap)
open Continuum.RealResolvent (test price)
open Continuum.LogResolvent (ell)
open Continuum.VarianceResolvent (variance)
namespace Continuum.CutTrace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B U : H →L[ℂ] H} {F G : (ℝ → ℝ) → ℝ}

structure Profile (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  sum : ∀ {ι : Type u} (e : ι → ℝ), (∀ i, e i ∈ Icc (0:ℝ) 1) → Light e →
    Summable fun i => f (e i)

theorem resolvent {z : ℝ} (l : -1 < z) : Profile.{u} (test z) := by
  refine ⟨(TraceTests.resolvent l).zero,?_⟩
  intro ι e d p
  have s := AmbientTrace.summable p
  exact (SpectrumTrace.sum s d (TraceTests.resolvent l)
    (LogResolvent.test_finite (TraceTests.ordinary s d) l)).summable

theorem logarithm {z : ℝ} (l : -1 < z) : Profile.{u} (ell z) := by
  refine ⟨(TraceTests.logarithm l).zero,?_⟩
  intro ι e d p
  have s := AmbientTrace.summable p
  exact (SpectrumTrace.sum s d (TraceTests.logarithm l)
    (LogResolvent.log_finite (TraceTests.ordinary s d) l)).summable

theorem fluctuation : Profile.{u} variance := by
  refine ⟨TraceTests.variance.zero,?_⟩
  intro ι e d p
  have s := AmbientTrace.summable p
  exact (SpectrumTrace.sum s d TraceTests.variance
    (VarianceResolvent.finite (TraceTests.ordinary s d))).summable

theorem entropy {α : ℝ} (l : 0 < α) : Profile.{u} (Renyi.entropy α) :=
  ⟨(TraceTests.entropy l).zero,fun _ d p =>
    (TraceTests.formula (AmbientTrace.summable p) d p l).summable⟩

def Represents (A : H →L[ℂ] H) (F : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ s : Spectrum A, RankShift.Admissible s ∧
    ∀ f : ℝ → ℝ, Profile.{u} f → (∑' i, f (s.level i)) = F f

omit [CompleteSpace H] in
theorem spectrum (s : Spectrum A) (p : RankShift.Admissible s) :
    Represents A (fun f => ∑' i, f (s.level i)) := ⟨s,p,fun _ _ => rfl⟩

theorem unitary (u : UnitaryMap U) (p : Represents A F) : Represents (embed U A) F := by
  obtain ⟨s,v,h⟩ := p
  obtain ⟨w,k,e⟩ := UnitaryTrace.transport (Mixer.unit_inner u) s v
  exact ⟨w,k,fun f d => (e f d.zero).trans (h f d)⟩

theorem join (p : Represents A F) (q : Represents B G) : Represents (block A B) (F+G) := by
  obtain ⟨s,v,h⟩ := p
  obtain ⟨t,z,g⟩ := q
  obtain ⟨w,k,e⟩ := Copies.spectrum s t v z
  refine ⟨w,k,?_⟩
  intro f d
  rw [e f d.zero (d.sum _ (RankShift.levels s v) v.light)
    (d.sum _ (RankShift.levels t z) z.light),h f d,g f d]
  rfl

theorem isometry {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : H →L[ℂ] E) (h : ∀ x y, ⟪T x,T y⟫_ℂ = ⟪x,y⟫_ℂ)
    (p : Represents A F) : Represents (embed T A) F := by
  obtain ⟨s,v,d⟩ := p
  obtain ⟨w,k,e⟩ := UnitaryTrace.transport h s v
  exact ⟨w,k,fun f b => (e f b.zero).trans (d f b)⟩

end Continuum.CutTrace
