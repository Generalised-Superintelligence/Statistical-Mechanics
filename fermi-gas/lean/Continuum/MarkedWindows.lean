module

public import Continuum.SpatialMask

/-!
# Disjoint masks and the spatial phase switch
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
open Continuum.CutTrace (Represents)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
open Continuum.MixedReduction (Functional)
open Continuum.OrthogonalJoin (embed)
open scoped Pointwise
open Continuum.Band (Window Dom kernel move diff data)
open Continuum.Mixer (UnitaryMap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (pad mark)
open Continuum.SpatialMask (mask acts)
open Continuum.PhaseSwitch (Marker)
namespace Continuum.MarkedWindows

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (D X Y Z Γ : Window E)

theorem union (p : Disjoint X.region Y.region) :
    mask D X + mask D Y = mask D (Band.union X Y) := by
  apply Multipliers.unique _ (acts D (Band.union X Y))
  refine Multipliers.congr (Multipliers.add (acts D X) (acts D Y)) (ae_of_all _ fun x => ?_)
  have v : (Band.union X Y).region = X.region ∪ Y.region := rfl
  rw [v]
  by_cases a : x ∈ X.region
  · have b := Set.disjoint_left.mp p a
    simp [mark,a,b]
  by_cases b : x ∈ Y.region <;> simp [mark,a,b]

theorem constant {T : Dom D →L[ℂ] Dom D} {u : E → ℂ} {z : ℂ}
    (h : Acts T u) (k : ∀ x ∈ X.region, u x = z) :
    T ∘L mask D X = z • mask D X := by
  apply Multipliers.unique _ (Multipliers.scale (acts D X) z)
  refine Multipliers.congr (Multipliers.product h (acts D X)) (ae_of_all _ fun x => ?_)
  by_cases a : x ∈ X.region
  · simp [mark,a,k x a]
  simp [mark,a]

theorem commute {T : Dom D →L[ℂ] Dom D} {u : E → ℂ}
    (h : Acts T u) : T ∘L mask D X = mask D X ∘L T := by
  have e := Multipliers.product (acts D X) h
  rw [mul_comm] at e
  exact Multipliers.unique (Multipliers.product h (acts D X)) e

theorem marker {T : Dom D →L[ℂ] Dom D} {u : E → ℂ} (h : Acts T u) (m : Measurable u)
    (n : ∀ p, ‖u p‖ = 1) (x : ∀ p ∈ X.region, u p = 1) (y : ∀ p ∈ Y.region, u p = -1) :
    Marker T (mask D X) (mask D Y) (mask D Z) := by
  have r := constant D X h x
  have s := constant D Y h y
  rw [one_smul] at r
  have e : T ∘L mask D Y = -mask D Y := by
    rw [s]
    apply ContinuousLinearMap.ext
    intro f
    rw [smul_apply,neg_one_smul,neg_apply]
  exact ⟨Multipliers.unitary h m n,fun f => DFunLike.congr_fun r f,
    fun f => DFunLike.congr_fun e f,
    fun f => DFunLike.congr_fun ((commute D X h).symm.trans r) f,
    fun f => DFunLike.congr_fun ((commute D Y h).symm.trans e) f,
    fun f => DFunLike.congr_fun (commute D Z h) f⟩

end Continuum.MarkedWindows
