module

public import Continuum.MarkedWindows
public import Continuum.BoundaryControl

/-!
# Mixed entropy of actual Fourier compressions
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
open Continuum.MixedReduction (Criterion Controls Conclusion)
namespace Continuum.MixedWindow

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (D X Y Z Γ : Window E)

def combined := Band.union (Band.union X Y) Z

def mixed : Functional :=
  (Band.trace (combined X Y Z) Γ + Band.trace Z Γ) -
    (Band.trace (Band.union X Z) Γ + Band.trace (Band.union Y Z) Γ)

structure Cuts : Prop where
  inside : (combined X Y Z).region ⊆ D.region
  xy : Disjoint X.region Y.region
  xz : Disjoint X.region Z.region
  yz : Disjoint Y.region Z.region

variable {D X Y Z Γ}
variable {U : Dom D →L[ℂ] Dom D} {u : E → ℂ}
variable {α q k m A M η K V a c r B : ℝ}

theorem reduction (p : Criterion.{u} α q k m A M η K V) (d : Cuts D X Y Z)
    (j : Marker U (mask D X) (mask D Y) (mask D Z))
    (v : Cost (comm U (kernel D Γ)) q B) (s : 1 ≤ r)
    (h : |c| * (2*(2^q*B)) + |a| * (2+q⁻¹) ≤ M*Real.log (2+r))
    (t : Controls (mixed X Y Z Γ) a c r k m A) :
    Conclusion (mixed X Y Z Γ) a c r α k η K V := by
  have z : Z.region ⊆ D.region := fun _ h => d.inside (Or.inr h)
  have x : (Band.union X Z).region ⊆ D.region :=
    fun _ h => h.elim (fun b => d.inside (Or.inl (Or.inl b))) (fun b => z b)
  have y : (Band.union Y Z).region ⊆ D.region :=
    fun _ h => h.elim (fun b => d.inside (Or.inl (Or.inr b))) (fun b => z b)
  have w : mask D X + mask D Y + mask D Z = mask D (combined X Y Z) := by
    rw [MarkedWindows.union _ _ _ d.xy]
    exact MarkedWindows.union _ _ _ (Disjoint.union_left d.xz d.yz)
  have l := MarkedWindows.union D _ _ d.xz
  have b := MarkedWindows.union D _ _ d.yz
  unfold mixed at t ⊢
  refine MixedReduction.mixed p s j ?_ ?_ ?_ (SpatialMask.represents D Z Γ z) ?_ ?_ v h t
  · rw [l]; exact SpatialMask.bound _ _
  · rw [b]; exact SpatialMask.bound _ _
  · rw [w]; exact SpatialMask.represents _ _ _ d.inside
  · rw [l]; exact SpatialMask.represents _ _ _ x
  rw [b]; exact SpatialMask.represents _ _ _ y

theorem boundary (p : Criterion.{u} α q k m A M η K V) (d : Cuts D X Y Z)
    (f : Acts U u) (g : Measurable u) (n : ∀ x, ‖u x‖ = 1)
    (x : ∀ y ∈ X.region, u y = 1) (y : ∀ x ∈ Y.region, u x = -1)
    (b : BoundaryControl.Controls U q B)
    {ι : Type u} [Fintype ι] {v : ι → E}
    (l : ∀ p ∈ frontier Γ.region, ∃ i, dist p (v i) ≤ 1) (s : 1 ≤ r)
    (h : |c| * (2*(2^q*(B*(Fintype.card ι * UnitShell.weight D q)))) +
      |a| * (2+q⁻¹) ≤ M*Real.log (2+r))
    (t : Controls (mixed X Y Z Γ) a c r k m A) :
    Conclusion (mixed X Y Z Γ) a c r α k η K V :=
  reduction p d (MarkedWindows.marker _ _ _ _ f g n x y) (b Γ l) s h t

end Continuum.MixedWindow
