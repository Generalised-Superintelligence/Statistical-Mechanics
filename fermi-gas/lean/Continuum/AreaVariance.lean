module

public import Continuum.VarianceBudget
public import Continuum.ScaledMixed

/-!
# A uniform area bound for the mixed number variance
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
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.VarianceResolvent (variance)
namespace Continuum.AreaVariance

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)
variable {D X Y Z Γ}
variable {U : Dom D →L[ℂ] Dom D} {u : E → ℂ}

theorem estimate {q B : ℝ} (a : 0 < q) (q₁ : q ≤ 1) (d : Cuts D X Y Z)
    (j : Marker U (mask D X) (mask D Y) (mask D Z))
    (v : Cost (comm U (kernel D Γ)) q B) (c : ℝ) :
    |c*mixed X Y Z Γ variance| ≤ |c| * (2*(2^q*B)) := by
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
  unfold mixed
  refine VarianceBudget.bound j ?_ ?_ ?_ (SpatialMask.represents D Z Γ z) ?_ ?_ a q₁ v c
  · rw [l]; exact SpatialMask.bound _ _
  · rw [b]; exact SpatialMask.bound _ _
  · rw [w]; exact SpatialMask.represents _ _ _ d.inside
  · rw [l]; exact SpatialMask.represents _ _ _ x
  rw [b]; exact SpatialMask.represents _ _ _ y

theorem area (D Γ : Window E) {n : ℕ} {δ : ℝ}
    (b : PatchCover.Local n (frontier Γ.region)) (d : 0 < δ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {X Y Z : Window E} {r : ℝ}, Cuts D X Y Z → Gap X Y δ → 1 ≤ r →
      |(r^n)⁻¹ * mixed X Y Z (scale Γ r) variance| ≤ F := by
  obtain ⟨B,k,c⟩ := ScaledMixed.commutator D Γ b d (q := 1/2) (by norm_num) (by norm_num)
  refine ⟨2*(2^((1:ℝ)/2)*B),by positivity,?_⟩
  intro X Y Z r h g a
  obtain ⟨f,T,m,l,x,y,j,_,v⟩ := c X.region
    (fun _ i => h.inside (Or.inl (Or.inl i))) Y.region
    (fun _ i => h.inside (Or.inl (Or.inr i))) g
  have t := MarkedWindows.marker _ _ _ Z j m l x y
  refine (estimate (q := 1/2) (by norm_num) (by norm_num) h t (v r a) _).trans ?_
  have u : 0 < r := zero_lt_one.trans_le a
  rw [abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

end Continuum.AreaVariance
