module

public import Continuum.PatchScale

/-!
# Power-saving mixed entropy for a sea with a quadratic tangent bound
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric InnerProductSpace
open scoped Classical ENNReal InnerProductSpace
open Continuum.TangentTiles (Accurate)
open Continuum.BallPartition (Local)
open Continuum.SlabSize (slab)
open scoped Pointwise
open Continuum.Band (Window)
open Continuum.WholeSpace (angular)
open Continuum.AngularBand (occupied)
open Continuum.ScaledMixed (scale)
open Continuum.PatchFlatness (Quadratic)
open Filter Topology
open Continuum.Rates (Scale Poly Rapid)
open Continuum.PatchGeometry (AtScale)
open Continuum.PatchScale (size count)
open Continuum.TangentTiles (Geometric)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.UniformMixed (Gap)
open Continuum.VarianceResolvent (variance)
namespace Continuum.QuadraticEstimate

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nontrivial E] {Γ : Window E} {C : ℝ}

theorem geometric (h : Quadratic Γ.region C) (c : 0 < C) : Geometric Γ := by
  obtain ⟨m,w⟩ := LocalPacking.overlap E
  apply PatchGeometry.assemble (m := m) w
  intro b ρ l k
  let d := Module.finrank ℝ E
  let r (i) := size d (ρ i)
  let N (i) := count m (r i)
  let L (i) := 4*(N i:ℝ)*r i
  let A := C*(2*Real.pi)
  let V := volume.real (ball (0:E) 1)
  let ε (i) := PatchFlatness.error E (A*(ρ i)⁻¹) (L i) (r i)
  have a : 0 < A := by unfold A; positivity
  have p (i : ℕ) : 1 ≤ r i := PatchScale.large d (l i)
  have u (i) := PatchScale.many m (p i)
  have z (i) : 0 < ρ i := zero_lt_one.trans_le (l i)
  have j (i) : 0 < A*(ρ i)⁻¹ := mul_pos a (inv_pos.mpr (z i))
  have v (i) := PatchFlatness.positive E (j i) (L i) (p i)
  have t := PatchScale.rapid d l k
  refine ⟨r,ε,N,t,?_,fun i => ⟨zero_lt_one.trans_le (p i),v i,(u i).1,(u i).2.1,?_⟩⟩
  · let B := 3*A*(16*((m:ℝ)+2))^2*(2:ℝ)^d*V
    refine (t.left (Rates.Poly.constant b B)).of_le (Eventually.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ ε i from v i)]
    exact PatchScale.cost a (show 0 ≤ V from measureReal_nonneg) (l i) (p i)
      (PatchScale.power d (l i)) m
  · have n : (0:ℝ) < N i := lt_of_lt_of_le (zero_lt_one.trans_le (p i)) (u i).2.1
    have f := zero_lt_one.trans_le (p i)
    exact PatchFlatness.local_estimate (DilatedTangent.scaled h (z i)) (j i)
      (by positivity) (p i)

theorem supports (h : Quadratic Γ.region C) (c : 0 < C) : MixedPower.Supports Γ :=
  TangentTiles.supports (geometric h c)

theorem mixed_entropy {D : Window E} {N δ α : ℝ} {n : ℕ}
    (h : Quadratic Γ.region C) (c : 0 < C) (b : PatchCover.Local n (frontier Γ.region))
    (d : Variation D N) (M : ℝ) (t : 0 < δ) (p : 0 < α) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {X Y Z : Window E} {r : ℝ}, Cuts D X Y Z → Variation X M →
        Variation Y M → Variation Z M → Gap X Y δ → 1 ≤ r →
        |(r^n)⁻¹ * mixed X Y Z (scale Γ r) (Renyi.entropy α) -
          (r^n)⁻¹ * mixed X Y Z (scale Γ r) variance * (Real.pi^2/6*(1+α⁻¹))| ≤ K*r^(-η) :=
  MixedPower.reduction (supports h c) b d M t p

end Continuum.QuadraticEstimate
