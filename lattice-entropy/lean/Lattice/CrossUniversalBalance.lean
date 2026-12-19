module

public import Lattice.CrossBalance
public import Lattice.CrossCooling
public import Lattice.LevelCold
public import Lattice.CrossVariance
public import Lattice.CrossLeading

/-!
# Scale matching for the uniform cold crossover expansion
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped Classical Lattice.Symbol RealInnerProductSpace
open Continuum.Directions Continuum.SinhWindow Continuum.ThermalKernel
open Continuum.Dilation Continuum.Cosine Continuum.SpectralBody Continuum.FirstVariation
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GeometricExpansion Continuum.ThresholdBand
open Lattice.Atoms Lattice.Surface Lattice.Symbol Lattice.ColdVariance
open Lattice.Rescale Lattice.ConvexSample
namespace Lattice.CrossUniversal

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {P : Finset (Patch (region D))}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Surface X (EuclideanSpace ℝ d)) {g : UnitAddTorus d → ℝ} {K r : ℝ}

def coldPrediction (A : Partition P) (g : UnitAddTorus d → ℝ) (L : ℝ) : ℝ :=
  leading (LevelCold.normals σ s) (halfArea A) * log L +
    Lattice.VarianceArea.coefficient D (LevelCold.seaSet g) (halfArea A) (LevelCold.normals σ s)

def prediction (A : Partition P) (g : UnitAddTorus d → ℝ) (L T : ℝ) : ℝ :=
  coldPrediction σ s A g L - CrossPsi.psi σ s (loss volume (region D)) (L*T)

omit [Nonempty d] in
theorem psi_linear_bound (op : IsOpen D) (bnd : Bornology.IsBounded D) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ u, (s.speed u)⁻¹ ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, |CrossPsi.psi σ s (loss volume (region D)) r| ≤ C*r := by
  have fin : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet fin
  have m : Measurable (loss volume (region D)) := by
    rw [← funext (deficit_eq (Atoms.opened op).measurableSet fin)]
    exact (Continuum.Cosine.limit _).measurable
  have hD (x : EuclideanSpace ℝ d) : loss volume (region D) x ∈ Icc 0 (volume.real (region D)) :=
    ⟨measureReal_nonneg,measureReal_mono sdiff_subset fin.ne⟩
  refine ⟨2*volume.real (region D)*K*σ.real univ,by positivity,fun R hR => ?_⟩
  rw [abs_of_nonneg (CrossPsi.psi_nonneg σ s _ hD R)]
  exact CrossPsi.psi_bound σ s _ m hD measureReal_nonneg hR hK

/-- The area expression differs from the explicit cold crossover
prediction by a size-independent power of temperature. -/
theorem expression_bound (A : Partition P)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty) (smooth : Smooth (region D))
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) (T0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, ∀ T > 0, T ≤ T0 →
      |WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T L -
        prediction σ s A g L T| ≤ C*T^(1/4:ℝ) := by
  let α := leading (LevelCold.normals σ s) (halfArea A)
  let β := Lattice.VarianceArea.coefficient D (LevelCold.seaSet g) (halfArea A) (LevelCold.normals σ s)
  let Q := fun L T : ℝ => areaInv d L * Surface.average
    (if T=0 then LevelCooling.cold g else FermiDirac.fermi g T) (sites bnd L)
  let B := fun T : ℝ => Continuum.BoundaryMoment.integral (halfArea A)
    (LocalIncrement.increment (FermiDirac.fermi g T))
  let J := adjustment σ s (loss volume (region D)) (variation volume (region D))
  let ψ := CrossPsi.psi σ s (loss volume (region D))
  obtain ⟨C1,Ca,H,h1,_,_,u⟩ := CrossVariance.crossover σ s A op bnd ne smooth chart hk
  have hQ (L : ℝ) (hl : 1 ≤ L) (T : ℝ) (ht : 0 < T) :
      |Q L T-(B T+J (L*T))| ≤ C1/L^(1/3:ℝ) := by
    simpa only [Q,ite_eq_right ht.ne',B,J,WarmVariance.expression] using (u L hl T ht).1
  obtain ⟨M,model⟩ := ColdVariance.chosen_model A op bnd smooth
  obtain ⟨C2,h2,v⟩ := LevelCold.averaged_of_model chart hk op bnd model
  have hQ0 (L : ℝ) (hl : 1 ≤ L) :
      |Q L 0 - (α*log L+β)| ≤ C2/L^(1/3:ℝ) := by
    simpa only [Q,ite_true,LevelCooling.cold,LevelCold.seaSet,filled,α,β] using v L hl
  let C3 := 2 * volume.real D * LevelCooling.constant chart
  have h3 : 0 ≤ C3 := mul_nonneg (by positivity) (LevelCooling.constant_nonneg chart hk)
  have hshift (L : ℝ) (hl : 1 ≤ L) (T : ℝ) (ht : 0 < T) :
      |Q L T-Q L 0| ≤ C3*L*T := by
    simpa only [Q,ite_eq_right ht.ne',ite_true,C3] using
      CrossCooling.cooling_bound op bnd chart hk ht (zero_lt_one.trans_le hl)
  obtain ⟨C4,h4,hψ⟩ := psi_linear_bound σ s op bnd (by linarith : 0 ≤ K)
    (CrossLeading.speed_inverse_bound chart)
  have hJ (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      J x-J y = α*log (x/y)-(ψ x-ψ y) :=
    CrossLeading.spatial_difference chart A op bnd smooth hx hy
  let C := CrossBalance.constant C1 C2 C3 C4 T0
  have c : 0 ≤ C := by unfold C CrossBalance.constant; positivity
  refine ⟨C,c,fun L hl T ht ht0 => ?_⟩
  have h := CrossBalance.balance_independent (T0 := T0) (a := α) (b := β)
    (Q := Q) (B := B) (J := J) (ψ := ψ) h1 h2 h3 h4 hQ hQ0 hshift hψ hJ L hl T ht ht0
  exact h

end Lattice.CrossUniversal
