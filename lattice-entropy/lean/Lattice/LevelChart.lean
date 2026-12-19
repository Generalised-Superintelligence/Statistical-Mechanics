module

public import Lattice.LevelLine
public import Lattice.LevelVolume
public import Lattice.LevelSurface
public import Lattice.LevelExchangeExists

/-!
# Energy coordinates from a regular periodic dispersion
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal
open Lattice.LevelBand
open scoped ENNReal RealInnerProductSpace
open Lattice.LevelDefs Continuum.ThresholdBand Continuum.ThresholdChart
open Continuum.SinhWindow (Surface)
open Lattice.LevelLineBase
namespace Lattice.LevelChart

variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}

abbrev lift (g : UnitAddTorus d → ℝ) := g ∘ Angular.wrap
abbrev Base (g : UnitAddTorus d → ℝ) := carrier (lift g)

structure Coordinates (g : UnitAddTorus d → ℝ) where
  ε : ℝ
  H : E d × ℝ → E d × ℝ
  exchange : Swap (lift g) ε H
  S : Continuum.SinhWindow.Surface (Base g ε) (EuclideanSpace ℝ d)
  derivative : ∀ x y, slope S y x = fderiv ℝ (lift g) (H (x.val,0)).1 (Angular.turn y)
  K : ℝ
  r : ℝ
  lower : 2 ≤ K
  finite : IsFiniteMeasure (LevelVolume.sigma H S.speed)
  chart : Chart volume (LevelVolume.sigma H S.speed) S g (ThresholdVariance.shift g) K r

/-- The surface measure uses a band of ambient points as labels.
The exchange involution at target energy zero projects each label to
the Fermi surface. Its Jacobian supplies the transverse density. -/
abbrev Coordinates.σ (a : Coordinates g) := LevelVolume.sigma a.H a.S.speed

instance (a : Coordinates g) : IsFiniteMeasure a.σ := a.finite

omit [Fintype d] in
theorem periodic (g : UnitAddTorus d → ℝ) : Periodic (lift g) :=
  fun x n => congrArg g (LevelVolume.wrap_periodic x n)

/-- Smoothness and regularity at the Fermi level suffice. No
parametrization or tubular-coordinate hypothesis is needed. -/
theorem exists_coordinates (hf : ContDiff ℝ ∞ (lift g))
    (reg : ∀ x, lift g x = 0 → fderiv ℝ (lift g) x ≠ 0) :
    Nonempty (Coordinates g) := by
  obtain ⟨ε,ep,H,h⟩ := LevelExchange.exists_swap hf (periodic g) reg
  obtain ⟨S,e,V,b,bound⟩ := LevelSurface.exists_surface hf (periodic g) reg h
  obtain ⟨K,k,ke,lip,line⟩ := LevelLine.lines hf h e b bound
  let r := min 1 ε / (2*K)
  have kp : 0 < K := by linarith
  have rp : 0 < r := by unfold r; positivity
  have small : K*r = min 1 ε / 2 := by unfold r; field_simp
  have m := WarmMoment.measurable_of_smooth hf
  obtain ⟨N,u⟩ := S.bounded
  have fin := LevelVolume.sigma_finite_of_swap h hf.continuous S.positive
    (le_max_left (0:ℝ) N) (fun x => (u x).trans (le_max_right _ _))
  refine ⟨⟨ε,H,h,S,e,K,r,k,fin,?_⟩⟩
  exact {
    regular := m
    shift := fun y => m.comp (measurable_id.add_const _)
    positive := rp
    small := small.le.trans (by gcongr; exact min_le_left _ _)
    outside := outside g ε
    compact := LevelVolume.outside_finite g ε
    away := LevelLine.away m ep ke (small.le.trans (by gcongr; exact min_le_right _ _)) lip
    point := LevelDefs.point H
    coordinate := coordinate h
    jac := jac H S.speed
    measurable := LevelLineBase.measurable h S.speed
    level := level h S.speed
    line := fun y _ => line y
    volume := LevelVolume.chart_volume m hf.continuous h S.valid S.positive
  }

#print axioms exists_coordinates

/-- The default circle volume and normalized Haar measure coincide
for period one. Use the latter in Fourier formulas. -/
def Coordinates.haarChart (a : Coordinates g) :
    Chart (Measure.pi (fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))
      a.σ a.S g (ThresholdVariance.shift g) a.K a.r := by
  have ev : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  simp_rw [← ev]
  exact a.chart

end Lattice.LevelChart
