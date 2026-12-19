module

public import Lattice.WaveAverage

/-!
# Two Fourier moments control commutation with the generator
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
open Lattice.WaveAverage (int)
namespace Lattice.WaveMoments

universe v
variable {d : Type v} [Fintype d] {A B J : Operator (Grid d)}
    {w v : Grid d → ℝ} {F G : UnitAddTorus d → ℂ}
    {g s : UnitAddTorus d → ℝ} {T τ : ℝ}
variable {a K : ℝ} {k : UnitAddTorus d → UnitAddTorus d → ℂ}

/-- The support scale enters through this mass, the smoothing scale through the moments. -/
def mass (F : UnitAddTorus d → ℂ) := ∫ t, ‖F t‖^2
def second (F : UnitAddTorus d → ℂ) := ∫ t, (‖F t‖*‖t‖)^2
def size (F : UnitAddTorus d → ℂ) := ∫ t, ‖F t‖
def first (F : UnitAddTorus d → ℂ) := ∫ t, ‖F t‖*‖t‖

def Mixed (g : UnitAddTorus d → ℝ) (K : ℝ) : Prop :=
  ∀ x y r, |(g x-g (y+r)) - (g (x-r)-g y)| ≤ K*‖r‖*‖x-y-r‖

theorem row (h : Represents A k) (x : UnitAddTorus d) :
    Integrable (fun y => ‖k x y‖^2) := by
  obtain ⟨M,b⟩ := h.1
  have u := Continuum.FiniteKernel.row_finite volume b x
  simpa only [RCLike.norm_conj] using (memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u

theorem bound (h : Represents A k) (ha : 0 ≤ a) {c : ℝ}
    (u : ∀ x, energy volume k x ≤ c) (b : c ≤ a^2) : Bound A a := by
  obtain ⟨M,r⟩ := h.1
  apply WaveKernel.bound h ha
  refine le_trans (integral_mono (Continuum.FiniteKernel.energy_int volume volume r)
    (integrable_const c) u) ?_
  simpa using b

theorem variation (hT : 0 < T) (ht : 0 < τ) (h : Mixed g K) (x y r : UnitAddTorus d) :
    |delta T τ g x y r| ≤ slope T τ * (K*‖r‖*‖x-y-r‖) :=
  (WavePhase.lipschitz hT ht _ _).trans
    (mul_le_mul_of_nonneg_left (h x y r) (by unfold WavePhase.slope; positivity))

theorem pointwise (hT : 0 < T) (ht : 0 < τ) (h : Mixed g K) (G F : UnitAddTorus d → ℂ)
    (x y r : UnitAddTorus d) :
    ‖G r * (delta T τ g x y r:ℂ) / 2 * F (x-y-r)‖ ≤
      (slope T τ*K * (‖G r‖*‖r‖)) * (‖F (x-y-r)‖*‖x-y-r‖) := by
  rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ ‖G r‖ * |delta T τ g x y r| * ‖F (x-y-r)‖ := by
      gcongr; exact div_le_self (by positivity) (by norm_num)
    _ ≤ ‖G r‖ * (slope T τ * (K*‖r‖*‖x-y-r‖)) * ‖F (x-y-r)‖ := by
      gcongr; exact variation hT ht h x y r
    _ = _ := by ring

theorem commute (hT : 0 < T) (ht : 0 < τ) (cg : Continuous g) (hK : 0 ≤ K) (h : Mixed g K)
    (f : Plan w F) (b : Plan v G) (u : Acts B v) (j : Represents J (kernel T τ g F))
    (ha : 0 ≤ a) (m : (slope T τ*K*first G)^2 * second F ≤ a^2) :
    Bound (J*B-B*J) a := by
  have r := WaveGenerator.mixed hT ht cg f b u j
  have fc := WavePacket.smooth f
  have gc := WavePacket.smooth b
  let U (t : UnitAddTorus d) := slope T τ*K*(‖G t‖*‖t‖)
  let V (t : UnitAddTorus d) := ‖F t‖*‖t‖
  have cu : Continuous U := by unfold U;fun_prop
  have cv : Continuous V := by unfold V;fun_prop
  have pos : ∀ t, 0 ≤ U t := by intro t;unfold U WavePhase.slope; positivity
  refine bound r ha (fun x => ?_) m
  rw [first,← integral_const_mul,second]
  apply WaveAverage.shifted cu pos cv x (row r x)
  intro y
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact norm_integral_le_of_norm_le (int (by fun_prop))
    (ae_of_all _ (pointwise hT ht h G F x y))

#print axioms commute

end Lattice.WaveMoments
