module

public import Lattice.BoxSaving

/-!
# Power saving for the packed phase residual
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
open Lattice.WaveMoments (mass size first second Mixed)
open Lattice.LevelCooling (tail tail_range)
open Lattice.FlowLogistic (p)
open Lattice.WaveThermal (Modulus step Profile)
open Lattice.WaveCone (Transverse near)
open scoped ContDiff
open Lattice.WaveDisjoint (residual envelope penalty)
open Lattice.WavePacket (On poly)
open scoped Pointwise
open Lattice.BoxSeries (block multiplier)
open Lattice.BoxSmooth (smooth wave cover)
open Lattice.PropagationSmooth (cube)
open Continuum.WavePrice (logWeight)
open Continuum.RealResolvent (price)
open Continuum.SquareFTC (unit)
open Lattice.TiltInputs (tag Separator Smoothed)
open Lattice.TiltProfile (Level logProfile)
open Lattice.WaveData (Cut Approx)
open Lattice.BoxProfiles (field)
open Lattice.BoxScreen (Gap screen width)
open Lattice.BoxQuiet (Stable Same)
open Lattice.BoxApprox (constant Rates make)
open Lattice.WaveData (scale)
open Lattice.WaveEdge (rowCost)
open Lattice.BoxMetrics (Summary)
open Lattice.BoxScale (Sizes)
open Lattice.BoxEnergy (Cold)
open Lattice.WaveData (toll motion)
open Lattice.BoxSaving (target)
namespace Lattice.BoxResidual

universe v
variable {d : Type v} [Fintype d] {F G : UnitAddTorus d → ℂ}
    {r H R Q x T τ ρ a K : ℝ}
variable {N : ℕ}

def volumeScale (d : Type v) [Fintype d] (r x a : ℝ) :=
  constant d * r^Fintype.card d / x^4 * a^2

def variation (d : Type v) [Fintype d] := (232*(Fintype.card d:ℝ))^2

def budget (d : Type v) [Fintype d] (ρ : ℝ) := 2+(2*variation d+1/ρ^2)

def cost (d : Type v) [Fintype d] (K ρ : ℝ) :=
  (18*K*budget d ρ + 36/ρ^2)*constant d

theorem mass_le (s : Sizes (Fintype.card d) r H R Q x) (f : Rates F R H a) :
    mass F / Q ≤ volumeScale d r x a := by
  have p := (BoxScale.bounds s).2.1
  refine (div_le_div_of_nonneg_right (BoxSaving.mass_bound s f) p.le).trans_eq ?_
  unfold volumeScale
  field_simp

theorem second_le (s : Sizes (Fintype.card d) r H R Q x) (f : Rates F R H a) :
    second F ≤ volumeScale d r x a := by
  have p := (BoxScale.bounds s).2.1
  have q := zero_le_one.trans (BoxApprox.large d)
  have z := BoxScale.cap s
  have pr := p.trans_le z
  have b : Q^2 ≤ r^2 := pow_le_pow_left₀ p.le z _
  have e := BoxSaving.second_bound s f
  have u : constant d * r^Fintype.card d * Q*a^2/r^2 ≤ volumeScale d r x a := by
    calc
      _ ≤ constant d * r^Fintype.card d * Q*a^2/Q^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) b
      _ = constant d * r^Fintype.card d / Q * a^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (by positivity) (pow_pos (BoxScale.bounds s).1 _) (BoxScale.large s)) (sq_nonneg _)
  exact e.trans u

theorem movement (s : Sizes (Fintype.card d) r H R N x) (b : Cold T τ ρ r N x)
    (f : Rates F R H a) :
    motion d (29*R) ρ τ N F ≤ variation d * volumeScale d r x a := by
  have u := BoxEnergy.span_product s b
  have mf : 0 ≤ mass F := integral_nonneg fun _ => sq_nonneg _
  have v : 0 ≤ variation d := sq_nonneg _
  calc
    _ = variation d * ((R*((N:ℝ)*(3*τ/ρ)))^2 * mass F) := by
      unfold motion variation WaveCone.span; ring
    _ ≤ variation d * ((1/(N:ℝ))*mass F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u mf) v
    _ ≤ _ := by rw [one_div,← div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (mass_le s f) v

theorem packing (s : Sizes (Fintype.card d) r H R N x) (b : Cold T τ ρ r N x)
    (f : Rates F R H a) :
    WavePacking.budget F ρ N (motion d (29*R) ρ τ N F) ≤ budget d ρ * volumeScale d r x a := by
  have m := mul_le_mul_of_nonneg_left (mass_le s f) (by norm_num : (0:ℝ) ≤ 2)
  have t := mul_le_mul_of_nonneg_left (movement s b f) (by norm_num : (0:ℝ) ≤ 2)
  have v := div_le_div_of_nonneg_right (second_le s f) (sq_nonneg ρ)
  unfold WavePacking.budget budget
  rw [mul_div_assoc]
  refine (add_le_add m (add_le_add t v)).trans_eq ?_
  ring

theorem residue (s : Sizes (Fintype.card d) r H R N x) (b : Cold T τ ρ r N x)
    (hk : 0 ≤ K) (ha : 1 ≤ a) (f : Rates F R H a) :
    WavePacking.total F K ρ T τ N (motion d (29*R) ρ τ N F) ≤ cost d K ρ * target d r x a := by
  obtain ⟨p,q,l,_,_⟩ := BoxScale.bounds s
  have c := zero_le_one.trans (BoxApprox.large d)
  have v := b.reg
  have u := b.pos
  have w := BoxEnergy.positive s b
  have t := BoxEnergy.width s b
  have y : 0 ≤ budget d ρ := by unfold budget variation;positivity
  have e : 0 ≤ volumeScale d r x a := by unfold volumeScale;positivity
  have m : 0 ≤ mass F := integral_nonneg (fun _ => sq_nonneg _)
  have j : 0 ≤ cost d K ρ := by unfold cost;positivity
  let V := volumeScale d r x a
  have h₁ : 9 * (K*(T+τ)) * WavePacking.budget F ρ N (motion d (29*R) ρ τ N F) ≤
      9*(K*(2*x^2/r))*(budget d ρ * V) := by
    exact (mul_le_mul_of_nonneg_left (packing s b f)
      (by positivity : 0 ≤ 9*(K*(T+τ)))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t hk) (by norm_num))
        (mul_nonneg y e))
  have h₂ : 9*((T+τ)/ρ)^2 * mass F ≤
      9*((2*x^2/r)/ρ)^2 * (constant d*(r^Fintype.card d /x^4)*a^2) * ((N:ℝ)/r) * r := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right t v.le) 2)
      (by norm_num : (0:ℝ) ≤ 9)) (BoxSaving.mass_bound s f) m (by positivity)).trans_eq ?_
    field_simp
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (BoxEnergy.mass_comparison s) (show 0 ≤
      9*((2*x^2/r)/ρ)^2 * (constant d*(r^Fintype.card d/x^4)*a^2) by positivity))
        (zero_le_one.trans l)
  refine (add_le_add h₁ (h₂.trans h₃)).trans ?_
  calc
    _ = cost d K ρ * (r^Fintype.card d/r/x^2*a^2) := by
      unfold V volumeScale cost
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide : 2 ≤ 4)) (by positivity)) j

#print axioms residue

end Lattice.BoxResidual
