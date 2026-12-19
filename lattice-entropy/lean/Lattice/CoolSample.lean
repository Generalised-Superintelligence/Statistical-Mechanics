module

public import Lattice.CoolTrace

/-!
# Polynomial finite-size cost of cooling a sample
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid)
open Lattice.CropDrift (avgError mean abs_integrable constants)
open Lattice.Cooling (occupation valid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.SampleEstimate
open Lattice.EntropySampling (Observable)
open Lattice.CropRemainder (q m)
open Lattice.SlabResponse (Regular)
open Lattice.SampleRemainder (residual Sections)
open Continuum.Directions (Sphere)
open Continuum.Dilation (loss)
open Continuum.FirstVariation (variation)
open scoped ENNReal
open Lattice.SampleDirection (difference prediction variance)
open Lattice.Symbol (Occupation coeff hermitian)
open Lattice.FlowRelative (distance coeff_bound distance_nonneg)
namespace Lattice.CoolSample

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}

theorem volume_bound (bd : Bornology.IsBounded D) :
    ∃ K ≥ 0, ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell,
      1+((sites bd L θ).card:ℝ) ≤ K*L^Fintype.card d := by
  obtain ⟨R,h⟩ := bd.exists_norm_le
  let z := (volume (Metric.closedBall (0 : d → ℝ) (R+2))).toReal
  have u : 0 ≤ z := ENNReal.toReal_nonneg
  refine ⟨1+z,by positivity,?_⟩
  intro L hl θ hθ
  have p := zero_lt_one.trans_le hl
  have j : L/L^Fintype.card d*((sites bd L θ).card:ℝ) ≤ L*z :=
    CropTube.sample_card D bd h hl hθ
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc] at j
  rw [add_mul,one_mul]
  exact add_le_add (one_le_pow₀ hl) ((mul_le_mul_iff_right₀ p).mp j)

/-- A crude polynomial in the size suffices. It will only be applied
at an auxiliary scale much smaller than the thermal length. -/
theorem cost (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g)) (reg : Regular g 0)
    (hα : 0 < α) (bd : Bornology.IsBounded D) :
    ∃ p n K : ℝ, 0 < p ∧ 0 < n ∧ 0 ≤ K ∧ ∀ T : ℝ, 0 < T →
      ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell,
      |areaInv d L * (q mg 0 α 0 (sites bd L θ)-q mg 0 α T (sites bd L θ))| ≤ K*L^n*T^p := by
  obtain ⟨p,hp,C,hC,m⟩ := CoolTrace.joint (d:=d) hα
  obtain ⟨W,hW,h⟩ := SlabResponse.control hg reg
  obtain ⟨B,hB,b⟩ := volume_bound bd
  let n := 1+2*Fintype.card d
  refine ⟨p,(n:ℝ),C*B^2*W^p,hp.1,by unfold n;positivity,by positivity,?_⟩
  intro T ht L hl θ hθ
  have x := zero_lt_one.trans_le hl
  let A := sites bd L θ
  have u : |q mg 0 α T A-q mg 0 α 0 A| ≤
      C*(1+(A.card:ℝ))^2*distance (occupation g 0 T) (occupation g 0 0)^p :=
    m (valid mg 0 T) (valid mg 0 0) A
  have a : 0 ≤ areaInv d L := by unfold areaInv;positivity
  have w : areaInv d L ≤ L := div_le_self x.le (one_le_pow₀ hl)
  rw [abs_mul,abs_of_nonneg a,abs_sub_comm]
  have v := (mul_le_mul w u (abs_nonneg _) x.le)
  refine v.trans ?_
  have pow := Real.rpow_le_rpow (distance_nonneg ..) (h T ht) hp.1.le
  have r := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(A.card:ℝ)) (b L hl θ hθ) 2
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left r hC.le) pow (Real.rpow_nonneg (distance_nonneg ..) _)
      (by positivity)) x.le).trans_eq ?_
  rw [Real.mul_rpow hW ht.le,Real.rpow_natCast]
  unfold n
  rw [pow_add,pow_mul]
  ring

#print axioms cost

end Lattice.CoolSample
