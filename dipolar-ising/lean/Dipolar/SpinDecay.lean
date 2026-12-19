module

public import Dipolar.SpinProbe
public import Dipolar.ThermalInput

/-!
# One summable kernel for every phase and area cutoff

The kernel has summable rows for the covariance test and summable
columns for changes of the domain. It is independent of the limiting
choice of exchange within the pressure strips.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.CellHamiltonian Dipolar.ThermalInput
open Dipolar.CellMixing Dipolar.SpinProbe
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Mixing
open Thermal.KernelMixing Thermal.SpatialCharge
open scoped Classical
namespace Dipolar.SpinDecay

variable {O : OrbitPair} {β w : ℝ} {z : ℕ → ℝ}
variable {c : O.Setup} {v : 0 ≤ β} {D : Finset Site}

def envelope (c : O.Setup) (v : 0 ≤ β) :=
  (Feedback.solution (FenceRange.reachMatrix (alphabet c) (β * price c))
    (SpatialSuppression.field (tables c v).v (tables c v).r)).1

variable (b : CellTest.Estimates (tables c v))
variable (r : TunedStrip.Roots (CellTest.data (tables c v)) z w)

include b in
theorem mass : MatrixMass.Bound (envelope c v) (3*StripStep.η (CellTest.data (tables c v))) :=
  (Feedback.finite (CellMixing.resolves b)).1

def kernel (b : CellTest.Estimates (tables c v)) : Kernel Plane where
  w i j := 6 * envelope c v (point i) (point j)
  nonneg i j := mul_nonneg (by norm_num) ((mass b).nn _ _)
  finite i := ((MatrixMass.rows (mass b) (point i)).comp_injective point.injective).mul_left _

theorem cost_eq (S T : Finset Plane) :
    cost (kernel b) S T = 6 * ∑ i ∈ sites S, ∑ j ∈ sites T, envelope c v i j := by
  simp only [cost,kernel,sites,sum_map,mul_sum,Equiv.toEmbedding_apply,AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv]

include b r in
theorem control (q : O.Label) (D : Finset Site) (n : ℕ) :
    Controlled (kernel b) (law (weights c β w) q (n+1) D) := by
  obtain ⟨R,e,p⟩ := realize b r q D n
  let P := weights c β w
  let G := CellGas.model P q R (n+1)
  have a := StaticField.absent (fields c v w).main (CellChannels.short (fields c v w))
    (tables c v).m G (CellGas.mark P) D
  intro S T f g hf hg _
  have d := SpatialCharge.spatial (sites T) (CellMixing.resolves b) p
    (show 0 ≤ 2*‖g‖ by positivity)
  have k := Reveal.decay d a (oscillation hg P) (localize hf P) (bounded f)
  rw [Mixing.cov,mul_comm (means _ f),show f*g = g*f from mul_comm _ _,← Mixing.cov,
    covariance e,cost_eq]
  refine k.trans (le_of_eq ?_)
  change 3*‖f‖ * (∑ i ∈ sites S, 2*‖g‖ * ∑ j ∈ sites T, envelope c v i j) = _
  rw [← mul_sum]
  ring

include b r in
theorem remove (q : O.Label) (D A : Finset Site) (n : ℕ)
    {T : Finset Plane} {g : Test Plane} (hg : LocalOn T g) :
    |means (law (weights c β w) q (n+1) D) g -
      means (law (weights c β w) q (n+1) (D \ A)) g| ≤
    2*‖g‖ * ∑ i ∈ A, ∑ j ∈ sites T, envelope c v i j := by
  obtain ⟨R,e,p⟩ := realize b r q D n
  let P := weights c β w
  let G := CellGas.model P q R (n+1)
  have a := StaticField.absent (fields c v w).main (CellChannels.short (fields c v w))
    (tables c v).m G (CellGas.mark P) D
  have d := SpatialCharge.spatial (sites T) (CellMixing.resolves b) p
    (show 0 ≤ 2*‖g‖ by positivity)
  rw [SpinProbe.mean e,SpinProbe.mean (sdiff_subset.trans e),mul_sum]
  exact SpatialDeletion.remove d a (oscillation hg P) A

include b r in
theorem compare (q : O.Label) (D E : Finset Site) (n : ℕ)
    {T : Finset Plane} {g : Test Plane} (hg : LocalOn T g) :
    |means (law (weights c β w) q (n+1) D) g - means (law (weights c β w) q (n+1) E) g| ≤
    2*‖g‖ * ∑ i ∈ D \ E, ∑ j ∈ sites T, envelope c v i j +
    2*‖g‖ * ∑ i ∈ E \ D, ∑ j ∈ sites T, envelope c v i j := by
  have x := remove b r q D (D \ E) n hg
  have y := remove b r q E (E \ D) n hg
  rw [show D \ (D \ E) = D ∩ E by ext; simp] at x
  rw [show E \ (E \ D) = D ∩ E by ext; simp; tauto,abs_sub_comm] at y
  exact (abs_sub_le _ _ _).trans (add_le_add x y)

end Dipolar.SpinDecay
