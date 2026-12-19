module

public import Lattice.FlowVariance
public import Continuum.ResponseTransfer

/-!
# From correlation estimates to a logarithmic trace estimate on the lattice
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.LogResolvent (ell)
open Continuum.CutTrace (Represents)
open Continuum.PencilBound (Effect)
open Continuum.LogPotential (potential)
open Continuum.SquareFTC (unit)
open Lattice.Symbol
open Lattice.FlowHessian Lattice.CropBox Lattice.FlowVariance
open Continuum.SquareAverage (avg)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (model attenuation)
open Continuum.MixedReduction (Controls Conclusion)
namespace Lattice.FlowResponse

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {X Y Z : Finset (Grid d)}
    {c z e : ℝ}

def pair (ha : Occupation a) (X Y Z : Finset (Grid d)) (z u t : ℝ) : ℂ :=
  Complex.ofReal (current (Gram.vector ha) X Y Z z u t)

theorem regular_frame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Grid d → H) (e : Effect (frame v (X ∪ (Y ∪ Z))))
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (hz : -1 < z) :
    ContinuousOn (fun p : ℝ × ℝ => Complex.ofReal (current v X Y Z z p.1 p.2)) (unit ×ˢ unit) := by
  have w : ContinuousOn (fun p : ℝ × ℝ => dressed v X Y Z z p.1 p.2) (unit ×ˢ unit) := by
    unfold dressed
    apply Continuum.ResolventPath.regular (by fun_prop)
    intro p hp
    exact Continuum.PencilBound.invertible
      (pencil_effect v xy xz yz e hp.1 hp.2) hz
  unfold current
  fun_prop

theorem regular (ha : Occupation a)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (hz : -1 < z) :
    ContinuousOn (fun p : ℝ × ℝ => pair ha X Y Z z p.1 p.2) (unit ×ˢ unit) :=
  regular_frame (Gram.vector ha) (effect_of_represents (site ha _)) xy xz yz hz

theorem average (ha : Occupation a) (c : ℝ)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (hz : -1 < z) :
    avg (fun p => c • ((z^2:ℝ) • pair ha X Y Z z p.1 p.2)) =
      -Complex.ofReal (c * mixed (SiteTrace.trace ha (ell z)) X Y Z) := by
  rw [FlowHessian.identity ha xy xz yz hz,mul_neg,Complex.ofReal_neg,neg_neg]
  simp only [pair,avg,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]

theorem reference (a : UnitAddTorus d → ℝ) (c : ℝ)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (hz : -1 < z) :
    avg (fun p => c • model z p.1 p.2 (overlap a X Y : ℂ)) =
      -Complex.ofReal (c * mixed (Surface.excess a) X Y Z * ((Real.log (1+z))^2/2)) := by
  have h := Continuum.SeparableResponse.average hz (overlap a X Y : ℂ)
  unfold avg at h ⊢
  simp only [intervalIntegral.integral_smul,h]
  rw [FlowVariance.formula a xy xz yz]
  simp only [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

theorem estimate (ha : Occupation a)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (hz : -1 < z)
    (w : ∀ u ∈ unit, ∀ t ∈ unit,
      ‖c • (pair ha X Y Z z u t - attenuation z u t • (overlap a X Y : ℂ))‖ ≤ e) :
    |c * mixed (SiteTrace.trace ha (ell z)) X Y Z -
      c * mixed (Surface.excess a) X Y Z * ((Real.log (1+z))^2/2)| ≤ z^2 * e := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← norm_neg,neg_sub',
    ← average ha c xy xz yz hz,← reference a c xy xz yz hz]
  refine Continuum.SquareAverage.error ((continuousOn_const (c := c)).smul
    ((continuousOn_const (c := z^2)).smul (regular ha xy xz yz hz))) ((continuousOn_const (c := c)).smul
      (Continuum.SeparableResponse.regular hz (overlap a X Y : ℂ))) ?_
  intro u hu t ht
  dsimp only
  rw [Continuum.SeparableResponse.product,← smul_sub,← smul_sub,smul_comm c (z^2),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (w u hu t ht) (sq_nonneg _)

def Flat (ha : Occupation a) (X Y Z : Finset (Grid d)) (c r k m A : ℝ) : Prop :=
  ∀ z : ℝ, -1 < z → ∀ u ∈ unit, ∀ t ∈ unit,
    ‖c • (pair ha X Y Z z u t - attenuation z u t • (overlap a X Y : ℂ))‖ ≤
      A*r^(-k)*price z^m

def interaction (ha : Occupation a) (X Y Z : Finset (Grid d)) (f : ℝ → ℝ) : ℝ :=
  mixed (SiteTrace.trace ha f) X Y Z

theorem controls (ha : Occupation a) {r k m A : ℝ}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (p : 1 ≤ r) (b : 0 ≤ A) (g : Flat ha X Y Z c r k m A) :
    Controls (interaction ha X Y Z) (c * mixed (Surface.excess a) X Y Z) c r k (m+2) A := by
  right
  intro z h
  refine (estimate ha xy xz yz h (g z h)).trans ?_
  have t : 0 < 1+z := by linarith
  have q : 0 < price z := zero_lt_one.trans_le (Continuum.LogResolvent.unit h)
  have u : |z| ≤ price z := by unfold price; exact
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  have j := pow_le_pow_left₀ (abs_nonneg _) u 2
  rw [sq_abs] at j
  have r₀ : 0 < r := zero_lt_one.trans_le p
  rw [Real.rpow_add q,Real.rpow_two,mul_comm (z^2),← mul_assoc (A*r^(-k))]
  exact mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ A*r^(-k)*price z^m)

#print axioms controls

end Lattice.FlowResponse
