module

public import Dipolar.OrbitCurve

/-!
# Coexistence of two periodic orbits for inverse powers above 5/2
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real
open Dipolar.SpinCutoff Dipolar.ThermalArc Dipolar.StripeLimit Dipolar.UniformDeletion
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.Periodic Thermal.TwinSlopes
open Thermal.KernelMixing Dipolar.OrbitSlopes Dipolar.OrbitCurve
open scoped Classical
namespace Dipolar.TwoOrbits

variable {O : OrbitPair} {c : O.Setup} {w : ℝ → ℝ} {a B x : ℝ} {f : O.Label → Laws}

variable (p : Track c w a B) (s : Sample c w f)
include p s

theorem injective (u : x ∈ Ioi B) : Function.Injective (fun q => f q x) := by
  intro q r eq
  have v := p.tuned x u
  obtain ⟨_,k,_⟩ := v
  have t : 8*SpinRates.error c x ≤ 1 := k.rates.small
  by_contra h
  have neq : SpinTable.state q.val ≠ SpinTable.state r.val := by
    intro e
    exact h (Subtype.ext (by simpa only [SpinTable.unpack] using congrArg GibbsEnergy.config e))
  exact Phase.distinct (StripeLimit.phase (s q x) (p.tuned x u))
    (StripeLimit.phase (s r x) (p.tuned x u)) (by linarith only [t]) neq eq

theorem ordered (u : x ∈ Ioi B) :
    ∃ W : Kernel Plane, ∀ q : O.Label,
      Phase.Ordered (O.R.potential (OrbitSlopes.exchange O w x)) x (SpinTable.state q.val)
        (exp (-(a*x))) (Crossing.Related (SpinTable.state q.val)) (f q x) ∧
      Controlled W (f q x) ∧ PhasePath.symmetric (SpinTable.state q.val) (f q x) := by
  obtain ⟨b,m,z,r⟩ := p.tuned x u
  refine ⟨SpinDecay.kernel m,?_⟩
  intro q
  obtain ⟨φ,k,l⟩ := s q x
  exact ⟨OrbitSlopes.branch p s q u,
    Phase.kernel_limit (ExpandingSquares.estimates (v := b) m r q 0) k l,
    PhasePath.symmetry (s q x) (p.tuned x u)⟩

omit p s

/-- The curve is indexed by temperature. The laws are indexed by inverse
temperature, so their limit at infinity is the frozen periodic configuration.
Each law is extremal, has summable connected spin correlations and inherits
every spatial isometry of its reference pattern. -/
structure Curve (O : OrbitPair) (a B : ℝ) (J : ℝ → ℝ) (f : O.Label → Laws) : Prop where
  decay : 0 < a
  positive : 0 < B
  start : J 0 = O.J
  regular : ContDiffOn ℝ 1 J (Ico 0 B⁻¹)
  flat : HasDerivWithinAt J 0 (Ico 0 B⁻¹) 0
  continuous : ∀ q, ContinuousOn (f q) (Ioi B) ∧
    Tendsto (f q) atTop (𝓝 (CylinderLimit.frozen (SpinTable.state q.val)))
  atTemperature : ∀ T ∈ Ioo 0 B⁻¹,
    let β := T⁻¹
    let e := exp (-(a*β))
    |J T - O.J| ≤ (8/O.gap)*T*e ∧
    Function.Injective (fun q => f q β) ∧
    (∃ W : Kernel Plane, ∀ q : O.Label,
      Phase.Ordered (O.R.potential (J T)) β (SpinTable.state q.val) e
        (Crossing.Related (SpinTable.state q.val)) (f q β) ∧
      Controlled W (f q β) ∧ PhasePath.symmetric (SpinTable.state q.val) (f q β)) ∧
    0 < β*(O.gap-16*e) ∧ β*(O.gap-16*e) ≤
      derivWithin (pressure O.R.s β) (Ioi (J T)) (J T) -
      derivWithin (pressure O.R.s β) (Iio (J T)) (J T) ∧
    ¬ DifferentiableAt ℝ (pressure O.R.s β) (J T)

/-- Theorem 1. The only energetic assumption is the finite-change bound
at the specified exchange. Equality of bulk energies follows from it. -/
theorem theorem_one (v : O.Regular) (r : O.Peierls) : ∃ a B J f, Curve O a B J f := by
  obtain ⟨c⟩ := OrbitPair.setup v r
  obtain ⟨w,a,B,p⟩ := ThermalArc.track c
  obtain ⟨f,s⟩ := OrbitSlopes.choose_laws c w
  refine ⟨a,B,path O w,f,p.decay,p.positive,Cooling.at_zero ..,OrbitCurve.regular p s,
    OrbitCurve.flat p,fun q => ⟨fun _ u => (OrbitSlopes.continuous p s q u).continuousWithinAt,
      OrbitSlopes.zero p s q⟩,?_⟩
  intro T u
  have d : T⁻¹ ∈ Ioi B := (lt_inv_comm₀ u.1 p.positive).mp u.2
  dsimp only
  rw [path,displacement,TangentCurve.positive _ _ u.1]
  refine ⟨?_,injective p s d,ordered p s d,OrbitCurve.jump p s d⟩
  have h := OrbitSlopes.location p d
  rw [displacement,TwinSlopes.center,SupportVector.offset,abs_mul,abs_of_pos (inv_pos.mpr u.1),
    inv_mul_le_iff₀ u.1] at h
  exact h.trans_eq (by ring)

end Dipolar.TwoOrbits
