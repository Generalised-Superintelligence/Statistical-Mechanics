module

public import Dipolar.PhasePath
public import Thermal.CoexistenceHeat

/-!
# The phases along the inverse-cube transition

The choice of laws is made once, for all temperatures and for every
translate and orientation. The two laws used to measure the energy
difference belong to that same family.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.SpinCutoff Dipolar.ThermalArc Dipolar.StripeLimit
open Thermal Thermal.SquareSignal Thermal.Pure Thermal.StripeSignal
open Thermal.Crossing Thermal.TwinSlopes Thermal.CoexistenceHeat
open scoped Classical
namespace Dipolar.Coexistence

abbrev Pattern (h : ℕ) (t : Bool) := {q // Patterns.both h t q}

def lower (h : ℕ) (t : Bool) : Pattern h t := ⟨_,Or.inl (Patterns.reference ..)⟩
def upper (h : ℕ) (t : Bool) : Pattern h t := ⟨_,Or.inr (Patterns.reference ..)⟩

variable {h : ℕ} {t : Bool} {a B β : ℝ} {w : ℝ → ℝ} {c : Choice h t}

def label (p : 0 < h) (q : Pattern h t) : Labels h t :=
  ⟨GibbsEnergy.config q.val,(patterns p t _).mpr q.property⟩

def sampled (c : Choice h t) (w : ℝ → ℝ) (f : Pattern h t → Laws) :=
  ∀ q x, Selected c x (w x) (label c.pos q) (f q x)

theorem choose_laws (c : Choice h t) (w : ℝ → ℝ) : ∃ f, sampled c w f := by
  choose f s using fun (q : Pattern h t) x => StripeLimit.select c x (w x) (label c.pos q)
  exact ⟨f,s⟩

variable {f : Pattern h t → Laws} (p : Track c w a B) (s : sampled c w f)
include p s

theorem branches : Arc a B (exchange t h) h t (coupling h t w)
    (f (lower h t)) (f (upper h t)) :=
  ⟨p.positive,p.decay,p.small,fun _ => offset p,
    branch p c.pos (SpinTable.pack _) (s (lower h t)),
    branch p (Nat.succ_pos h) (SpinTable.pack _) (s (upper h t))⟩

theorem smooth (q : Pattern h t) : TangentCurve.varies B (f q) :=
  ThermalArc.varies p (s q) (fun _ => exchange_continuous (branches p s))

theorem phases (u : β ∈ Ioi B) :
    ∃ W : KernelMixing.Kernel Plane, ∀ q,
      Phase.Ordered (Specification.dipolar (coupling h t w β)) β q.val
        (exp (-(a*β))) (Related q.val) (f q β) ∧
      KernelMixing.Controlled W (f q β) ∧ PhasePath.symmetric q.val (f q β) := by
  have v := p.tuned β u
  obtain ⟨b,m,z,r⟩ := v
  refine ⟨SpinDecay.kernel m,?_⟩
  intro q
  have l := s q β
  have y := StripeLimit.phase l (p.tuned β u)
  have e := PhasePath.symmetry l (p.tuned β u)
  have d : SpinTable.state (label c.pos q).val = q.val := SpinTable.pack q.val
  rw [d] at y e
  obtain ⟨φ,k,l⟩ := l
  exact ⟨⟨y.pure,fun i => (y.pin i).trans (p.bound β u),y.correlations,y.symmetry⟩,
    Phase.kernel_limit (ExpandingSquares.estimates (v := b) m r (label c.pos q) 0) k l,e⟩

theorem inject (u : β ∈ Ioi B) : Function.Injective (fun q => f q β) := by
  obtain ⟨W,m⟩ := phases p s u
  have e : exp (-(a*β)) + exp (-(a*β)) < 1 := by
    have r : 32 * exp (-(a*β)) ≤ separation h := p.small β u
    linarith only [r,(separation_bounds c.pos).2]
  intro q r j
  by_contra d
  exact Phase.distinct (m q).1 (m r).1 e (mt Subtype.ext d) j

theorem continuity (q : Pattern h t) : ContinuousOn (f q) (Ioi B) ∧
    Tendsto (f q) atTop (𝓝 (CylinderLimit.frozen q.val)) := by
  refine ⟨fun x u => (PhasePath.continuous p (s q) u).continuousWithinAt,?_⟩
  have d := PhasePath.zero p (s q)
  rw [show SpinTable.state (label c.pos q).val = q.val from SpinTable.pack _] at d
  exact d

omit p s

/-- Temperature indexes J. Inverse temperature indexes the laws so the
zero-temperature statement is a weak limit at positive infinity. -/
structure Curve (h : ℕ) (t : Bool) (a B : ℝ) (J : ℝ → ℝ) (f : Pattern h t → Laws) : Prop where
  decay : 0 < a
  positive : 0 < B
  start : J 0 = exchange t h
  regular : ContDiffOn ℝ 1 J (Ico 0 B⁻¹)
  flat : HasDerivWithinAt J 0 (Ico 0 B⁻¹) 0
  continuous : ∀ q, ContinuousOn (f q) (Ioi B) ∧
    Tendsto (f q) atTop (𝓝 (CylinderLimit.frozen q.val))
  atTemperature : ∀ T ∈ Ioo 0 B⁻¹,
    let x := T⁻¹
    let e := exp (-(a*x))
    let μ := f (lower h t)
    let ν := f (upper h t)
    let Δb := gap h μ ν x
    let Δe := HeatJump.density (J T) (ν x) (2*(h+1)) - HeatJump.density (J T) (μ x) (2*h)
    |J T - exchange t h| ≤ 8*e/(x*separation h) ∧
    Function.Injective (fun q => f q x) ∧
    (∃ W : KernelMixing.Kernel Plane, ∀ q,
      Phase.Ordered (Specification.dipolar (J T)) x q.val e (Related q.val) (f q x) ∧
      KernelMixing.Controlled W (f q x) ∧ PhasePath.symmetric q.val (f q x)) ∧
    0 < x*(separation h-16*e) ∧ x*(separation h-16*e) ≤ SpinCorner.jump x (J T) ∧
    ¬ DifferentiableAt ℝ (Periodic.pressure 3 x) (J T) ∧
    (∀ K, PureCrossing.family h t x K e → K = J T) ∧
    separation h/2 ≤ Δb ∧ Δe = -T * deriv J T * Δb ∧ |Δe| ≤ HeatJump.jump (J T) x

/-- Every fixed crossing of the ordinary or staggered stripe family
has a low-temperature curve and a continuous choice of pure phases. -/
theorem transition (v : 0 < h) (t : Bool) : ∃ a B J f, Curve h t a B J f := by
  obtain ⟨c⟩ := exists_choice v t
  obtain ⟨w,a,B,p⟩ := track c
  obtain ⟨f,s⟩ := choose_laws c w
  have k := branches p s
  have l := smooth p s (lower h t)
  have r := smooth p s (upper h t)
  let J := coupling h t w
  let J₀ := exchange t h
  refine ⟨a,B,Cooling.curve J₀ 1 (TwinSlopes.center J₀ J),f,p.decay,p.positive,
    Cooling.at_zero ..,TangentCurve.regular k l r,TangentCurve.flat k,continuity p s,?_⟩
  intro T u
  have d : T⁻¹ ∈ Ioi B := (lt_inv_comm₀ u.1 p.positive).mp u.2
  obtain ⟨z,_,y,b,m,n⟩ := SmoothCrossing.at_point p d
  dsimp only
  rw [TangentCurve.positive J₀ J u.1]
  exact ⟨z,inject p s d,phases p s d,y,b,m,n,separated k d,identity k l r u,
    CoexistenceHeat.corner k d⟩

end Dipolar.Coexistence
