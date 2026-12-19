module

public import Dipolar.TwoOrbits

/-!
# Coincidence of two transition curves on their common interval
-/

@[expose] public section
noncomputable section
open Filter Topology Real Set
open Dipolar.ThermalInput Dipolar.ThermalArc Dipolar.StripeLimit Dipolar.UniformDeletion
open Dipolar.OrbitSlopes Dipolar.TwoOrbits
open Thermal Thermal.SquareSignal Thermal.Periodic Thermal.TwinSlopes
open scoped Classical
namespace Dipolar.OrbitUniqueness

variable {O : OrbitPair} {c : O.Setup} {β a b d e x y : ℝ}
  {f g : O.Label → Laws} {w J K : ℝ → ℝ}

def OrderedAt (O : OrbitPair) (β x e : ℝ) (f : O.Label → Laws) :=
  ∀ q : O.Label, Phase.Ordered (O.R.potential x) β (SpinTable.state q.val) e
    (Crossing.Related (SpinTable.state q.val)) (f q β)

theorem compare (c : O.Setup) (temp : 0 < β) (small : 8*(a+d) < O.gap)
    (p : OrderedAt O β x a f) (q : OrderedAt O β y d g) : y ≤ x := by
  by_contra! l
  have u := p (high c)
  have v := q (low c)
  have i := Periodic.supports O.R.dim temp u.pure.1 u.pin (Nat.succ_pos c.n)
    (OrbitSignal.repeats (c.period _ (high c).property)) y
  have j := Periodic.supports O.R.dim temp v.pure.1 v.pin (Nat.succ_pos c.n)
    (OrbitSignal.repeats (c.period _ (low c).property)) x
  rw [abs_of_pos (sub_pos.mpr l)] at i
  rw [abs_of_neg (sub_neg.mpr l)] at j
  rw [← OrbitSignal.separation c] at small
  have gain := mul_pos (mul_pos temp (sub_pos.mpr l)) (sub_pos.mpr small)
  linarith only [i,j,gain]

theorem unique (c : O.Setup) (temp : 0 < β) (s : 16*a < O.gap) (t : 16*d < O.gap)
    (p : OrderedAt O β x a f) (q : OrderedAt O β y d g) : x = y :=
  le_antisymm (compare c temp (by linarith only [s,t]) q p)
    (compare c temp (by linarith only [s,t]) p q)

theorem point (k : TwoOrbits.Curve O a b J f) (h : b < β) :
    OrderedAt O β (J β⁻¹) (exp (-(a*β))) f ∧ 16*exp (-(a*β)) < O.gap := by
  have u := k.positive.trans h
  have v := k.atTemperature β⁻¹ ⟨inv_pos.mpr u,(inv_lt_inv₀ u k.positive).mpr h⟩
  simp only [inv_inv] at v
  obtain ⟨_,_,⟨_,r⟩,p,_⟩ := v
  exact ⟨fun q => (r q).1,sub_pos.mp (pos_of_mul_pos_right p u.le)⟩

theorem agree (c : O.Setup) (p : TwoOrbits.Curve O a b J f) (q : TwoOrbits.Curve O d e K g)
    (h : b < β) (i : e < β) : J β⁻¹ = K β⁻¹ :=
  unique c (p.positive.trans h) (point p h).2 (point q i).2 (point p h).1 (point q i).1

def z (O : OrbitPair) (J : ℝ → ℝ) (β : ℝ) := β * O.gap * (J β⁻¹ - O.J)

theorem identify (k : TwoOrbits.Curve O a b J f) (p : Track c w d e)
    (h : b < β) (i : e < β) : z O J β = w β := by
  obtain ⟨g,m⟩ := choose_laws c w
  have r : OrderedAt O β (OrbitSlopes.exchange O w β) (exp (-(d*β))) g :=
    fun u => OrbitSlopes.branch p m u i
  have s : 16*exp (-(d*β)) < O.gap := by linarith only [p.small β i, exp_pos (-(d*β))]
  have v := unique c (k.positive.trans h) (point k h).2 s (point k h).1 r
  rw [z,v,OrbitSlopes.exchange,OrbitPair.current,add_sub_cancel_left]
  exact mul_div_cancel₀ _ (mul_pos (k.positive.trans h) c.data.sep).ne'

theorem tuned (k : TwoOrbits.Curve O a b J f) (c : O.Setup) :
    ∀ᶠ β in atTop, Good c β (z O J β) := by
  obtain ⟨w,d,e,u⟩ := ThermalArc.track c
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop e] with β p q
  rw [identify k u p q]
  exact u.tuned β q

end Dipolar.OrbitUniqueness
