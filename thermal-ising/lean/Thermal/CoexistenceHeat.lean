module

public import Thermal.HeatJump

/-!
# Energy difference on a coexistence curve

Take differences in the order wider stripe minus narrower stripe.
The latent heat identity is exact, even when the difference vanishes.
It does not determine the sign or the first nonzero exponential.
-/

@[expose] public section
noncomputable section
open Set Thermal.SquareSignal Thermal.StripeSignal Thermal.Crossing
open Thermal.PairReading Thermal.TwinSlopes Thermal.HeatJump
namespace Thermal.CoexistenceHeat

variable {a B J₀ x T : ℝ} {h : ℕ} {t : Bool} {J : ℝ → ℝ} {μ ν : Laws}
variable (p : Arc a B J₀ h t J μ ν)

def gap (h : ℕ) (μ ν : Laws) (x : ℝ) :=
  second (h+1) ν x - second h μ x

def difference (J : ℝ → ℝ) (h : ℕ) (μ ν : Laws) (x : ℝ) :=
  density (J x) (ν x) (2*(h+1)) - density (J x) (μ x) (2*h)

include p

theorem separated (u : x ∈ Ioi B) : separation h / 2 ≤ gap h μ ν x :=
  (planes p).gap x u x u

theorem centered (u : x ∈ Ioi B) :
    difference J h μ ν x = (TangentCurve.speed J₀ h μ ν x - (J x - J₀)) * gap h μ ν x := by
  have d : gap h μ ν x ≠ 0 := (Clapeyron.positive (planes p) u u).ne'
  have k : TangentCurve.speed J₀ h μ ν x * gap h μ ν x =
      first J₀ h μ x - first J₀ (h+1) ν x := div_mul_cancel₀ _ d
  rw [difference,HeatJump.change J₀,HeatJump.change J₀ (J x) (μ x),sub_mul _ _ (gap h μ ν x),k]
  unfold TwinSlopes.first gap TwinSlopes.second
  ring

theorem corner (u : x ∈ Ioi B) : |difference J h μ ν x| ≤ HeatJump.jump (J x) x :=
  HeatJump.lower (p.positive.trans u) (Nat.mul_pos (by decide) p.left.width)
    (Nat.mul_pos (by decide) p.right.width) (p.left.gibbs x u) (p.right.gibbs x u)
    (p.left.per x u) (p.right.per x u)

theorem identity (f : TangentCurve.varies B μ) (g : TangentCurve.varies B ν)
    (u : T ∈ Ioo 0 B⁻¹) :
    difference J h μ ν T⁻¹ =
      -T * deriv (Cooling.curve J₀ 1 (TwinSlopes.center J₀ J)) T * gap h μ ν T⁻¹ := by
  have v : T⁻¹ ∈ Ioi B := (lt_inv_comm₀ u.1 p.positive).mp u.2
  have d := Cooling.positive_derivative J₀ 1 u.1
    (v := TangentCurve.speed J₀ h μ ν) (TangentCurve.derivative p f g v)
  rw [centered p v,d.deriv,Cooling.speed,ite_eq_right u.1.ne',div_one,TwinSlopes.center,SupportVector.offset]
  congr 1
  rw [← mul_sub,TangentCurve.speed]
  field_simp [u.1.ne']
  ring

end Thermal.CoexistenceHeat
