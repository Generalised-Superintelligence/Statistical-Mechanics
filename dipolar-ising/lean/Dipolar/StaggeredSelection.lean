module

public import Dipolar.FixedExchange

/-!
# The displacement and the equilibrium phase at all later staggered ties

Convert the alternating vertical series to the zeta value at three.
The remaining integral is the contribution of the two walls.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.Coexistence Dipolar.GibbsEnergy
open Thermal Thermal.SquareSignal Thermal.StripeSignal Thermal.Pure
open Thermal.StationaryResponse
open scoped Classical
open Dipolar.PhysicalMix Dipolar.StrongPlaquette
open Dipolar.PlaneEnergy (bulk neel)
open Dipolar.RectangleSplit (side)
open Dipolar.WallSpectrum (energy)
open Dipolar.CheckerSelection (cost)
namespace Dipolar.StaggeredSelection

def cube (n : ℕ) := 1 / (n:ℝ)^3
def zetaThree := ∑' n, cube n
def base := 12*zetaThree - 16 + 2*√2
def barrier (w : ℕ) :=
  base + 16 * ∫ p, amplitude true p * ratio true p ^ (w-1) / (1+ratio true p ^ w) ∂law true

theorem vertical : (∑' n : ℕ, AxisCutoff.axial n) = c₁ - 3/4*zetaThree := by
  have s : Summable cube := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
  have e : HasSum (fun k => cube (2*k)) (zetaThree/8) := by
    rw [div_eq_mul_inv]
    apply (s.hasSum.mul_right (8:ℝ)⁻¹).congr_fun
    intro k
    simp only [cube,Nat.cast_mul,Nat.cast_ofNat,mul_pow,one_div,mul_inv_rev]
    norm_num
  have o : Summable (fun k => cube (2*k+1)) := s.comp_injective (by
    intro i j h
    change 2*i+1=2*j+1 at h
    omega)
  have a := (HasSum.even_add_odd (f := cube) e o.hasSum).unique s.hasSum
  change zetaThree/8 + _ = zetaThree at a
  let f := fun n : ℕ => (-1:ℝ)^n * cube n
  have h : HasSum f (zetaThree/8 - ∑' k, cube (2*k+1)) := by
    rw [sub_eq_add_neg]
    apply HasSum.even_add_odd
    · exact e.congr_fun (by intro k; norm_num [f,pow_mul])
    · exact o.hasSum.neg.congr_fun (by intro k; norm_num [f,pow_succ,pow_mul])
  have g : HasSum (fun n : ℕ => AxisCutoff.axial n) ((zetaThree/8 - ∑' k, cube (2*k+1))+c₁) := by
    apply (h.add (hasSum_ite_eq 1 c₁)).congr_fun
    intro k
    rw [AxisCutoff.natural]
    unfold f cube
    split
    · next l => subst k; norm_num; ring
    · ring
  rw [g.tsum_eq]
  linarith only [a]

theorem formula (w : ℕ) : energy w = barrier w := by
  have e : cost = 4 * (-4 * bulk neel c₁) - 16 * (1-c₁) + 2 * √2 := rfl
  rw [energy,e,barrier,base]
  change _ = 12*zetaThree - 16 + 2*√2 + 16 * ∫ p, WallSeries.value w p ∂law true
  rw [WallSeries.line]
  linarith only [vertical,AxisCutoff.half,AxisCutoff.column]

theorem at_two : barrier 2 = cost := by
  rw [← formula,energy,WallOrder.two,sub_self,mul_zero,add_zero]

theorem order {w : ℕ} (p : 0 < w) : base < barrier (w+1) ∧ barrier (w+1) < barrier w := by
  have e (n : ℕ) : barrier n = base + 4 * WallSeries.line n := by
    rw [barrier,WallSeries.line]
    unfold WallSeries.value
    ring
  rw [e,e]
  constructor <;> linarith only [WallOrder.positive (Nat.succ_pos w),WallOrder.decrease p]

theorem theorem_four {h : ℕ} (b : 2 ≤ h) :
    (∀ w : ℕ, w = h ∨ w = h+1 →
      BlockCount.density (WallIsolation.anchor w) (1/w) ∧
      (∀ a, WallIsolation.anchor w a →
        BlockDefect.toll (exchange true h) (TiedBackground.phase w) a = barrier w) ∧
      ∀ D y, FiniteChange.Agrees D (TiedBackground.phase w) y → y ≠ TiedBackground.phase w →
        (¬∃ i, WallIsolation.anchor w i ∧ y = BlockDefect.flip (TiedBackground.phase w) i) →
        barrier w + 46/1000 < FiniteChange.difference (exchange true h) D (TiedBackground.phase w) y) ∧
    (∃ a B J f, Coexistence.Curve h true a B J f ∧
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
        |exp (β*barrier (h+1)) * (β*(J β⁻¹ - exchange true h)) + (h:ℝ)/2| ≤ C * exp (-(β*r))) ∧
    FixedExchange.selected h true (h+1) := by
  obtain ⟨a,B,J,f,u,⟨r,C,k,l,s⟩,_,x⟩ := FixedExchange.staggered b
  refine ⟨fun w d => ?_,⟨a,B,J,f,u,r,C,k,l,?_⟩,x⟩
  · rw [← formula]
    exact ⟨WallIsolation.frequency (by omega),WallIsolation.block (by omega) _,
      fun _ _ g z e => WallIsolation.gap b d g z e⟩
  simpa only [formula,neg_div,sub_neg_eq_add] using s

end Dipolar.StaggeredSelection
