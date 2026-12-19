module

public import Continuum.UnitShell
public import Continuum.CommutatorSeries

/-!
# An algebra of multipliers with uniform boundary control
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.FermiSpectrum
open Continuum.GramSeries (quad)
open Continuum.PhaseModulation
open Continuum.PositiveTrace (Spectrum)
open Continuum.RenyiTrace
open Continuum.CutTrace (Represents)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
open Continuum.MixedReduction (Functional)
open Continuum.OrthogonalJoin (embed)
open scoped Pointwise
open Continuum.Band (Window Dom kernel move diff data)
open Continuum.Mixer (UnitaryMap)
open Continuum.ShiftedBand (mode Shell)
open Metric
namespace Continuum.BoundaryControl

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D : Window E} {T S : Dom D →L[ℂ] Dom D} {q A B : ℝ}

/-- The constant does not depend on the shape, size or topology of Γ.
The only geometric input is a cover of its boundary by unit balls. -/
def Controls (T : Dom D →L[ℂ] Dom D) (q A : ℝ) :=
  ∀ (Γ : Window E) {ι : Type u} [Fintype ι] {v : ι → E},
    (∀ y ∈ frontier Γ.region, ∃ i, dist y (v i) ≤ 1) →
    Cost (comm T (kernel D Γ)) q (A*(Fintype.card ι * UnitShell.weight D q))

theorem mono (s : Controls T q A) (l : A ≤ B) : Controls T q B := by
  intro Γ ι _ v h
  exact RankBound.mono (s Γ h) (mul_le_mul_of_nonneg_right l
    (mul_nonneg (by positivity) (UnitShell.weight_nonneg D)))

theorem unit (D : Window E) (q : ℝ) : Controls (D := D) 1 q 0 := by
  intro Γ ι _ v h
  rw [zero_mul,PhaseDefect.comm]
  change Cost (kernel D Γ - kernel D Γ) q 0
  rw [sub_self]
  exact ProductCost.zero

theorem subtract (s : Controls T q A) (t : Controls S q B) : Controls (T-S) q (A+B) := by
  intro Γ ι _ v h
  rw [add_mul]
  have e : comm (T-S) (kernel D Γ) = comm T (kernel D Γ) - comm S (kernel D Γ) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [PhaseDefect.comm,comp_apply,sub_apply,map_sub]
    abel
  rw [e]
  exact RankBound.sub (s Γ h) (t Γ h)

theorem complement (s : Controls T q A) : Controls (1-T) q A := by
  simpa only [zero_add] using subtract (unit D q) s

theorem product (s : Controls T q A) (t : Controls S q B)
    (l : ‖T‖ ≤ 1) (r : ‖S‖ ≤ 1) : Controls (T ∘L S) q (A+B) := by
  intro Γ ι _ v h
  rw [add_mul]
  exact ProductCost.product l r (s Γ h) (t Γ h)

theorem power (s : Controls T q A) (l : ‖T‖ ≤ 1) (n : ℕ) : Controls (T^n) q (n*A) := by
  intro Γ ι _ v h
  rw [mul_assoc]
  exact ProductCost.times l (s Γ h) n

theorem series {ι : Type} {V : ι → Dom D →L[ℂ] Dom D} {c : ι → ℂ} {M : ι → ℝ}
    (p : 0 < q) (r : q ≤ 1) (s : HasSum (fun i => c i • V i) T)
    (h : ∀ i, Controls (V i) q (M i)) (n : Summable fun i => ‖c i‖^q*M i) :
    Controls T q (∑' i, ‖c i‖^q*M i) := by
  intro Γ κ _ v b
  let C := Fintype.card κ * UnitShell.weight D q
  have u : Summable fun i => ‖c i‖^q * (M i*C) := by
    simpa only [mul_assoc] using n.mul_right C
  have e := CommutatorSeries.bound p r s (fun i => h i Γ b) u
  simp_rw [← mul_assoc,tsum_mul_right] at e
  rw [← mul_assoc]
  exact e

theorem frequency (p : 0 < q) (r : q < 1) (D : Window E) (a : E) :
    Controls (mode D a) q (1+‖a‖) :=
  fun Γ _ _ _ b => UnitShell.bound D Γ a p r b

theorem fourier {ι : Type} {c : ι → ℂ} {a : ι → E}
    (p : 0 < q) (r : q < 1) (s : HasSum (fun i => c i • mode D (a i)) T)
    (n : Summable fun i => ‖c i‖^q*(1+‖a i‖)) :
    Controls T q (∑' i, ‖c i‖^q*(1+‖a i‖)) :=
  series p r.le s (fun i => frequency p r D (a i)) n

end Continuum.BoundaryControl
