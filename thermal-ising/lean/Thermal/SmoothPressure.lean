module

public import Thermal.Implicit
public import Thermal.Curve

/-!
# Regularity from estimates on the restricted pressures

A cutoff contributes two pressure derivatives at its root. The
horizontal partial is taken at fixed z. The vertical derivative has
a positive lower bound. A summable change in these two expectations
controls the implicit derivative uniformly, without assuming that
the chosen root functions are differentiable.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open Thermal.Implicit Thermal.RootLimit Thermal.Curve
namespace Thermal.SmoothPressure

abbrev Family := ℕ → ℝ → ℝ → ℝ

def velocity (A D : Family) (z : ℕ → ℝ → ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  -A n b (z n b) / D n b (z n b)

/-- Each gradient component is an observable evaluated at the tuned
exchange for its own cutoff. -/
def Change (A : Family) (z : ℕ → ℝ → ℝ) (C a B : ℝ) : Prop :=
  ∀ n b, b ∈ Ioi B →
    |A (n+1) b (z (n+1) b) - A n b (z n b)| ≤ envelope C a b n

structure Gradients (P A D : Family) (z : ℕ → ℝ → ℝ) (C a B : ℝ) : Prop where
  data : ∀ n b, b ∈ Ioi B → LocalData (P n) (A n) (D n) (z n) b (1/2)
  continuousA : ∀ n b, b ∈ Ioi B → ContinuousAt (fun p : ℝ × ℝ => A n p.1 p.2) (b,z n b)
  zero : ∀ b ∈ Ioi B, A 0 b (z 0 b) = 0
  bounded : ∀ n b, b ∈ Ioi B → |A n b (z n b)| ≤ 1
  energy : Change A z C a B
  signal : Change D z C a B

variable {P A D : Family} {z : ℕ → ℝ → ℝ} {C a B : ℝ}

theorem positive_slope (g : Gradients P A D z C a B) (n : ℕ) {b : ℝ} (hb : b ∈ Ioi B) :
    1/2 ≤ D n b (z n b) :=
  ((g.data n b hb).vertical.self_of_nhds _ left_mem_uIcc).2

theorem velocity_continuous (g : Gradients P A D z C a B) (n : ℕ) :
    ContinuousOn (velocity A D z n) (Ioi B) := by
  intro b hb
  have cont := continuousAt_id.prodMk (root_continuous (g.data n b hb))
  have num : ContinuousAt (fun x => A n x (z n x)) b := (g.continuousA n b hb).tendsto.comp cont.tendsto
  have den : ContinuousAt (fun x => D n x (z n x)) b := (g.data n b hb).continuous.tendsto.comp cont.tendsto
  have p : 0 < D n b (z n b) := (by norm_num : (0:ℝ)<1/2).trans_le (positive_slope g n hb)
  exact (num.neg.div den p.ne').continuousWithinAt

theorem velocity_increments (g : Gradients P A D z C a B) :
    Increments (velocity A D z) (6*C) a B := by
  constructor
  · intro b hb
    simp [velocity,g.zero b hb]
  · intro n b hb
    have d := quotient_change (positive_slope g n hb) (positive_slope g (n+1) hb)
      (g.bounded n b hb) (g.energy n b hb) (g.signal n b hb)
    simpa only [envelope,velocity,mul_assoc] using d

theorem regular_exchange (J₀ : ℝ) (h : ℕ) (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ B)
    (hz : Increments z C a B) (g : Gradients P A D z C a B) :
    exchange J₀ h z 0 = J₀ ∧
    HasDerivWithinAt (exchange J₀ h z) 0 (Ico 0 B⁻¹) 0 ∧
    ContDiffOn ℝ 1 (exchange J₀ h z) (Ico 0 B⁻¹) := by
  have rootBound : Increments z (6*C) a B := by
    refine ⟨hz.start,fun n b hb => (hz.change n b hb).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  exact regularity J₀ h (by positivity) pa pb rootBound (velocity_increments g)
    (fun n b hb => implicit_derivative (g.data n b hb)) (velocity_continuous g)

end Thermal.SmoothPressure
