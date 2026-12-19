module

public import Dipolar.HarmonicBounds

/-!
# The second ordinary crossing in four arithmetic progressions

Only multiples of two, three, four and six need to be distinguished
from the unweighted sum. Clearing the geometric denominators proves
both identities before integration.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Dipolar.PhysicalMix Dipolar.KernelBounds Dipolar.ZeroMode
open Dipolar.EdgeMean (mean weighted)
open Dipolar.EdgeAverage (Average)
open Dipolar.Periodization (kernel)
open Dipolar.FirstBand (s)
open Dipolar.HarmonicLine Dipolar.Moments
namespace Dipolar.ExchangeTwo

theorem second : D false 2 = K 1 + K 2 - 2*K 4 := by
  have t := ((represents (by decide : 0 < 1)).add (represents (by decide : 0 < 2))).sub
    ((represents (by decide : 0 < 4)).times 2)
  have e : Average (HermiteMoments.wall 2) (K 1 + K 2 - 2*K 4) := by
    apply t.congr
    intro r p u
    have h (n : ℕ) (a : n ≠ 0) : 0 < 1 - r^n := sub_pos.mpr (pow_lt_one₀ p.le u a)
    have h₁ := sub_pos.mpr u
    have h₂ := h 2 (by decide)
    have h₄ := h 4 (by decide)
    norm_num [block,HermiteMoments.wall,WidthKernel.profile]
    field_simp
    ring
  exact (EdgeAverage.width 2).2.symm.trans e.2

theorem third : D false 3 = K 1 + K 2 + 2*K 3 - 4*K 6 := by
  have t := (((represents (by decide : 0 < 1)).add (represents (by decide : 0 < 2))).add
    ((represents (by decide : 0 < 3)).times 2)).sub ((represents (by decide : 0 < 6)).times 4)
  have e : Average (HermiteMoments.wall 3) (K 1 + K 2 + 2*K 3 - 4*K 6) := by
    apply t.congr
    intro r p u
    have h (n : ℕ) (a : n ≠ 0) : 0 < 1 - r^n := sub_pos.mpr (pow_lt_one₀ p.le u a)
    have h₁ := sub_pos.mpr u
    have h₂ := h 2 (by decide)
    have h₃ := h 3 (by decide)
    have h₆ := h 6 (by decide)
    norm_num [block,HermiteMoments.wall,WidthKernel.profile]
    field_simp
    ring
  exact (EdgeAverage.width 3).2.symm.trans e.2

theorem value : s 2 = K 1 + K 2 - 6*K 4 - 4*K 3 + 8*K 6 := by
  norm_num [s,LineRigidity.crossing,second,third]
  ring

theorem bounds : 21723/10000 < s 2 ∧ s 2 < 21727/10000 := by
  have h₂ := HarmonicBounds.enclosure (by decide : 0 < 2)
  have h₃ := HarmonicBounds.enclosure (by decide : 0 < 3)
  have h₄ := HarmonicBounds.enclosure (by decide : 0 < 4)
  have h₆ := HarmonicBounds.enclosure (by decide : 0 < 6)
  norm_num [HarmonicBounds.err] at h₂ h₃ h₄ h₆
  rw [value]
  constructor <;> linarith only [h₂,h₃,h₄,h₆,HarmonicBounds.one]

end Dipolar.ExchangeTwo
