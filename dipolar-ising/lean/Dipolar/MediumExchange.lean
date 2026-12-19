module

public import Dipolar.ExchangeTest

/-!
# Lower bounds at widths 3 and 4

The certificate expresses the residual after clearing denominators
as a positive sum of products of powers of r and 1−r.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Dipolar.PhysicalMix Dipolar.KernelBounds Dipolar.ZeroMode
open Dipolar.EdgeMean (mean weighted)
open Dipolar.EdgeAverage (Average)
open Dipolar.Periodization (kernel)
open Dipolar.FirstBand (s)
open Dipolar.HermiteMoments (wall)
open Dipolar.Moments (D)
open Dipolar.Quadrature (Minorant)
open Dipolar.ExchangeTest
namespace Dipolar.MediumExchange

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem cert3 : Minorant (f 3) (2784/1000) := by
  let g := fun r : ℝ => 1000000*r^0 + 1999999*r^1 + 3000000*r^2 +
        (-4762782)*r^3 + 1726513*r^4 + (-29648075)*r^5 +
        36097198*r^6 + (-2842322)*r^7 + (-6570536)*r^8
  have t := ((((((((((power 0).smul 1000000).add ((power 1).smul 1999999)).add
        ((power 2).smul 3000000)).add ((power 3).smul (-4762782))).add
        ((power 4).smul 1726513)).add ((power 5).smul (-29648075))).add
        ((power 6).smul 36097198)).add ((power 7).smul (-2842322))).add
        ((power 8).smul (-6570536)))
  have v := t.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change g r / 1000000 ≤ _
  have a := sub_pos.mpr u
  rw [f,div_le_div_iff₀ (by norm_num) (by unfold den; positivity),← sub_nonneg]
  have k : num 3 r * 1000000 - g r * den 3 r =
      (1-r)^2 * (
        1*r^1*(1-r)^14 + 14*r^2*(1-r)^13 +
        762873*r^3*(1-r)^12 + 2427236*r^4*(1-r)^11 +
        1057*r^5*(1-r)^10 + 2226*r^6*(1-r)^9 +
        27737880*r^7*(1-r)^8 + 57628787*r^8*(1-r)^7 +
        33766161*r^9*(1-r)^6 + 3881*r^10*(1-r)^5 +
        2540*r^11*(1-r)^4 + 15101252*r^12*(1-r)^3 +
        19463534*r^13*(1-r)^2 + 134*r^14*(1-r)^1 +
        20*r^15*(1-r)^0) := by
    norm_num [num,den,g]
    ring
  rw [k]
  positivity

theorem bound3 : 280/100 < s 3 := by
  linarith only [lower (by decide) (by decide) cert3]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem cert4 : Minorant (f 4) (3248/1000) := by
  let g := fun r : ℝ => 1000000*r^0 + 1765473*r^1 + 6283366*r^2 +
        (-17341880)*r^3 + 63890222*r^4 + (-115653312)*r^5 +
        60056128*r^6
  have t := ((((((((power 0).smul 1000000).add ((power 1).smul 1765473)).add
        ((power 2).smul 6283366)).add ((power 3).smul (-17341880))).add
        ((power 4).smul 63890222)).add ((power 5).smul (-115653312))).add
        ((power 6).smul 60056128))
  have v := t.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change g r / 1000000 ≤ _
  have a := sub_pos.mpr u
  rw [f,div_le_div_iff₀ (by norm_num) (by unfold den; positivity),← sub_nonneg]
  have k : num 4 r * 1000000 - g r * den 4 r =
      (1-r)^2 * (
        234527*r^1*(1-r)^14 + 12*r^2*(1-r)^13 +
        79*r^3*(1-r)^12 + 16477618*r^4*(1-r)^11 +
        56378328*r^5*(1-r)^10 + 56941177*r^6*(1-r)^9 +
        3075*r^7*(1-r)^8 + 36317946*r^8*(1-r)^7 +
        156835131*r^9*(1-r)^6 + 121998847*r^10*(1-r)^5 +
        1946*r^11*(1-r)^4 + 12023202*r^12*(1-r)^3 +
        346*r^13*(1-r)^2 + 29750770*r^14*(1-r)^1 +
        12*r^15*(1-r)^0) := by
    norm_num [num,den,g]
    ring
  rw [k]
  positivity

theorem bound4 : 326/100 < s 4 := by
  linarith only [lower (by decide) (by decide) cert4]

end Dipolar.MediumExchange
