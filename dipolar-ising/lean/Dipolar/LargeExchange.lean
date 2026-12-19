module

public import Dipolar.ExchangeTest

/-!
# Lower bounds at widths 5 and 6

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
namespace Dipolar.LargeExchange

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem cert5 : Minorant (f 5) (3652/1000) := by
  let g := fun r : ℝ => 1000000*r^0 + 2000000*r^1 + 2814355*r^2 +
        6271814*r^3 + (-6101350)*r^4 + 14140914*r^5 +
        6101488*r^6 + (-100061206)*r^7 + 73833982*r^8
  have t := ((((((((((power 0).smul 1000000).add ((power 1).smul 2000000)).add
        ((power 2).smul 2814355)).add ((power 3).smul 6271814)).add
        ((power 4).smul (-6101350))).add ((power 5).smul 14140914)).add
        ((power 6).smul 6101488)).add ((power 7).smul (-100061206))).add
        ((power 8).smul 73833982))
  have v := t.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change g r / 1000000 ≤ _
  have a := sub_pos.mpr u
  rw [f,div_le_div_iff₀ (by norm_num) (by unfold den; positivity),← sub_nonneg]
  have k : num 5 r * 1000000 - g r * den 5 r =
      (1-r)^2 * (
        185645*r^2*(1-r)^17 + 884151*r^3*(1-r)^16 +
        46*r^4*(1-r)^15 + 256*r^5*(1-r)^14 +
        40186726*r^6*(1-r)^13 + 154288363*r^7*(1-r)^12 +
        196435019*r^8*(1-r)^11 + 11057*r^9*(1-r)^10 +
        15503*r^10*(1-r)^9 + 871288194*r^11*(1-r)^8 +
        1980285474*r^12*(1-r)^7 + 1855997993*r^13*(1-r)^6 +
        699522096*r^14*(1-r)^5 + 3842*r^15*(1-r)^4 +
        1519*r^16*(1-r)^3 + 13706996*r^17*(1-r)^2 +
        53382818*r^18*(1-r)^1 + 12*r^19*(1-r)^0) := by
    norm_num [num,den,g]
    ring
  rw [k]
  positivity

theorem bound5 : 367/100 < s 5 := by
  linarith only [lower (by decide) (by decide) cert5]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem cert6 : Minorant (f 6) (3985/1000) := by
  let g := fun r : ℝ => 1000000*r^0 + 1999999*r^1 + 2781269*r^2 +
        8593330*r^3 + (-40933303)*r^4 + 262268354*r^5 +
        (-856809059)*r^6 + 1685078516*r^7 + (-1947329705)*r^8 +
        1092309784*r^9 + (-208959192)*r^10
  have t := ((((((((((((power 0).smul 1000000).add ((power 1).smul 1999999)).add
        ((power 2).smul 2781269)).add ((power 3).smul 8593330)).add
        ((power 4).smul (-40933303))).add ((power 5).smul 262268354)).add
        ((power 6).smul (-856809059))).add ((power 7).smul 1685078516)).add
        ((power 8).smul (-1947329705))).add ((power 9).smul 1092309784)).add
        ((power 10).smul (-208959192)))
  have v := t.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change g r / 1000000 ≤ _
  have a := sub_pos.mpr u
  rw [f,div_le_div_iff₀ (by norm_num) (by unfold den; positivity),← sub_nonneg]
  have k : num 6 r * 1000000 - g r * den 6 r =
      (1-r)^2 * (
        1*r^1*(1-r)^22 + 218753*r^2*(1-r)^21 +
        252*r^3*(1-r)^20 + 1753*r^4*(1-r)^19 +
        34651248*r^5*(1-r)^18 + 164308669*r^6*(1-r)^17 +
        250335815*r^7*(1-r)^16 + 230993*r^8*(1-r)^15 +
        454186*r^9*(1-r)^14 + 1705142642*r^10*(1-r)^13 +
        4227391152*r^11*(1-r)^12 + 3649048398*r^12*(1-r)^11 +
        1169126*r^13*(1-r)^10 + 978763*r^14*(1-r)^9 +
        5850875292*r^15*(1-r)^8 + 9578313655*r^16*(1-r)^7 +
        6315434250*r^17*(1-r)^6 + 1385356677*r^18*(1-r)^5 +
        32364*r^19*(1-r)^4 + 9193*r^20*(1-r)^3 +
        96044792*r^21*(1-r)^2 + 83819818*r^22*(1-r)^1 +
        28*r^23*(1-r)^0) := by
    norm_num [num,den,g]
    ring
  rw [k]
  positivity

theorem bound6 : 400/100 < s 6 := by
  linarith only [lower (by decide) (by decide) cert6]

end Dipolar.LargeExchange
