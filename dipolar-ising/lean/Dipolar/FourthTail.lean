module

public import Dipolar.Quadrature
public import Dipolar.WeightTails

/-!
# The exceptional tail h = 4, L = 1

The common four-term bound loses the sign here. Integrating a
degree-ten minorant instead gives a lower bound of 7/10000 for the
central contribution. The other frequencies are treated uniformly.
-/

@[expose] public section
noncomputable section
open Dipolar.Quadrature Dipolar.ZeroMode Dipolar.WeightTails

namespace Dipolar.FourthTail

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quarticBound : Minorant (tails 4 1) (7/10000) := by
  let f := fun r : ℝ => (-4868)*r^1 + 150890*r^2 + (-1263355)*r^3 +
        18362570*r^4 + (-102274317)*r^5 + 330958364*r^6 +
        (-679408050)*r^7 + 821515890*r^8 + (-520611424)*r^9 +
        132574295*r^10
  have w := (((((((((((power 1).smul (-4868)).add ((power 2).smul (150890))).add
      ((power 3).smul (-1263355))).add ((power 4).smul (18362570))).add
      ((power 5).smul (-102274317))).add ((power 6).smul (330958364))).add
      ((power 7).smul (-679408050))).add ((power 8).smul (821515890))).add
      ((power 9).smul (-520611424))).add ((power 10).smul (132574295)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < HermiteWeights.scale 4 r := by unfold HermiteWeights.scale;positivity
  have b : tails 4 1 r = (-r^13+r^12+r^11+r^10-r^6-r^5-r^4+r^3)/(HermiteWeights.scale 4 r) := by
    norm_num [tails,contrast,total,A,B,cut,HermiteWeights.short,Finset.sum_Ico_succ_top,atom]
    ring
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (-r^13+r^12+r^11+r^10-r^6-r^5-r^4+r^3)*1000000 - f r * (HermiteWeights.scale 4 r) = (
        4868*r^1*(1-r)^31 + 18*r^2*(1-r)^30 +
        275*r^3*(1-r)^29 + 2519235*r^4*(1-r)^28 +
        18612443*r^5*(1-r)^27 + 45653031*r^6*(1-r)^26 +
        475828*r^7*(1-r)^25 + 1746230*r^8*(1-r)^24 +
        1731223256*r^9*(1-r)^23 + 9277728991*r^10*(1-r)^22 +
        23957249144*r^11*(1-r)^21 + 34433523429*r^12*(1-r)^20 +
        22897705205*r^13*(1-r)^19 + 176370632*r^14*(1-r)^18 +
        25380748770*r^15*(1-r)^17 + 149482905355*r^16*(1-r)^16 +
        327818195816*r^17*(1-r)^15 + 432163483985*r^18*(1-r)^14 +
        378554112683*r^19*(1-r)^13 + 215946909185*r^20*(1-r)^12 +
        65944497704*r^21*(1-r)^11 + 94615597*r^22*(1-r)^10 +
        52424340*r^23*(1-r)^9 + 14255131020*r^24*(1-r)^8 +
        16272178512*r^25*(1-r)^7 + 9320522580*r^26*(1-r)^6 +
        3058057180*r^27*(1-r)^5 + 489986700*r^28*(1-r)^4 +
        74288*r^29*(1-r)^3 + 12164*r^30*(1-r)^2 +
        5547920*r^31*(1-r)^1 + 80*r^32) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

end Dipolar.FourthTail
