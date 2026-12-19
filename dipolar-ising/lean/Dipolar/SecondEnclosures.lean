module

public import Dipolar.Quadrature

/-!
# Rational enclosures for the second stripe crossing

Each proof integrates a test polynomial using the exact central
moments. Clearing the denominator leaves a sum of nonnegative terms
of the form r^i (1-r)^(d-i). These integer identities are checked
in Lean and require no floating-point quadrature.
-/

@[expose] public section
noncomputable section
open Dipolar.Quadrature Dipolar.ZeroMode

namespace Dipolar.SecondEnclosures

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oneBound : Minorant (HermiteWeights.raw 2 1) (18/10) := by
  let f := fun r : ℝ => 1000000*r^0 + (-22955)*r^1 + 321356*r^2 +
        (-2042907)*r^3
  have w := (((((power 0).smul (1000000)).add ((power 1).smul (-22955))).add
      ((power 2).smul (321356))).add ((power 3).smul (-2042907)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < r * HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have b : (HermiteWeights.raw 2 1) r = (r-r^9+2*r^2*(r-r^5)+2*r^3*(r-r^3))/(r * HermiteWeights.scale 2 r) := by
    norm_num [HermiteWeights.raw,HermiteWeights.block,SineBlock.coeff,neg_div]
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (r-r^9+2*r^2*(r-r^5)+2*r^3*(r-r^3))*1000000 - f r * (r * HermiteWeights.scale 2 r) = r * (
        22955*r^1*(1-r)^14 + 14*r^2*(1-r)^13 +
        94*r^3*(1-r)^12 + 6758854*r^4*(1-r)^11 +
        48833296*r^5*(1-r)^10 + 163418848*r^6*(1-r)^9 +
        318300283*r^7*(1-r)^8 + 376625602*r^8*(1-r)^7 +
        251202318*r^9*(1-r)^6 + 63972752*r^10*(1-r)^5 +
        4052*r^11*(1-r)^4 + 52907144*r^12*(1-r)^3 +
        84385656*r^13*(1-r)^2 + 50977536*r^14*(1-r)^1 +
        11912096*r^15) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem twoBound : Minorant (HermiteWeights.raw 2 2) (348/1000) := by
  let f := fun r : ℝ => 987234*r^1 + 242553*r^2 + (-2157451)*r^3 +
        9004301*r^4 + (-36568519)*r^5 + 58272396*r^6 +
        (-39820993)*r^7 + 10040475*r^8
  have w := (((((((((power 1).smul (987234)).add ((power 2).smul (242553))).add
      ((power 3).smul (-2157451))).add ((power 4).smul (9004301))).add
      ((power 5).smul (-36568519))).add ((power 6).smul (58272396))).add
      ((power 7).smul (-39820993))).add ((power 8).smul (10040475)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < r * HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have b : (HermiteWeights.raw 2 2) r = (r^2-r^8+2*r^2*(r^2-r^4))/(r * HermiteWeights.scale 2 r) := by
    norm_num [HermiteWeights.raw,HermiteWeights.block,SineBlock.coeff,neg_div]
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (r^2-r^8+2*r^2*(r^2-r^4))*1000000 - f r * (r * HermiteWeights.scale 2 r) = r * (
        12766*r^1*(1-r)^19 + 1*r^2*(1-r)^18 +
        15*r^3*(1-r)^17 + 906481*r^4*(1-r)^16 +
        2432537*r^5*(1-r)^15 + 2938*r^6*(1-r)^14 +
        9297*r^7*(1-r)^13 + 44150135*r^8*(1-r)^12 +
        167554647*r^9*(1-r)^11 + 296652695*r^10*(1-r)^10 +
        287505007*r^11*(1-r)^9 + 131538956*r^12*(1-r)^8 +
        120501*r^13*(1-r)^7 + 94832*r^14*(1-r)^6 +
        47847560*r^15*(1-r)^5 + 47071864*r^16*(1-r)^4 +
        14765124*r^17*(1-r)^3 + 3584*r^18*(1-r)^2 +
        174096*r^19*(1-r)^1 + 64*r^20) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem threeBound : Minorant (HermiteWeights.raw 2 3) (88/1000) := by
  let f := fun r : ℝ => 814708*r^2 + 1839518*r^3 + (-9081586)*r^4 +
        9635781*r^5 + (-3208424)*r^6
  have w := ((((((power 2).smul (814708)).add ((power 3).smul (1839518))).add
      ((power 4).smul (-9081586))).add ((power 5).smul (9635781))).add
      ((power 6).smul (-3208424)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < r * HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have b : (HermiteWeights.raw 2 3) r = (r^3-r^7)/(r * HermiteWeights.scale 2 r) := by
    norm_num [HermiteWeights.raw,HermiteWeights.block,SineBlock.coeff,neg_div]
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (r^3-r^7)*1000000 - f r * (r * HermiteWeights.scale 2 r) = r * (
        185292*r^2*(1-r)^16 + 1125154*r^3*(1-r)^15 +
        2094440*r^4*(1-r)^14 + 277*r^5*(1-r)^13 +
        1043*r^6*(1-r)^12 + 29680576*r^7*(1-r)^11 +
        113035498*r^8*(1-r)^10 + 209006772*r^9*(1-r)^9 +
        226091856*r^10*(1-r)^8 + 139686081*r^11*(1-r)^7 +
        37542019*r^12*(1-r)^6 + 16660*r^13*(1-r)^5 +
        8774236*r^14*(1-r)^4 + 13006764*r^15*(1-r)^3 +
        4798268*r^16*(1-r)^2 + 416*r^17*(1-r)^1 +
        48*r^18) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem thirdBound : Minorant (fun r => -(HermiteWeights.raw 2 3 r)) (-9055/100000) := by
  let f := fun r : ℝ => (-1059929)*r^2 + 860608*r^3 + (-3341362)*r^4 +
        19637416*r^5 + (-33875621)*r^6 + 24010970*r^7 +
        (-6232085)*r^8
  have w := ((((((((power 2).smul (-1059929)).add ((power 3).smul (860608))).add
      ((power 4).smul (-3341362))).add ((power 5).smul (19637416))).add
      ((power 6).smul (-33875621))).add ((power 7).smul (24010970))).add
      ((power 8).smul (-6232085)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < r * HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have b : (fun r => -(HermiteWeights.raw 2 3 r)) r = (-(r^3-r^7))/(r * HermiteWeights.scale 2 r) := by
    norm_num [HermiteWeights.raw,HermiteWeights.block,SineBlock.coeff,neg_div]
    ring
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (-(r^3-r^7))*1000000 - f r * (r * HermiteWeights.scale 2 r) = r * (
        59929*r^2*(1-r)^18 + 218114*r^3*(1-r)^17 +
        21*r^4*(1-r)^16 + 122*r^5*(1-r)^15 +
        5831148*r^6*(1-r)^14 + 22771404*r^7*(1-r)^13 +
        38245904*r^8*(1-r)^12 + 27762622*r^9*(1-r)^11 +
        15853*r^10*(1-r)^10 + 23682*r^11*(1-r)^9 +
        37494012*r^12*(1-r)^8 + 60151050*r^13*(1-r)^7 +
        38395159*r^14*(1-r)^6 + 7772968*r^15*(1-r)^5 +
        12340*r^16*(1-r)^4 + 4226256*r^17*(1-r)^3 +
        2872236*r^18*(1-r)^2 + 432*r^19*(1-r)^1 +
        48*r^20) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fourBound : Minorant (HermiteWeights.raw 2 4) (3/100) := by
  let f := fun r : ℝ => (-10037)*r^1 + 190685*r^2 + (-696101)*r^3 +
        8341002*r^4 + (-26678104)*r^5 + 35362269*r^6 +
        (-21522599)*r^7 + 5012881*r^8
  have w := (((((((((power 1).smul (-10037)).add ((power 2).smul (190685))).add
      ((power 3).smul (-696101))).add ((power 4).smul (8341002))).add
      ((power 5).smul (-26678104))).add ((power 6).smul (35362269))).add
      ((power 7).smul (-21522599))).add ((power 8).smul (5012881)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < r * HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have b : (HermiteWeights.raw 2 4) r = (r^4-r^6)/(r * HermiteWeights.scale 2 r) := by
    norm_num [HermiteWeights.raw,HermiteWeights.block,SineBlock.coeff,neg_div]
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (r^4-r^6)*1000000 - f r * (r * HermiteWeights.scale 2 r) = r * (
        10037*r^1*(1-r)^19 + 18*r^2*(1-r)^18 +
        172*r^3*(1-r)^17 + 1023725*r^4*(1-r)^16 +
        4166457*r^5*(1-r)^15 + 5619363*r^6*(1-r)^14 +
        40278*r^7*(1-r)^13 + 86136*r^8*(1-r)^12 +
        33554262*r^9*(1-r)^11 + 90624433*r^10*(1-r)^10 +
        110114465*r^11*(1-r)^9 + 63656327*r^12*(1-r)^8 +
        8457327*r^13*(1-r)^7 + 170268*r^14*(1-r)^6 +
        17221808*r^15*(1-r)^5 + 18899748*r^16*(1-r)^4 +
        6518892*r^17*(1-r)^3 + 4368*r^18*(1-r)^2 +
        752*r^19*(1-r)^1 + 64*r^20) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fourthBound : Minorant (fun r => -(HermiteWeights.raw 2 4 r)) (-3055/100000) := by
  let f := fun r : ℝ => (-23162)*r^2 + (-662411)*r^3 + (-2069707)*r^4 +
        9135746*r^5 + (-5226482)*r^6 + (-9444368)*r^7 +
        12385320*r^8 + (-4094940)*r^9
  have w := (((((((((power 2).smul (-23162)).add ((power 3).smul (-662411))).add
      ((power 4).smul (-2069707))).add ((power 5).smul (9135746))).add
      ((power 6).smul (-5226482))).add ((power 7).smul (-9444368))).add
      ((power 8).smul (12385320))).add ((power 9).smul (-4094940)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < r * HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have b : (fun r => -(HermiteWeights.raw 2 4 r)) r = (-(r^4-r^6))/(r * HermiteWeights.scale 2 r) := by
    norm_num [HermiteWeights.raw,HermiteWeights.block,SineBlock.coeff,neg_div]
    ring
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (-(r^4-r^6))*1000000 - f r * (r * HermiteWeights.scale 2 r) = r * (
        23162*r^2*(1-r)^19 + 102489*r^3*(1-r)^18 +
        131*r^4*(1-r)^17 + 788*r^5*(1-r)^16 +
        4563784*r^6*(1-r)^15 + 20230025*r^7*(1-r)^14 +
        38385563*r^8*(1-r)^13 + 31747749*r^9*(1-r)^12 +
        105841*r^10*(1-r)^11 + 153146*r^11*(1-r)^10 +
        67194222*r^12*(1-r)^9 + 135390567*r^13*(1-r)^8 +
        120065353*r^14*(1-r)^7 + 46467832*r^15*(1-r)^6 +
        68028*r^16*(1-r)^5 + 32532*r^17*(1-r)^4 +
        7585060*r^18*(1-r)^3 + 3866608*r^19*(1-r)^2 +
        656*r^20*(1-r)^1 + 64*r^21) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radialBound : Minorant radial (35/1000) := by
  let f := fun r : ℝ => (-27526)*r^1 + 522980*r^2 + (-4624248)*r^3 +
        22413663*r^4 + (-43166077)*r^5 + 35388402*r^6 +
        (-10507197)*r^7
  have w := ((((((((power 1).smul (-27526)).add ((power 2).smul (522980))).add
      ((power 3).smul (-4624248))).add ((power 4).smul (22413663))).add
      ((power 5).smul (-43166077))).add ((power 6).smul (35388402))).add
      ((power 7).smul (-10507197)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ _
  have g := sub_pos.mpr u
  have d : 0 < HermiteWeights.scale 2 r * (1-r+r^2) := by unfold HermiteWeights.scale;positivity
  have b : radial r = (2*r^4*(1-r^2))/(HermiteWeights.scale 2 r * (1-r+r^2)) := by
    rfl
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (2*r^4*(1-r^2))*1000000 - f r * (HermiteWeights.scale 2 r * (1-r+r^2)) = (
        27526*r^1*(1-r)^20 + 14*r^2*(1-r)^19 +
        132*r^3*(1-r)^18 + 4772771*r^4*(1-r)^17 +
        27247017*r^5*(1-r)^16 + 65491150*r^6*(1-r)^15 +
        68408728*r^7*(1-r)^14 + 71394*r^8*(1-r)^13 +
        131379*r^9*(1-r)^12 + 322798567*r^10*(1-r)^11 +
        931852025*r^11*(1-r)^10 + 1336859464*r^12*(1-r)^9 +
        1135568160*r^13*(1-r)^8 + 548159070*r^14*(1-r)^7 +
        106092903*r^15*(1-r)^6 + 81536*r^16*(1-r)^5 +
        33988820*r^17*(1-r)^4 + 36743824*r^18*(1-r)^3 +
        11661612*r^19*(1-r)^2 + 560*r^20*(1-r)^1 +
        48*r^21) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gainBound : Minorant (fun r => r*radial r) (15/1000) := by
  let f := fun r : ℝ => (-13507)*r^1 + 243125*r^2 + (-2026049)*r^3 +
        7727818*r^4 + (-10344354)*r^5 + 4412964*r^6
  have w := (((((((power 1).smul (-13507)).add ((power 2).smul (243125))).add
      ((power 3).smul (-2026049))).add ((power 4).smul (7727818))).add
      ((power 5).smul (-10344354))).add ((power 6).smul (4412964)))
  have v := w.smul (1/1000000)
  simp only [one_div,inv_mul_eq_div] at v
  refine ⟨_,_,v,?_,?_⟩
  · norm_num
  intro r p u
  change f r / 1000000 ≤ r*radial r
  have g := sub_pos.mpr u
  have d : 0 < HermiteWeights.scale 2 r * (1-r+r^2) := by unfold HermiteWeights.scale;positivity
  have b : r*radial r = (r*(2*r^4*(1-r^2)))/(HermiteWeights.scale 2 r * (1-r+r^2)) := by
    rw [radial,mul_div_assoc']
  rw [b,div_le_div_iff₀ (by norm_num) d,← sub_nonneg]
  have k : (r*(2*r^4*(1-r^2)))*1000000 - f r * (HermiteWeights.scale 2 r * (1-r+r^2)) = (
        13507*r^1*(1-r)^19 + 1*r^2*(1-r)^18 +
        16*r^3*(1-r)^17 + 2605160*r^4*(1-r)^16 +
        15491894*r^5*(1-r)^15 + 38710064*r^6*(1-r)^14 +
        41909626*r^7*(1-r)^13 + 18364*r^8*(1-r)^12 +
        35188*r^9*(1-r)^11 + 217259036*r^10*(1-r)^10 +
        645545534*r^11*(1-r)^9 + 956572460*r^12*(1-r)^8 +
        849415219*r^13*(1-r)^7 + 444783467*r^14*(1-r)^6 +
        108543940*r^15*(1-r)^5 + 19468*r^16*(1-r)^4 +
        8373492*r^17*(1-r)^3 + 14351132*r^18*(1-r)^2 +
        4990784*r^19*(1-r)^1 + 48*r^20) := by
    unfold f HermiteWeights.scale
    ring
  rw [k]
  positivity

end Dipolar.SecondEnclosures
