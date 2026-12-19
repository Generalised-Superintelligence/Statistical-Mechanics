module

public import Dipolar.TailMoments

/-!
# Positivity certificates for the tail moments

For L ≤ h ≤ 4L use the Bernstein basis in y = (4L−h)/(3L).
For h ≥ 4L use powers of h−4L. The coefficients below absorb the
binomial factors. All identities are checked in the polynomial ring
over the reals, after clearing constant denominators.
-/

@[expose] public section
noncomputable section
open Dipolar.TailMoments Dipolar.WeightTails

namespace Dipolar.TailCertificate

set_option maxHeartbeats 6600000 in
private theorem nearQ (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1-y) :
    0 ≤ Q (4*(x+1)-3*(x+1)*y) (x+1) (4*(x+1)-3*(x+1)*y) := by
  suffices 0 ≤ 324 * Q (4*(x+1)-3*(x+1)*y) (x+1) (4*(x+1)-3*(x+1)*y) by linarith only [this]
  have e : 324 * Q (4*(x+1)-3*(x+1)*y) (x+1) (4*(x+1)-3*(x+1)*y) =
      (7776 + 32724*x + 51021*x^2 + 34974*x^3 +
        8897*x^4)*(1-y)^4 +
      (45684 + 176094*x + 253656*x^2 + 161766*x^3 +
        38504*x^4)*y*(1-y)^3 +
      (45927 + 168642*x + 231039*x^2 + 139860*x^3 +
        31512*x^4)*y^2*(1-y)^2 +
      (16524 + 57996*x + 75780*x^2 + 43668*x^3 +
        9344*x^4)*y^3*(1-y) +
      (1944 + 6480*x + 8010*x^2 + 4356*x^3 +
        878*x^4)*y^4 := by
    unfold Q s₃ v
    ring
  rw [e]
  positivity

set_option maxHeartbeats 6600000 in
private theorem nearR (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1-y) :
    0 ≤ R (4*(x+1)-3*(x+1)*y) (x+1) (4*(x+1)-3*(x+1)*y) := by
  suffices 0 ≤ 324 * R (4*(x+1)-3*(x+1)*y) (x+1) (4*(x+1)-3*(x+1)*y) by linarith only [this]
  have e : 324 * R (4*(x+1)-3*(x+1)*y) (x+1) (4*(x+1)-3*(x+1)*y) =
      (7128 + 32562*x + 52515*x^2 + 36270*x^3 +
        9221*x^4)*(1-y)^4 +
      (46494 + 181764*x + 262548*x^2 + 166950*x^3 +
        39800*x^4)*y*(1-y)^3 +
      (50787 + 183708*x + 247293*x^2 + 147636*x^3 +
        33456*x^4)*y^2*(1-y)^2 +
      (21222 + 70470*x + 87588*x^2 + 48852*x^3 +
        10640*x^4)*y^3*(1-y) +
      (3240 + 9720*x + 10962*x^2 + 5652*x^3 +
        1202*x^4)*y^4 := by
    unfold R bound s₁ s₃ v
    ring
  rw [e]
  positivity

set_option maxHeartbeats 6600000 in
private theorem nearT (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1-y) :
    0 ≤ T (4*(x+2)-3*(x+2)*y) (x+2) (4*(x+2)-3*(x+2)*y) := by
  suffices 0 ≤ 839808 * T (4*(x+2)-3*(x+2)*y) (x+2) (4*(x+2)-3*(x+2)*y) by linarith only [this]
  have e : 839808 * T (4*(x+2)-3*(x+2)*y) (x+2) (4*(x+2)-3*(x+2)*y) =
      (108589454600200 + 713953803901175*x + 1691054321782015*x^2 + 2088063233176640*x^3 +
        1527086034140920*x^4 + 689908320171200*x^5 + 189973349215360*x^6 + 29336194424960*x^7 +
        1953261592480*x^8)*(1-y)^8 +
      (7617670715304650 + 29976911821467505*x + 51518342431456730*x^2 + 50509343184011860*x^3 +
        30900899632376000*x^4 + 12080730561832960*x^5 + 2947596855553280*x^6 + 410397898199680*x^7 +
        24965799810560*x^8)*y*(1-y)^7 +
      (17156689969767370 + 65722315379038055*x + 110024066765844955*x^2 + 105134143094672360*x^3 +
        62719228013214580*x^4 + 23919913223776640*x^5 + 5695361931561280*x^6 + 774048692983040*x^7 +
        45974462982400*x^8)*y^2*(1-y)^6 +
      (16812581432507690 + 63213133139372365*x + 103867901907452120*x^2 + 97416648295243300*x^3 +
        57039256389902720*x^4 + 21349934784047200*x^5 + 4988784635911040*x^6 + 665340647119360*x^7 +
        38775236648960*x^8)*y^3*(1-y)^5 +
      (9213651168247210 + 34080572909515745*x + 55087512574832215*x^2 + 50821091600193080*x^3 +
        29267640795629560*x^4 + 10773960524178800*x^5 + 2475705211790800*x^6 + 324663219948800*x^7 +
        18603202422400*x^8)*y^4*(1-y)^4 +
      (3046050676375790 + 11097199845428515*x + 17666056702199810*x^2 + 16050498398531740*x^3 +
        9102664077362960*x^4 + 3299676751814800*x^5 + 746604517281440*x^6 + 96405797458240*x^7 +
        5439035947520*x^8)*y^5*(1-y)^3 +
      (607492212320590 + 2181508330687325*x + 3423147901016725*x^2 + 3065635171087160*x^3 +
        1713765084614260*x^4 + 612368019462800*x^5 + 136584412906480*x^6 + 17385965861120*x^7 +
        966994909120*x^8)*y^6*(1-y)^2 +
      (67686645432350 + 239729439119455*x + 371043030090860*x^2 + 327782832506860*x^3 +
        180767351274320*x^4 + 63727181434960*x^5 + 14025035397440*x^6 + 1761764680000*x^7 +
        96713181440*x^8)*y^7*(1-y) +
      (3250423338550 + 11358856859300*x + 17348818297690*x^2 + 15125921738600*x^3 +
        8233967425480*x^4 + 2865769184000*x^5 + 622783080160*x^6 + 77269155200*x^7 +
        4190864320*x^8)*y^8 := by
    unfold T blend width bound s₁ s₃ s₅ s₇ v
    ring
  rw [e]
  positivity

set_option maxHeartbeats 6600000 in
private theorem farQ (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ Q (4*(x+1)+t) (x+1) (4*(x+1)) := by
  suffices 0 ≤ 324 * Q (4*(x+1)+t) (x+1) (4*(x+1)) by linarith only [this]
  have e : 324 * Q (4*(x+1)+t) (x+1) (4*(x+1)) =
      (7776 + 32724*x + 51021*x^2 + 34974*x^3 +
        8897*x^4) +
      (24300 + 68202*x + 63666*x^2 + 19764*x^3)*t +
      (4860 + 9234*x + 4374*x^2)*t^2 +
      (324 + 324*x)*t^3 := by
    unfold Q s₃ v
    ring
  rw [e]
  positivity

set_option maxHeartbeats 6600000 in
private theorem farR (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ R (4*(x+1)+t) (x+1) (4*(x+1)) := by
  suffices 0 ≤ 324 * R (4*(x+1)+t) (x+1) (4*(x+1)) by linarith only [this]
  have e : 324 * R (4*(x+1)+t) (x+1) (4*(x+1)) =
      (7128 + 32562*x + 52515*x^2 + 36270*x^3 +
        9221*x^4) +
      (24624 + 68526*x + 63666*x^2 + 19764*x^3)*t +
      (4860 + 9234*x + 4374*x^2)*t^2 +
      (324 + 324*x)*t^3 := by
    unfold R bound s₁ s₃ v
    ring
  rw [e]
  positivity

set_option maxHeartbeats 6600000 in
private theorem farT (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ T (4*(x+2)+t) (x+2) (4*(x+2)) := by
  suffices 0 ≤ 839808 * T (4*(x+2)+t) (x+2) (4*(x+2)) by linarith only [this]
  have e : 839808 * T (4*(x+2)+t) (x+2) (4*(x+2)) =
      (108589454600200 + 713953803901175*x + 1691054321782015*x^2 + 2088063233176640*x^3 +
        1527086034140920*x^4 + 689908320171200*x^5 + 189973349215360*x^6 + 29336194424960*x^7 +
        1953261592480*x^8) +
      (1355123070101580 + 4697164236434730*x + 6967492377888420*x^2 + 5733736694250240*x^3 +
        2827307891366400*x^4 + 835430189322240*x^5 + 136977964529280*x^6 + 9614222511360*x^7)*t +
      (748741611683280 + 2188470006626940*x + 2664052793628660*x^2 + 1728805867209600*x^3 +
        630772699060800*x^4 + 122686820184960*x^5 + 9938269683840*x^6)*t^2 +
      (184348278464400 + 446845846029480*x + 433165535071200*x^2 + 209908196236800*x^3 +
        50848354972800*x^4 + 4925835659520*x^5)*t^3 +
      (25094586672000 + 48613759923600*x + 35313455466000*x^2 + 11399800291200*x^3 +
        1379853921600*x^4)*t^4 +
      (1974474688320 + 2874316013280*x + 1394742628800*x^2 + 225586425600*x^3)*t^5 +
      (84798213120 + 82850558400*x + 20235873600*x^2)*t^6 +
      (1553644800 + 776822400*x)*t^7 := by
    unfold T blend width bound s₁ s₃ s₅ s₇ v
    ring
  rw [e]
  positivity

set_option maxHeartbeats 6600000 in
private theorem unit (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ T (5+t) 1 4 := by
  suffices 0 ≤ 64 * T (5+t) 1 4 by linarith only [this]
  have e : 64 * T (5+t) 1 4 =
      2335193775 +
      5080829895*t +
      3602940240*t^2 +
      1291239300*t^3 +
      265268400*t^4 +
      31910480*t^5 +
      2104960*t^6 +
      59200*t^7 := by
    unfold T blend width bound s₁ s₃ s₅ s₇ v
    ring
  rw [e]
  positivity

variable {h L : ℕ}

private theorem cover (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ)
    (near : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ 1-y →
      0 ≤ f (4*(x+a)-3*(x+a)*y) (x+a) (4*(x+a)-3*(x+a)*y))
    (far : ∀ x t, 0 ≤ x → 0 ≤ t → 0 ≤ f (4*(x+a)+t) (x+a) (4*(x+a)))
    (p : 0 < (L:ℝ)) (w : a ≤ L) (l : L ≤ h) : 0 ≤ f h L (B h L) := by
  have a₁ : (L:ℝ) - a + a = L := sub_add_cancel _ _
  rcases le_total h (4*L) with u|u
  · have g : (h:ℝ) ≤ 4*L := by exact_mod_cast u
    have k : (L:ℝ) ≤ h := by exact_mod_cast l
    let y := (4*(L:ℝ) - h) / (3*L)
    have v : 0 ≤ y := div_nonneg (sub_nonneg.mpr g) (by positivity)
    have t : y ≤ 1 := by
      unfold y
      rw [div_le_iff₀ (by positivity : 0 < 3*(L:ℝ))]
      linarith
    have e : 4*(L:ℝ)-3*L*y = h := by unfold y;field_simp;ring
    have z := near _ _ (sub_nonneg.mpr w) v (sub_nonneg.mpr t)
    rw [a₁,e] at z
    rw [B,min_eq_left u]
    exact z
  · have g : 4*(L:ℝ) ≤ h := by exact_mod_cast u
    have z := far _ _ (sub_nonneg.mpr w) (sub_nonneg.mpr g)
    rw [a₁,add_sub_cancel] at z
    simpa only [B,min_eq_right u,Nat.cast_mul,Nat.cast_ofNat] using z

theorem cubic (w : 1 ≤ L) (l : L ≤ h) : 0 ≤ bare h L 3 :=
  (cover Q 1 nearQ farQ (by exact_mod_cast w : 0 < (L:ℝ))
    (by exact_mod_cast w) l).trans (lowerQ w l)

theorem joint (w : 1 ≤ L) (l : L ≤ h) : 0 ≤ moment h L 1 + moment h L 3 :=
  (cover R 1 nearR farR (by exact_mod_cast w : 0 < (L:ℝ))
    (by exact_mod_cast w) l).trans (lowerR w l)

theorem combined (w : 1 ≤ L) (l : L < h) (e : h ≠ 4 ∨ L ≠ 1) :
    0 ≤ blend (width h) (moment h L 1) (moment h L 3) (moment h L 5) (moment h L 7) := by
  refine le_trans ?_ (lowerT w l.le)
  by_cases a : 2 ≤ L
  · exact cover T 2 nearT farT (by exact_mod_cast w : 0 < (L:ℝ))
      (by exact_mod_cast a) l.le
  have b : L = 1 := by omega
  subst L
  by_cases d : h < 5
  · rcases show h = 2 ∨ h = 3 by omega with rfl|rfl <;>
      norm_num [T,B,blend,width,bound,s₁,s₃,s₅,s₇,v]
  have j : (5:ℝ) ≤ h := by exact_mod_cast (show 5 ≤ h by omega)
  have u := unit _ (sub_nonneg.mpr j)
  rw [add_sub_cancel] at u
  norm_num [B,min_eq_right (by omega : 4*1 ≤ h)]
  exact u

end Dipolar.TailCertificate
