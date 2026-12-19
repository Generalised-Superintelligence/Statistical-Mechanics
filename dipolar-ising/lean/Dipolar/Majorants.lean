module

public import Dipolar.ProfileCurve

/-!
# Scalar estimates for the smooth reference profiles

Each comparison is proved by writing the difference as a sum of
nonnegative multiples of sⁱ(1−s)ʲ. In the final estimate the
corresponding interval is [0,1/64].
-/

@[expose] public section
noncomputable section
open Dipolar.ProfileCurve Dipolar.WindowProfile
open Dipolar.WideProfile (B)

namespace Dipolar.Majorants

def D (s : ℝ) := B2 s + 1/16

def q0 (s : ℝ) := (a s 0)^2*(n s)^2/2 + (b s (1/256))^4/4
def q1 (s : ℝ) := 3/4*a s 0*(n s)^2 + (a s 0)^2*n s + 1/4*(b s (1/256))^3
def q2 (s : ℝ) := 9/16*(n s)^2 + 3*a s 0*n s + (a s 0)^2 + 3/16*(b s (1/256))^2
def r0 (s : ℝ) := (a s 0)^2 + (b s (1/256))^2 + (n s)^2
def r1 (s : ℝ) := 3/2*a s 0 + 1/2*b s (1/256) + 2*n s
def g0 (s : ℝ) := a s 0*(n s)^2 + (b s 0)^3
def g1 (s : ℝ) := 3/4*(n s)^2 + 2*a s 0*n s + 3/4*(b s 0)^2

variable {s : ℝ}

set_option maxHeartbeats 1500000

theorem F1_low (p : 0 ≤ s) (t : s ≤ 1) :
    -3/2 ≤ F1 s := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 100000 * ((F1 s) - (-3/2)) =
      20877*(1-s)^3 +
      357273*s*(1-s)^2 +
      405066*s^2*(1-s) +
      209142*s^3 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 100000 * ((F1 s) - (-3/2)) := by
    rw [v]
    positivity
  linarith only [w]

theorem F1_high (p : 0 ≤ s) (t : s ≤ 1) :
    F1 s ≤ 3/5 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 100000 * ((3/5) - (F1 s)) =
      189123*(1-s)^3 +
      272727*s*(1-s)^2 +
      224934*s^2*(1-s) +
      858*s^3 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 100000 * ((3/5) - (F1 s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem F2_low (p : 0 ≤ s) (t : s ≤ 1) :
    0 ≤ F2 s := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 50000 * ((F2 s) - (0)) =
      147321*(1-s)^2 +
      47793*s*(1-s) +
      111180*s^2 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 50000 * ((F2 s) - (0)) := by
    rw [v]
    positivity
  linarith only [w]

theorem F2_high (p : 0 ≤ s) (t : s ≤ 1) :
    F2 s ≤ 3 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 50000 * ((3) - (F2 s)) =
      2679*(1-s)^2 +
      252207*s*(1-s) +
      38820*s^2 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 50000 * ((3) - (F2 s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem B1_low (p : 0 ≤ s) (t : s ≤ 1) :
    0 ≤ B1 s := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 100000 * ((B1 s) - (0)) =
      42999*(1-s)^6 +
      255288*s*(1-s)^5 +
      780117*s^2*(1-s)^4 +
      1135032*s^3*(1-s)^3 +
      1466334*s^4*(1-s)^2 +
      730560*s^5*(1-s) +
      285947*s^6 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 100000 * ((B1 s) - (0)) := by
    rw [v]
    positivity
  linarith only [w]

theorem B1_high (p : 0 ≤ s) (t : s ≤ 1) :
    B1 s ≤ 3 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 100000 * ((3) - (B1 s)) =
      257001*(1-s)^6 +
      1544712*s*(1-s)^5 +
      3719883*s^2*(1-s)^4 +
      4864968*s^3*(1-s)^3 +
      3033666*s^4*(1-s)^2 +
      1069440*s^5*(1-s) +
      14053*s^6 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 100000 * ((3) - (B1 s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem B2_low (p : 0 ≤ s) (t : s ≤ 1) :
    -1/32 ≤ B2 s := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 100000 * ((B2 s) - (-1/32)) =
      419*(1-s)^5 +
      299419*s*(1-s)^4 +
      315878*s^2*(1-s)^3 +
      2491490*s^3*(1-s)^2 +
      735757*s^4*(1-s) +
      988247*s^5 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 100000 * ((B2 s) - (-1/32)) := by
    rw [v]
    positivity
  linarith only [w]

theorem B2_high (p : 0 ≤ s) (t : s ≤ 1) :
    D s ≤ 10 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 50000 * ((10) - (D s)) =
      498228*(1-s)^5 +
      2342478*s*(1-s)^4 +
      4826436*s^2*(1-s)^3 +
      3738630*s^3*(1-s)^2 +
      2124309*s^4*(1-s) +
      4314*s^5 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 50000 * ((10) - (D s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem weighted_length (p : 0 ≤ s) (t : s ≤ 1) :
    (B s+41/100000*s) * (n s)^2 ≤ 101/100 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 100000 * ((101/100) - ((B s+41/100000*s) * (n s)^2)) =
      101000*(1-s)^9 +
      736840*s*(1-s)^8 +
      2436292*s^2*(1-s)^7 +
      4659856*s^3*(1-s)^6 +
      5826149*s^4*(1-s)^5 +
      4640999*s^5*(1-s)^4 +
      2348172*s^6*(1-s)^3 +
      702895*s^7*(1-s)^2 +
      94900*s^8*(1-s) +
      992*s^9 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 100000 * ((101/100) - ((B s+41/100000*s) * (n s)^2)) := by
    rw [v]
    positivity
  linarith only [w]

theorem cost_error (p : 0 ≤ s) (t : s ≤ 1) :
    s*((n s)^4/12+(n s)^2/2+1/4) ≤ 1 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 12 * ((1) - (s*((n s)^4/12+(n s)^2/2+1/4))) =
      12*(1-s)^5 +
      17*s*(1-s)^4 +
      4*s^2*(1-s)^3 +
      0*s^3*(1-s)^2 +
      4*s^4*(1-s) +
      2*s^5 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 12 * ((1) - (s*((n s)^4/12+(n s)^2/2+1/4))) := by
    rw [v]
    positivity
  linarith only [w]

theorem side_error (p : 0 ≤ s) (t : s ≤ 1) :
    s*(2*(n s)^2+2) ≤ 5 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 1 * ((5) - (s*(2*(n s)^2+2))) =
      5*(1-s)^3 +
      5*s*(1-s)^2 +
      3*s^2*(1-s) +
      1*s^3 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 1 * ((5) - (s*(2*(n s)^2+2))) := by
    rw [v]
    positivity
  linarith only [w]

theorem long_cost (p : 0 ≤ s) (t : s ≤ 1) :
    D s * (n s)^4/12 + 2 * B1 s * (n s)^3/3 + B s * (n s)^2 ≤ 4 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 600000 * ((4) - (D s * (n s)^4/12 + 2 * B1 s * (n s)^3/3 + B s * (n s)^2)) =
      995680*(1-s)^9 +
      7757800*s*(1-s)^8 +
      33098840*s^2*(1-s)^7 +
      69079826*s^3*(1-s)^6 +
      88086246*s^4*(1-s)^5 +
      78032934*s^5*(1-s)^4 +
      45718228*s^6*(1-s)^3 +
      15524354*s^7*(1-s)^2 +
      2591713*s^8*(1-s) +
      160724*s^9 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 600000 * ((4) - (D s * (n s)^4/12 + 2 * B1 s * (n s)^3/3 + B s * (n s)^2)) := by
    rw [v]
    positivity
  linarith only [w]

theorem near_cost (p : 0 ≤ s) (t : s ≤ 1) :
    D s * q0 s + 2 * B1 s * q1 s + B s * q2 s ≤ 5 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 858993459200000 * ((5) - (D s * q0 s + 2 * B1 s * q1 s + B s * q2 s)) =
      345913592599060*(1-s)^9 +
      1247181608117246*s*(1-s)^8 +
      14043245476312884*s^2*(1-s)^7 +
      22454431196547386*s^3*(1-s)^6 +
      17594978687645297*s^4*(1-s)^5 +
      18777409589358320*s^5*(1-s)^4 +
      15896907717763778*s^6*(1-s)^3 +
      7717810934875894*s^7*(1-s)^2 +
      2315423289475933*s^8*(1-s) +
      314460882993850*s^9 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 858993459200000 * ((5) - (D s * q0 s + 2 * B1 s * q1 s + B s * q2 s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem side_cost (p : 0 ≤ s) (t : s ≤ 1) :
    D s * r0 s + 2 * B1 s * r1 s + B s * (13/4) ≤ 40 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 3276800000 * ((40) - (D s * r0 s + 2 * B1 s * r1 s + B s * (13/4))) =
      113460913556*(1-s)^7 +
      742034470230*s*(1-s)^6 +
      2241676518644*s^2*(1-s)^5 +
      3345243071996*s^3*(1-s)^4 +
      3038982044165*s^4*(1-s)^3 +
      1629336510698*s^5*(1-s)^2 +
      393689096425*s^6*(1-s) +
      15875385658*s^7 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 3276800000 * ((40) - (D s * r0 s + 2 * B1 s * r1 s + B s * (13/4))) := by
    rw [v]
    positivity
  linarith only [w]

theorem shift_size (p : 0 ≤ s) (t : s ≤ 1) :
    B s * g0 s ≤ 7/10 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 6400000 * ((7/10) - (B s * g0 s)) =
      4480000*(1-s)^10 +
      31040320*s*(1-s)^9 +
      99523344*s^2*(1-s)^8 +
      188283132*s^3*(1-s)^7 +
      248366391*s^4*(1-s)^6 +
      224439405*s^5*(1-s)^5 +
      142970822*s^6*(1-s)^4 +
      65041380*s^7*(1-s)^3 +
      19877322*s^8*(1-s)^2 +
      3413442*s^9*(1-s) +
      181419*s^10 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 6400000 * ((7/10) - (B s * g0 s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem shift_change (p : 0 ≤ s) (t : s ≤ 1) :
    B1 s * g0 s + B s * g1 s ≤ 4 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 6400000 * ((4) - (B1 s * g0 s + B s * g1 s)) =
      11840320*(1-s)^9 +
      107428800*s*(1-s)^8 +
      396459684*s^2*(1-s)^7 +
      900353454*s^3*(1-s)^6 +
      1211667873*s^4*(1-s)^5 +
      1058830575*s^5*(1-s)^4 +
      616305468*s^6*(1-s)^3 +
      221417704*s^7*(1-s)^2 +
      41638522*s^8*(1-s) +
      2607810*s^9 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 6400000 * ((4) - (B1 s * g0 s + B s * g1 s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem shift_curve (p : 0 ≤ s) (t : s ≤ 1) :
    B s * ((n s)^2 + 3*(b s (1/64))^2) ≤ 3 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 409600000 * ((3) - (B s * ((n s)^2 + 3*(b s (1/64))^2))) =
      1228800000*(1-s)^9 +
      9809692059*s*(1-s)^8 +
      35252862675*s^2*(1-s)^7 +
      73638113979*s^3*(1-s)^6 +
      99285414597*s^4*(1-s)^5 +
      87112995792*s^5*(1-s)^4 +
      49117260550*s^6*(1-s)^3 +
      16743635265*s^7*(1-s)^2 +
      2835196524*s^8*(1-s) +
      99272867*s^9 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 409600000 * ((3) - (B s * ((n s)^2 + 3*(b s (1/64))^2))) := by
    rw [v]
    positivity
  linarith only [w]

theorem side_size (p : 0 ≤ s) (t : s ≤ 1) :
    2*B s * n s ≤ 5/2 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 50000 * ((5/2) - (2*B s * n s)) =
      125000*(1-s)^8 +
      914002*s*(1-s)^7 +
      2943719*s^2*(1-s)^6 +
      5367811*s^3*(1-s)^5 +
      6119162*s^4*(1-s)^4 +
      4276096*s^5*(1-s)^3 +
      1796170*s^6*(1-s)^2 +
      386244*s^7*(1-s) +
      25033*s^8 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 50000 * ((5/2) - (2*B s * n s)) := by
    rw [v]
    positivity
  linarith only [w]

theorem side_change (p : 0 ≤ s) (t : s ≤ 1) :
    2*(B1 s * n s + B s) ≤ 42/5 := by
  have h : 0 ≤ (1-s) := by linarith
  have v : 50000 * ((42/5) - (2*(B1 s * n s + B s))) =
      334002*(1-s)^7 +
      2343426*s*(1-s)^6 +
      6747837*s^2*(1-s)^5 +
      10962045*s^3*(1-s)^4 +
      9660768*s^4*(1-s)^3 +
      5016360*s^5*(1-s)^2 +
      1223724*s^6*(1-s) +
      34086*s^7 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 50000 * ((42/5) - (2*(B1 s * n s + B s))) := by
    rw [v]
    positivity
  linarith only [w]

theorem small_B (p : 0 ≤ s) (t : s ≤ 1/64) :
    B s ≤ s/2 := by
  have h : 0 ≤ (1-64*s) := by linarith
  have v : 439804651110400000 * ((s/2) - (B s)) =
      0*(1-64*s)^7 +
      481105056628736*(64*s)*(1-64*s)^6 +
      2888083112460288*(64*s)^2*(1-64*s)^5 +
      7223008334708736*(64*s)^3*(1-64*s)^4 +
      9633322518446080*(64*s)^4*(1-64*s)^3 +
      7226172139008000*(64*s)^5*(1-64*s)^2 +
      2890624848573376*(64*s)^6*(1-64*s) +
      481744949069341*(64*s)^7 := by
    norm_num [q0,q1,q2,r0,r1,g0,g1,D,a,b,n,B,F1,F2,B1,B2,WideProfile.b,Reciprocal.eval];ring
  have w : 0 ≤ 439804651110400000 * ((s/2) - (B s)) := by
    rw [v]
    positivity
  linarith only [w]

end Dipolar.Majorants
