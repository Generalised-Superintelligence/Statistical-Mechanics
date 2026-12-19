module

public import Dipolar.EdgeTwo

/-!
# Polynomial tests for later crossing fields

At each of the first six crossings a uniform lower bound of 0.9
holds on every noncentral frequency. Test polynomials are needed
only for the central mode.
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
namespace Dipolar.ExchangeTest

def num (h : ℕ) (r : ℝ) := 1-r^(2*h+1) - (2*(h:ℝ)+1)*(1-r)*r^h
def den (h : ℕ) (r : ℝ) := (1-r)^2*(1+r^h)*(1+r^(h+1))
def f (h : ℕ) (r : ℝ) := num h r / den h r

theorem average (h : ℕ) : Average (f h) (s h) := by
  apply (((EdgeAverage.width h).times (h+1)).sub ((EdgeAverage.width (h+1)).times h)).congr
  intro r p u
  have a := sub_pos.mpr u
  unfold f num den wall WidthKernel.profile
  rw [pow_succ r (2*h),Nat.mul_comm 2 h,pow_mul,pow_succ r h]
  field_simp
  ring

theorem high {h : ℕ} (l : 0 < h) (b : h ≤ 6) {r : ℝ} (p : 0 < r) (a : r ≤ 1/400) :
    9/10 ≤ f h r := by
  have u : r < 1 := by linarith
  have e := sub_pos.mpr u
  have z (k : ℕ) (d : 0 < k) : r^k ≤ r := pow_le_of_le_one p.le u.le d.ne'
  have o (k : ℕ) (d : 0 < k) : (1-r)*(1+r^k) ≤ 1 := by
    linarith only [z k d,mul_pos p (pow_pos p k)]
  have v : den h r ≤ 1 := by
    rw [den,show (1-r)^2*(1+r^h)*(1+r^(h+1)) = ((1-r)*(1+r^h))*((1-r)*(1+r^(h+1))) by ring]
    exact (mul_le_of_le_one_right (by positivity) (o _ (Nat.succ_pos _))).trans (o h l)
  have m : 2*(h:ℝ)+1 ≤ 13 := by exact_mod_cast (show 2*h+1 ≤ 13 by omega)
  have t : (2*(h:ℝ)+1)*(1-r)*r^h ≤ 13*(1/400) :=
    mul_le_mul ((mul_le_of_le_one_right (by positivity) (by linarith : 1-r ≤ 1)).trans m)
      ((z h l).trans a) (by positivity) (by norm_num)
  rw [f,le_div_iff₀ (by unfold den; positivity),num]
  linarith only [v,t,z (2*h+1) (by omega),a]

theorem lower {h : ℕ} {x : ℝ} (l : 0 < h) (b : h ≤ 6) (v : Minorant (f h) x) :
    x + 22/1000 < s h := by
  obtain ⟨g,y,t,d,e⟩ := v
  have a := EdgeMean.lower (average h).1 t e (fun _ p u => high l b p u)
  rw [(average h).2] at a
  linarith only [a,d,TransverseTail.first.1]

theorem monotone : StrictMono s := Moments.crossing_order false

end Dipolar.ExchangeTest
