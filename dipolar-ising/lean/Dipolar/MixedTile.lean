module

public import Dipolar.ColumnCriterion

/-!
# Plaquettes with independent horizontal and vertical displacements
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.LinearFilter
open Dipolar.FiniteChange
open Dipolar.LocalTriangle (localCost)
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open scoped Classical
namespace Dipolar.MixedTile

def field (a b : Site) (x : Config) :=
  spin 0 x - spin 0 (shift a x) - spin 0 (shift b x) + spin 0 (shift (a+b) x)
def freq (a b : Site) (k : Space) := (1-wave a k)*(1-wave b k)
def mult (a b : Site) (k : Space) := (1-mode a k)*(1-mode b k)
def tile (i r : ℕ) (x : Config) := (field (-(i:ℤ),0) (0,r) x)^2 / 4
def factor (i r : ℕ) (k : Space) := mult (-(i:ℤ),0) (0,r) k

@[fun_prop] theorem cont (i r : ℕ) : Continuous (tile i r) := by unfold tile field;fun_prop
@[fun_prop] theorem contF (i r : ℕ) : Continuous (factor i r) := by unfold factor mult;fun_prop

theorem nonneg (i r : ℕ) (x : Config) : 0 ≤ tile i r x :=
  div_nonneg (sq_nonneg _) (by norm_num)

theorem response (a b : Site) : Response (field a b) (freq a b) := by
  have l := Neighbours.origin
  have f := ((l.sub (l.move a)).sub (l.move b)).add (l.move (a+b))
  have g : (fun k => (1:ℂ)-1*wave a k-1*wave b k+1*wave (a+b) k) = freq a b := by
    funext k
    rw [wave_add,freq]
    ring
  rw [g] at f
  exact f

theorem dot_freq (a b : Site) (k : Space) : dot (freq a b) (freq a b) k = 4 * mult a b k := by
  rw [dot,freq,map_mul,mul_mul_mul_comm,Neighbours.factor,Neighbours.factor,mult]
  norm_num [Complex.mul_re]
  ring

theorem average {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}
    (inv : Invariant μ) (p : Represents (pair μ) ν) (i r : ℕ) :
    (∫ x, tile i r x ∂μ) = ∫ k, factor i r k ∂(ν : Measure Space) := by
  unfold tile factor
  simp only [sq,integral_div]
  rw [covariance inv p (response ..) (response ..)]
  simp_rw [dot_freq,integral_const_mul]
  ring

theorem angles {x y : ℝ} {k : Space} (a : TriangleSymbol.Angles x y k) (i r : ℕ) :
    factor i r k = StripeContact.drop i x * StripeContact.drop r y := by
  unfold TriangleSymbol.Angles at a
  simp [factor,mult,a,StripeContact.drop,EdgeSeries.cosine]

end Dipolar.MixedTile
