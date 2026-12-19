module

public import Dipolar.LinearFilter
public import Dipolar.FirstSquare

/-!
# The neighbour average and the mixed difference

The operators Q and D act on the translated spin field. Their Fourier
multipliers are q and (1-z₁)(1-z₂), with |D|² = 16u. The filter W
tests whether a configuration has frequencies only at q = 0 or 1/2.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.LinearFilter
open Dipolar.Corners (east north)
namespace Dipolar.Neighbours

def Q (f : Signal) (x : Config) :=
  (f (shift east x) + f (shift (-east) x) + f (shift north x) + f (shift (-north) x)) / 4
def D (f : Signal) (x : Config) :=
  f x - f (shift east x) - f (shift north x) + f (shift (east+north) x)
def localQ := Q (spin 0)
def n (x : Config) := spin 0 x * localQ x
def W (x : Config) := Q localQ x - 1/2 * localQ x
def boosted (x : Config) := localQ x + 1/4 * spin 0 x

def q (k : Space) := (mode east k + mode north k)/2
def u (k : Space) := (1-mode east k)*(1-mode north k)/4
def d (k : Space) := (1-wave east k)*(1-wave north k)
def w (k : Space) := FirstSquare.parity (q k)

@[fun_prop] theorem contQ {f : Config → ℝ} (h : Continuous f) : Continuous (Q f) := by
  unfold Q; fun_prop
@[fun_prop] theorem contD {f : Config → ℝ} (h : Continuous f) : Continuous (D f) := by
  unfold D; fun_prop
@[fun_prop] theorem contLocal : Continuous localQ := contQ (Corners.continuous_spin _)
@[fun_prop] theorem contN : Continuous n := by unfold n; fun_prop
@[fun_prop] theorem contW : Continuous W := by unfold W; fun_prop
@[fun_prop] theorem contBoosted : Continuous boosted := by unfold boosted; fun_prop
@[fun_prop] theorem contMode (a : Site) : Continuous (mode a) := Torus.continuous _
@[fun_prop] theorem contq : Continuous q := by unfold q; fun_prop
@[fun_prop] theorem contu : Continuous u := by unfold u; fun_prop
@[fun_prop] theorem contw : Continuous w := by unfold w FirstSquare.parity; fun_prop

theorem norm_one (a : Site) (k : Space) : conj (wave a k) * wave a k = 1 := by
  rw [← wave_neg,← wave_add,neg_add_cancel,wave_zero]

theorem twice (a : Site) (k : Space) : wave a k + wave (-a) k = 2 * (mode a k:ℂ) := by
  rw [wave_neg,mode,Complex.add_conj]
  push_cast; rfl

theorem factor (a : Site) (k : Space) :
    conj (1-wave a k) * (1-wave a k) = 2 * (1-(mode a k:ℂ)) := by
  rw [map_sub,map_one]
  have e := twice a k
  rw [wave_neg] at e
  linear_combination norm_one a k - e

theorem mixed (k : Space) : conj (d k) * d k = 16 * (u k:ℂ) := by
  rw [d,map_mul,mul_mul_mul_comm,factor,factor,u]
  push_cast
  ring

variable {f : Signal} {s : Symbol}

theorem average (l : Response f s) : Response (Q f) (fun k => s k * (q k:ℂ)) := by
  have b := (((l.move east).add (l.move (-east))).add (l.move north)).add (l.move (-north))
  have a : (fun x => (1/4:ℝ)*(f (shift east x) + f (shift (-east) x) +
      f (shift north x) + f (shift (-north) x))) = Q f := by funext x; unfold Q; ring
  have e : (fun k => ((1/4:ℝ):ℂ)*(s k*wave east k + s k*wave (-east) k +
      s k*wave north k + s k*wave (-north) k)) = fun k => s k * (q k:ℂ) := by
    funext k
    rw [add_assoc (_+_) _ _,← mul_add,← mul_add,twice,twice,q]
    push_cast
    ring
  simpa only [a,e] using b.scale (1/4)

theorem difference (l : Response f s) : Response (D f) (fun k => s k * d k) := by
  have b := ((l.sub (l.move east)).sub (l.move north)).add (l.move (east+north))
  have e : (fun k => s k - s k * wave east k - s k * wave north k + s k * wave (east+north) k) =
      fun k => s k * d k := by
    funext k
    rw [wave_add,d]
    ring
  rw [e] at b
  exact b

theorem origin : Response (spin 0) (fun _ => 1) := by
  have e : ⇑(wave 0) = fun _ => 1 := funext wave_zero
  rw [← e]; exact .site _

theorem local_response : Response localQ (fun k => (q k:ℂ)) := by
  simpa only [one_mul,localQ] using average origin

theorem boost_response : Response boosted (fun k => ((q k+1/4:ℝ):ℂ)) := by
  unfold boosted
  simpa only [Complex.ofReal_add,mul_one] using local_response.add (origin.scale (1/4))

theorem W_response : Response W (fun k => (w k:ℂ)) := by
  have h := (average local_response).sub (local_response.scale (1/2))
  have e : (fun k => (q k:ℂ)*q k - ((1/2:ℝ):ℂ)*q k) = fun k => (w k:ℂ) := by
    funext k; unfold w FirstSquare.parity; push_cast; ring
  rw [e] at h
  exact h

end Dipolar.Neighbours
