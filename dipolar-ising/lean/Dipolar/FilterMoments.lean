module

public import Dipolar.Neighbours

/-!
# Transferring the four polynomial terms to spins

Each identity holds for every spectral measure representing the
correlation. No ergodicity or symmetry of the spin law is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.LinearFilter
open Dipolar.Neighbours
open Dipolar.Corners (east north)
namespace Dipolar.FilterMoments

def mismatch (x : Config) := FirstSquare.parity (n x)
def tilt (x : Config) := D (spin 0) x * D boosted x
def defect (x : Config) := D (spin 0) x ^ 2

@[fun_prop] theorem contMismatch : Continuous mismatch := by
  unfold mismatch FirstSquare.parity; fun_prop
@[fun_prop] theorem contTilt : Continuous tilt := by unfold tilt; fun_prop
@[fun_prop] theorem contDefect : Continuous defect := by unfold defect; fun_prop

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem field_point (x : Config) : n x * spin 0 x = localQ x := by
  rw [n,mul_right_comm,spin_sq,one_mul]

theorem sign_sq (x : Config) : n x * n x = localQ x * localQ x := by
  rw [n,mul_mul_mul_comm,spin_sq,one_mul]

theorem first (inv : Invariant μ) (p : Represents (pair μ) ν) :
    (∫ x, n x ∂μ) = ∫ k, q k ∂(ν : Measure Space) := by
  unfold n
  rw [covariance inv p origin local_response]
  simp [dot]

theorem exchange (inv : Invariant μ) (p : Represents (pair μ) ν) :
    pair μ east + pair μ north = 2 * ∫ x, n x ∂μ := by
  rw [first inv p,q_def,integral_div,integral_add (Torus.integrable _) (Torus.integrable _),p,p]
  ring
where q_def : q = fun k => (mode east k + mode north k)/2 := rfl

theorem second (inv : Invariant μ) (p : Represents (pair μ) ν) :
    (∫ x, mismatch x ∂μ) = ∫ k, w k ∂(ν : Measure Space) := by
  have a (x) : mismatch x = localQ x * localQ x - 1/2 * n x := by
    rw [mismatch,FirstSquare.parity,mul_sub,sign_sq,mul_comm (n x)]
  have b (k) : w k = dot (fun k => (q k:ℂ)) (fun k => (q k:ℂ)) k - 1/2 * q k := by
    simp [w,dot,FirstSquare.parity]
    ring
  simp_rw [a,b]
  have h : Integrable (fun x => localQ x * localQ x) μ := Corners.integrable (by fun_prop)
  rw [integral_sub h ((Corners.integrable contN).const_mul _),
    integral_sub (dot_int local_response local_response) ((LinearFilter.integrable contq).const_mul _),
    integral_const_mul,integral_const_mul,first inv p,covariance inv p local_response local_response]

theorem squared (inv : Invariant μ) (p : Represents (pair μ) ν) :
    (∫ x, W x ^ 2 ∂μ) = ∫ k, w k ^ 2 ∂(ν : Measure Space) := by
  simp only [sq]
  rw [covariance inv p W_response W_response]
  simp [dot]

theorem plaquette (inv : Invariant μ) (p : Represents (pair μ) ν) :
    (∫ x, defect x ∂μ) = 16 * ∫ k, u k ∂(ν : Measure Space) := by
  have a (k) : dot (fun j => (1:ℂ) * d j) (fun j => (1:ℂ) * d j) k = 16 * u k := by
    simp only [dot,one_mul,mixed]
    norm_num
  unfold defect
  simp only [sq]
  rw [covariance inv p (difference origin) (difference origin)]
  simp_rw [a,integral_const_mul]

theorem tilted (inv : Invariant μ) (p : Represents (pair μ) ν) :
    (∫ x, tilt x ∂μ) = 16 * ∫ k, u k * (q k + 1/4) ∂(ν : Measure Space) := by
  have a (k) : dot (fun j => (1:ℂ) * d j) (fun j => ((q j+1/4:ℝ):ℂ)*d j) k =
      16 * (u k * (q k + 1/4)) := by
    rw [dot,one_mul,mul_comm (((q k+1/4:ℝ):ℂ)),← mul_assoc,mixed,Complex.mul_re]
    norm_num
    ring
  unfold tilt
  rw [covariance inv p (difference origin) (difference boost_response)]
  simp_rw [a,integral_const_mul]

end Dipolar.FilterMoments
