module

public import Dipolar.EdgeAverage

/-!
# Exact axial contact at each ordinary crossing

The two scalar moment identities and the nonnegative interpolation
remainder are integrated against the actual inverse-cube interaction.
The resulting formula is valid at zero frequency as well.
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
open Dipolar.HermiteWeights Dipolar.HermiteEdge Dipolar.HermiteMoments
open Dipolar.EdgeSeries Dipolar.EdgeAverage Dipolar.FirstBand
open Dipolar.FourierSquare Dipolar.StripeEnergy Dipolar.Moments

namespace Dipolar.StripeContact

def drop (n : ℕ) (x : ℝ) := 1 - cosine x n
def R (h : ℕ) (x : ℝ) := EdgeMean.mean (rest h x)
def gap (h : ℕ) := 2 * (D false (h+1) - D false h)
def mass (h : ℕ) := ∑ n ∈ long h, H h n
def polynomial (h : ℕ) (x : ℝ) := ∑ n ∈ all h, H h n * drop n x

variable {h : ℕ}

theorem calibrated (w : 1 ≤ h) :
    (∑ n ∈ all h, H h n * n) - 2 * (∑ n ∈ long h, H h n * n) = s h := by
  have a := (full h Nat.cast).sub ((EdgeAverage.high h Nat.cast).times 2)
  have b := ((width h).times (h+1)).sub ((width (h+1)).times h)
  exact (a.congr (g := fun r => (h+1)*wall h r-h*wall (h+1) r)
    (fun _ p u => HermiteMoments.first w p u)).2.symm.trans b.2

theorem integrated (w : 1 ≤ h) (x : ℝ) :
    Average (rest h x) (dipole x 0 - dipole 0 0 + gap h - 4 * mass h + polynomial h x) := by
  have a := (EdgeAverage.line x).add (((width (h+1)).sub (width h)).times 2)
  have b : Average (fun r => ∑ i ∈ long h, raw h i r) (mass h) := by
    simpa only [mass,mul_one] using EdgeAverage.high h (fun _ => 1)
  refine ((a.sub (b.times 4)).add (full h (fun i => drop i x))).congr ?_
  intro r p u
  have k := interpolate w x p u
  have t := interpolate w 0 p u
  simp only [cosine,mul_zero,cos_zero,mul_one] at t
  simp only [drop,mul_sub,mul_one,sum_sub_distrib]
  linarith only [k,t,total h p u]

theorem exact_edge (w : 1 ≤ h) (x : ℝ) :
    R h x = dipole x 0 - dipole 0 0 + gap h - 4 * mass h + polynomial h x :=
  (integrated w x).2

theorem positive (w : 1 ≤ h) (x : ℝ) : 0 ≤ R h x :=
  (show Average (rest h x) (R h x) from ⟨(integrated w x).1,rfl⟩).nonnegative
    (fun _ p u => HermiteEdge.lower _ _ p u)

theorem contact (x : ℝ) (e : nodes h x = 0) : R h x = 0 := by
  simp [R,EdgeMean.mean,EdgeMean.weighted,rest,e]

theorem origin (w : 1 ≤ h) : R h 0 = gap h - 4 * mass h := by
  rw [exact_edge w]
  simp [polynomial,drop,cosine]

theorem price (w : 1 ≤ h) : reference (s h) h = dipole 0 0 - 2*s h - gap h := by
  have d : dipole 0 0 = (∑' a, PlaneKernel.interaction a)/2 := by
    simp [dipole,FourierSquare.mode]
  have p : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  unfold reference constant StripeLaw.value LineRigidity.widthEnergy s LineRigidity.crossing gap
  rw [d]
  field_simp
  ring

end Dipolar.StripeContact
