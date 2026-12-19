module

public import Continuum.DilatedTangent

/-!
# Power separation between packet width, partition width and curvature
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric InnerProductSpace
open scoped Classical ENNReal InnerProductSpace
open Continuum.TangentTiles (Accurate)
open Continuum.BallPartition (Local)
open Continuum.SlabSize (slab)
open scoped Pointwise
open Continuum.Band (Window)
open Continuum.WholeSpace (angular)
open Continuum.AngularBand (occupied)
open Continuum.ScaledMixed (scale)
open Continuum.PatchFlatness (Quadratic)
open Filter Topology
open Continuum.Rates (Scale Poly Rapid)
namespace Continuum.PatchScale

variable {d m : ℕ} {ρ r C V : ℝ}

def exponent (d : ℕ) : ℝ := ((d:ℝ)+5)⁻¹

def size (d : ℕ) (ρ : ℝ) := ρ ^ exponent d

def count (m : ℕ) (r : ℝ) := m + ⌈r⌉₊

theorem pos (d : ℕ) : 0 < exponent d := by unfold exponent; positivity

theorem large (d : ℕ) (h : 1 ≤ ρ) : 1 ≤ size d ρ :=
  Real.one_le_rpow h (pos d).le

theorem power (d : ℕ) (h : 1 ≤ ρ) : (size d ρ)^(d+5) = ρ := by
  have p := zero_le_one.trans h
  rw [size,← Real.rpow_mul_natCast p,exponent,Nat.cast_add,Nat.cast_ofNat,
    inv_mul_cancel₀ (by positivity),Real.rpow_one]

theorem many (m : ℕ) (l : 1 ≤ r) :
    m < count m r ∧ r ≤ (count m r:ℝ) ∧ (count m r:ℝ) ≤ ((m:ℝ)+2)*r := by
  have w : 0 < r := zero_lt_one.trans_le l
  unfold count
  rw [Nat.cast_add]
  refine ⟨Nat.lt_add_of_pos_right (Nat.ceil_pos.mpr w),?_,?_⟩
  · exact (Nat.le_ceil r).trans (le_add_of_nonneg_left (by positivity))
  nlinarith [Nat.ceil_lt_add_one w.le,show 0 ≤ (m:ℝ) by positivity]

theorem cost (p : 0 < C) (v : 0 ≤ V) (k : 1 ≤ ρ) (h : 1 ≤ r) (e : r^(d+5) = ρ)
    (m : ℕ) :
    3 * ((C*ρ⁻¹) * (4*(4*(count m r:ℝ)*r))^2) * ((2*r)^d*V)
      ≤ 3*C*(16*((m:ℝ)+2))^2*(2:ℝ)^d*V * r⁻¹ := by
  have a := (many m h).2.2
  have b := zero_lt_one.trans_le h
  have c := zero_lt_one.trans_le k
  have z : 4*(4*(count m r:ℝ)*r) ≤ 4*(4*(((m:ℝ)+2)*r)*r) := by gcongr
  calc
    _ ≤ 3 * ((C*ρ⁻¹) * (4*(4*(((m:ℝ)+2)*r)*r))^2) * ((2*r)^d*V) := by gcongr
    _ = 3*C*(16*((m:ℝ)+2))^2*2^d*V*r⁻¹ := by
      rw [← e,pow_add,mul_pow]
      field_simp
      ring

theorem rapid {b : Scale} {ρ : ℕ → ℝ} (d : ℕ) (h : ∀ i, 1 ≤ ρ i)
    (k : Rapid b (fun i => (ρ i)⁻¹)) :
    Rapid b (fun i => (size d (ρ i))⁻¹) := by
  have p (i) := zero_le_one.trans (h i)
  refine (k.rpow (Eventually.of_forall fun i => inv_nonneg.mpr (p i)) (pos d)).congr ?_
  exact Eventually.of_forall fun i => Real.inv_rpow (p i) _

end Continuum.PatchScale
