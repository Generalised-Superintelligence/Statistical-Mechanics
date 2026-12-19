module

public import Dipolar.RegionShift
public import Dipolar.TiledSquare
public import Thermal.HullTests

/-!
# Neutral means by deleting one boundary layer

Instead of taking a thermodynamic limit, compare the gas with a short
translate of itself. The antiperiodic symmetry changes the sign of a
spin reading. After wrapping a common cell, the discrepancy between
the two readings costs only the symmetric difference of the domains.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.EdgeBoundary
open Dipolar.RegionShift Dipolar.TiledSquare
open Dipolar.SpectralLaw (interval)
open Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.HullTests
namespace Dipolar.CollarMean

def partner (n : ℕ) (a i : Site) := wrap n (a+i)

def motion (n : ℕ) (a i : Site) := partner n a i - i

theorem short (n : ℕ) (a i : Site) (m : i ∈ SpectralLaw.box n) : LatticeDecay.size (motion n a i) ≤ 2*n := by
  have v : partner n a i ∈ SpectralLaw.box n := TiledSquare.mem ..
  simp only [SpectralLaw.box,interval,mem_product,mem_Icc] at m v
  simp only [motion,LatticeDecay.size,Prod.fst_sub,Prod.snd_sub]
  omega

theorem average (n : ℕ) (a : Site) (f : Site → ℝ) (x : Site) :
    2 * (∑ i ∈ SpectralLaw.box n, f (x+i)) =
      ∑ i ∈ SpectralLaw.box n, (f (x+i) + f (x+partner n a i)) := by
  rw [sum_add_distrib,show (∑ i ∈ SpectralLaw.box n, f (x+partner n a i)) = ∑ i ∈ SpectralLaw.box n, f (x+i)
    from reindex n a (fun j => f (x+j)),two_mul]

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable {G : Model Site Γ} {D : Finset Site} {Y : Site → Γ → ℝ}
variable {valid : Finset Site → (Γ → ℝ) → Prop} {η B : ℝ}

theorem pair (u : Dilute G valid η B) (w : valid D 0) (t : localTest G Y)
    (S : Finset Site) (i j : Site) (v : valid (translate D (j-i)) 0)
    (sym : ∀ x, avg G (translate D (j-i)) 0 (Y (x+j)) = - avg G D 0 (Y (x+i))) :
    ∑ x ∈ S, |avg G D 0 (Y (x+i)) + avg G D 0 (Y (x+j))| ≤
      4 * LatticeDecay.size (j-i) * η * perimeter D := by
  let T := translate D (j-i)
  have r := Thermal.HullTests.difference u w v t (translate S j)
  rw [RegionShift.sum] at r
  simp only [sym,sub_neg_eq_add,add_comm (avg G D 0 (Y (_+j)))] at r
  have q : ((T \ D).card:ℝ) ≤ LatticeDecay.size (j-i) * (perimeter D:ℝ) := by
    exact_mod_cast RegionShift.difference D (j-i)
  have b : (D \ T).card = (T \ D).card := card_sdiff_comm (RegionShift.card D (j-i)).symm
  refine r.trans ?_
  rw [b]
  linarith only [mul_le_mul_of_nonneg_right q u.rare]

theorem cell (u : Dilute G valid η B) (w : valid D 0) (t : localTest G Y)
    (S : Finset Site) (n : ℕ) (a : Site)
    (ok : ∀ i ∈ SpectralLaw.box n, valid (translate D (motion n a i)) 0)
    (sym : ∀ i ∈ SpectralLaw.box n, ∀ x, avg G (translate D (motion n a i)) 0
      (Y (x+partner n a i)) = - avg G D 0 (Y (x+i))) :
    ∑ x ∈ S, |(∑ i ∈ SpectralLaw.box n, avg G D 0 (Y (x+i))) / area n| ≤
      4 * n * η * perimeter D := by
  let f := fun x => avg G D 0 (Y x)
  have e (i : Site) (hi : i ∈ SpectralLaw.box n) :
      ∑ x ∈ S, |f (x+i)+f (x+partner n a i)| ≤ 8*n*η*perimeter D := by
    have r := pair u w t S i _ (ok i hi) (sym i hi)
    have q : (LatticeDecay.size (motion n a i):ℝ) ≤ 2*n := by exact_mod_cast short n a i hi
    apply r.trans
    unfold motion at q
    linarith only [mul_le_mul_of_nonneg_right q
      (mul_nonneg u.rare (Nat.cast_nonneg (α := ℝ) (perimeter D)))]
  have k := sum_le_sum (s := SpectralLaw.box n) e
  rw [sum_const,nsmul_eq_mul,sum_comm] at k
  have p := area_pos n
  simp only [abs_div,abs_of_pos p,← sum_div,div_le_iff₀ p]
  have z := sum_le_sum (s := S) fun x _ =>
    abs_sum_le_sum_abs (fun i => f (x+i) + f (x+partner n a i)) (SpectralLaw.box n)
  simp only [← average,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_sum] at z
  unfold f at z k
  unfold area
  linarith only [z,k]

end Dipolar.CollarMean
