module

public import Dipolar.SingleSite

/-!
# Rectangular changes with a varying local field

Count every internal nearest-neighbour bond twice. The interaction
of the reversed sites with one another at the first crossing is
already known from the straight-side and corner decomposition.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.Stationary
open Dipolar.StrongPlaquette Dipolar.RectangleFlip Dipolar.FiniteChange
open Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.ReversalEnergy Dipolar.OpenHamiltonian Dipolar.Corners
open Dipolar.IntervalPairs (pairs overlap)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.SpectralGap (sign)
namespace Dipolar.BlockEnergy

variable {w m n : ℕ} {p i : Site} {x y : Config} {R D : Finset Site}

theorem at_site (f : reversal x y R) (b : alternating x R) (h : i ∈ R)
    (a : Site) : term x y i a = -2 * mid x i a + if a+i ∈ R then 4 * neel a else 0 := by
  rw [term,turn f h,mid]
  split
  · next k =>
    rw [turn f k,← correlation b h k]
    ring
  · next k =>
    have e : y (a+i) = x (a+i) := not_ne_iff.mp (mt (f _).mp k)
    rw [show spin (a+i) y = spin (a+i) x by simp [spin,e]]
    ring

theorem local_sum (f : reversal x y (boxAt p m n)) (b : alternating x (boxAt p m n)) (a : Site) :
    loss (boxAt p m n) x y a = -2 * (∑ i ∈ boxAt p m n, mid x i a) +
    4 * (pairs m a.1 * pairs n a.2) := by
  rw [loss,sum_congr rfl (fun _ h => at_site f b h a),sum_add_distrib,overlap_sum,mul_sum]

theorem pair_values (u : 0 < m) :
    pairs m 0 = (m:ℝ) ∧ pairs m 1 = 1 - (m:ℝ) ∧ pairs m (-1) = 1 - (m:ℝ) := by
  simp [pairs,IntervalPairs.overlap,Nat.cast_sub (show 1 ≤ m from u),SpectralGap.sign_zero,
    SpectralGap.sign_one,SpectralGap.sign_neg]

theorem correction (u : 0 < m) (v : 0 < n) (J : ℝ) :
    HasSum (fun a : Site => (coupling J a - coupling c₁ a) * (pairs m a.1 * pairs n a.2))
      (2 * (J-c₁) * (2 * (m:ℝ)*n - m - n)) := by
  let g := fun a : Site => (coupling J a - coupling c₁ a) * (pairs m a.1 * pairs n a.2)
  have z (a : Site) (r : a ∉ OpenHamiltonian.bonds) : g a = 0 := by simp [g,coupling,exchange,r]
  have h : HasSum g (∑ a ∈ OpenHamiltonian.bonds, g a) := hasSum_sum_of_ne_finset_zero z
  convert h using 1
  unfold g
  obtain ⟨a,b,c⟩ := pair_values u
  obtain ⟨d,e,g⟩ := pair_values v
  simp only [OpenHamiltonian.bonds,sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
    sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
    sum_insert (by decide : north ∉ ({-north}:Finset Site)),sum_singleton,
    coupling,exchange,mem_insert,mem_singleton,eq_self,or_true,true_or,ite_true]
  simp only [east,north,Prod.fst_neg,Prod.snd_neg,neg_zero,a,b,c,d,e,g]
  ring

theorem internal_sum (u : 0 < m) (v : 0 < n) (J : ℝ) :
    HasSum (fun a : Site => coupling J a * (pairs m a.1 * pairs n a.2))
      (internal m n + 2 * (J-c₁) * (2 * (m:ℝ)*n - m - n)) := by
  apply ((ReversalEnergy.summable m n).hasSum.add (correction u v J)).congr_fun
  intro a
  ring

theorem total (t : 0 < w) (u : 0 < m) (v : 0 < n) (J : ℝ) (g : Agrees D (phase w) y)
    (f : reversal (phase w) y (boxAt p m n)) (b : alternating (phase w) (boxAt p m n)) :
    difference J D (phase w) y = (∑ i ∈ boxAt p m n, SingleSite.price w i.1 J) +
      2 * (internal m n + 2 * (J-c₁) * (2 * (m:ℝ)*n - m - n)) := by
  have l : boxAt p m n ⊆ D := fun i h => by_contra fun k => (f i).mpr h (g _ k)
  have a : Agrees (boxAt p m n) (phase w) y := fun i h => not_ne_iff.mp (mt (f i).mp h)
  have z := hasSum_sum (s := boxAt p m n) (fun i _ => SingleSite.identity t i J)
  have e := (z.mul_left (-2:ℝ)).add ((internal_sum u v J).mul_left (4:ℝ))
  have q (k : Site) : coupling J k * loss (boxAt p m n) (phase w) y k =
      -2 * (∑ i ∈ boxAt p m n, coupling J k * mid (phase w) i k) +
        4 * (coupling J k * (pairs m k.1 * pairs n k.2)) := by
    rw [local_sum f b,← mul_sum]
    ring
  rw [BlockDefect.shrink _ l a,difference,(e.congr_fun q).tsum_eq,sum_neg_distrib]
  ring

def columns (w : ℕ) (J : ℝ) (k : ℤ) (m : ℕ) :=
  ∑ i ∈ Ico k (k+m), WallSeries.field w i J

theorem evaluate (t : 0 < w) (u : 0 < m) (v : 0 < n) (J : ℝ) (g : Agrees D (phase w) y)
    (f : reversal (phase w) y (boxAt p m n)) (b : alternating (phase w) (boxAt p m n)) :
    difference J D (phase w) y = amount m n +
      n * (columns w J p.1 m - m * side 1) + 4 * (J-c₁) * ((m:ℝ)*n-m-n) := by
  rw [total t u v J g f b,amount,boxAt,sum_product]
  simp only [SingleSite.price,sum_const,nsmul_eq_mul,Int.card_Ico,add_sub_cancel_left,
    Int.toNat_natCast,← mul_sum,sum_add_distrib,columns]
  ring

end Dipolar.BlockEnergy
