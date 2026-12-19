module

public import Dipolar.LimitEnergy

/-!
# A site-independent cost for reversals

When symmetrized correlations do not depend on the site,
the single-spin cost equals minus four times the energy density.
The remaining interaction of a rectangular alternating change
is determined by its two side lengths.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground Dipolar.ReversalEnergy Dipolar.OpenHamiltonian
open Dipolar.PeriodizeChange Dipolar.TiledSquare Dipolar.SpectralLaw
open Dipolar.IntervalPairs (pairs)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.CheckerSelection (single)
open scoped Classical
namespace Dipolar.UniformField

variable {x y : Config} {J H E : ℝ} {P : Config → Prop} {D : Finset Site}
  {m n : ℕ} {p : Site}

def constant (J H : ℝ) (x : Config) := ∀ i : Site, HasSum (fun a => coupling J a * mid x i a) (-H)

theorem periodic (v : ClosedUnderShifts P) (u : Exact J E P) (e : P x)
    (rep : Repeats x) (r : centered x) : constant J (-4*E) x := by
  obtain ⟨d,b,g⟩ := rep
  let n := PeriodizeChange.size d 0
  have w : tile n x = x := g n (aligned b 0)
  have a := background v u e 0 w
  simp only [CellChange.average,neg_zero,shift_zero] at a
  rw [OpenHamiltonian.series (invariant n x)] at a
  have z (k : Site) : mid x 0 k = 2 * pair (law n x) k := by
    have o := Stationary.even (invariant n x) k
    have l : pair (law n x) k + pair (law n x) (-k) = mid x 0 k := by
      rw [pair_eq,pair_eq,w,← add_div,← sum_add_distrib]
      have t (i : Site) : spin i x * spin (k+i) x + spin i x * spin (-k+i) x = mid x 0 k := by
        rw [← mul_add]
        exact r i k
      simp only [t,sum_const,nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (area_pos n).ne'
    linarith only [o,l]
  intro i
  have s : Summable (fun k => coupling J k * mid x i k) := by
    apply ((coupling_sum J).norm.mul_right (2:ℝ)).of_norm_bounded
    intro k
    rw [norm_mul,mid,norm_mul,spin_norm,one_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_add_le _ _).trans (by rw [spin_norm,spin_norm]; norm_num)
  convert s.hasSum using 1
  simp_rw [r i,z,mul_left_comm (coupling J _) (2:ℝ)]
  rw [tsum_mul_left]
  linarith only [a]

theorem rectangle (r : constant J H x) (u : 0 < m) (v : 0 < n)
    (g : Agrees D x y) (f : reversal x y (boxAt p m n)) (b : alternating x (boxAt p m n)) :
    difference J D x y = amount m n + m*(n:ℝ)*(H-single) +
        4*(J-c₁)*(2*(m:ℝ)*n-m-n) := by
  have l : boxAt p m n ⊆ D := fun i h => by_contra fun k => (f i).mpr h (g _ k)
  have a : Agrees (boxAt p m n) x y := fun i h => not_ne_iff.mp (mt (f i).mp h)
  have z := hasSum_sum (s := boxAt p m n) (fun i _ => r i)
  have e := (z.mul_left (-2:ℝ)).add ((BlockEnergy.internal_sum u v J).mul_left (4:ℝ))
  have q (k : Site) : coupling J k * loss (boxAt p m n) x y k =
      -2 * (∑ i ∈ boxAt p m n, coupling J k * mid x i k) +
        4 * (coupling J k * (pairs m k.1 * pairs n k.2)) := by
    rw [BlockEnergy.local_sum f b,← mul_sum]
    ring
  have t : (boxAt p m n).card = m*n := by simp [boxAt,card_product,Int.card_Ico]
  rw [BlockDefect.shrink _ l a,difference,(e.congr_fun q).tsum_eq,sum_const,nsmul_eq_mul,
    t,Nat.cast_mul,amount]
  ring

end Dipolar.UniformField
