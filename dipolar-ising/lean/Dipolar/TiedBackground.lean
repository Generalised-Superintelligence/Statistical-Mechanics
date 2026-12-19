module

public import Dipolar.CornerIntegral

/-!
# The local field in the two backgrounds

Both configurations have constant symmetrized bond correlations.
Averaging them over any compatible period identifies their common
field with twice the energy density at the tie.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.PlaneEnergy
open Dipolar.StrongPlaquette Dipolar.PatternTable
open Dipolar.GibbsEnergy (config)
open Dipolar.SpectralGap (sign sign_zero sign_neg sign_norm)
open Dipolar.TiledSquare Dipolar.SpectralLaw Dipolar.PeriodizeChange
open Thermal.StripeSignal (stripe)
namespace Dipolar.TiedBackground

def phase (h : ℕ) := config (stripe h true)
def mid (x : Config) (i a : Site) := spin i x * (spin (a+i) x + spin (-a+i) x)
def centered (x : Config) := ∀ i a, mid x i a = mid x 0 a
def widths (h : ℕ) := h = 1 ∨ h = 2

variable {h : ℕ} {x : Config}

theorem member (e : widths h) : family true c₁ (phase h) := by
  have v : 0 < h := by unfold widths at e; omega
  exact ⟨h,(GibbsStability.widths (by decide : 0 < 1) true).mpr e,
    (GibbsStripes.shape v true _).mpr (Thermal.Patterns.reference _ _)⟩

theorem read (p : 0 < h) (i j : ℤ) : spin (i,j) (phase h) = sign j * run h i := by
  have e := GibbsStripes.axial p true false i j
  simp only [AxialSum.along,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,
    Prod.mk_add_mk,zero_add,add_zero] at e
  exact e

theorem one (i : ℤ) : run 1 i = sign i := by
  simp only [run,SpectralGap.sign,Periodization.mode,ite_true,neg_one_zpow_eq_ite,Int.even_iff]
  norm_num
  split_ifs <;> first | rfl | omega

theorem two (i k : ℤ) :
    run 2 i * (run 2 (k+i) + run 2 (-k+i)) = run 2 0 * (run 2 k + run 2 (-k)) := by
  norm_num [run]
  split_ifs <;> norm_num <;> omega

theorem symm (e : widths h) : centered (phase h) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  have p : 0 < h := by unfold widths at e; omega
  change mid (phase h) (i,j) (k,l) = mid (phase h) (0,0) (k,l)
  simp only [mid,Prod.mk_add_mk,show -((k,l):Site) = (-k,-l) by rfl,add_zero,read p,sign_add,SpectralGap.sign_neg,SpectralGap.sign_zero]
  rcases e with rfl|rfl
  · simp only [one,sign_add,SpectralGap.sign_neg,SpectralGap.sign_zero]
    linear_combination 2 * sign k * sign l * (sign j * sign j * sign_square i + sign_square j)
  · linear_combination sign l * (sign j * sign j * two i k +
      run 2 0 * (run 2 k + run 2 (-k)) * sign_square j)

theorem field (v : family true c₁ x) (r : centered x) :
    (∑' a, OpenHamiltonian.coupling c₁ a * mid x 0 a) = 4 * bulk neel c₁ := by
  have rep : Repeats x := by
    obtain ⟨d,_,s,v,z,rfl⟩ := v
    exact Peierls.rectangular s v z
  obtain ⟨p,b,g⟩ := rep
  let n := PeriodizeChange.size p 0
  have w : tile n x = x := g n (aligned b 0)
  have a := background (PatternTable.closed _ _) SquareCharge.background_exact v 0 w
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
  simp_rw [z,mul_left_comm (OpenHamiltonian.coupling c₁ _) (2:ℝ)]
  rw [tsum_mul_left]
  linarith only [a]

end Dipolar.TiedBackground
