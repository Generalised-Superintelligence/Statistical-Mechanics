module

public import Dipolar.InteriorField

/-!
# A common threshold for the two stripe widths

Summing the rational upper bound for the tail loses less than
0.04 in energy relative to the Basel bound. This still separates
two disjoint intervals and every interior interval.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
open Dipolar.RunLength (first E lengths)
open Dipolar.FirstBand (s)
namespace Dipolar.RunSeparation

variable {h w n : ℕ} {J C : ℝ}

theorem sum (n : ℕ) :
    ∑ k ∈ range n, tail k ≤ 16542/10000 := by
  rcases lt_or_ge n 2 with b|b
  · interval_cases n <;> norm_num [RunEnergy.tail]; linarith only [CubeBounds.enclosure]
  · have p : (0:ℝ) ≤ 1/(2*(n:ℝ)) := by positivity
    linarith only [CubeBounds.bound b,p,CubeBounds.enclosure]

theorem linear (w n : ℕ) (J : ℝ) :
    4*J + n*line w - 66168/10000 ≤ U w J n := by
  rw [U,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  linarith only [sum n]

theorem diverges (a : 0 < w) (J : ℝ) : Tendsto (U w J) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨N,t⟩ := exists_nat_gt ((b+66168/10000-4*J)/line w)
  filter_upwards [eventually_ge_atTop N] with n u
  have g : (b+66168/10000-4*J)/line w < n :=
    t.trans_le (by exact_mod_cast u)
  linarith only [(div_lt_iff₀ (RunSeries.positive a)).mp g,linear w n J]

theorem finite (a : 0 < w) (J C : ℝ) :
    Set.Finite {n | 0 < n ∧ U w J n ≤ C} := by
  obtain ⟨N,b⟩ := eventually_atTop.1 ((diverges a J).eventually (eventually_gt_atTop C))
  exact (Set.finite_Iio N).subset fun n e => lt_of_not_ge fun u => (b n u).not_ge e.2

theorem floor (a : 0 < w) (J : ℝ) : 4*J - 66168/10000 < E w J := by
  have p := mul_pos (Nat.cast_pos.mpr (RunLength.positive w) : 0 < (first w:ℝ)) (RunSeries.positive a)
  linarith only [linear w (first w) J,p,show E w J = U w J (first w) from rfl]

theorem ceiling (a : 3 ≤ w) (J : ℝ) : E w J < 4*J - 407/100 := by
  have t := (RunLength.minimum (by omega : 0 < w) (by decide : 0 < 1) J).1
  rw [RunEnergy.one] at t
  linarith only [t,InteriorField.decreases (by decide : 0 < 3) a,
    HarmonicBounds.three,CubeBounds.enclosure]

theorem gap (a : 3 ≤ h) (b : w = h ∨ w = h+1) (J : ℝ) :
    E h J < E w J + 26/10 := by
  linarith only [ceiling a J,floor (by omega : 0 < w) J]

theorem large (a : 3 ≤ h) (b : w = h ∨ w = h+1) :
    4 < E w (s h) := by
  linarith only [floor (by omega : 0 < w) (s h),MediumExchange.bound3,
    ExchangeTest.monotone.monotone a]

theorem order (a : 3 ≤ h) :
    E (h+1) (s h) < E h (s h) ∧ E h (s h) < 2*E (h+1) (s h) := by
  exact ⟨RunLength.wider (by omega) _,by
    linarith only [gap a (.inr rfl) (s h),large a (.inr rfl)]⟩

structure Safe (w : ℕ) (J C : ℝ) : Prop where
  width : 2 ≤ w
  positive : 0 < E w J
  two : C < 2*E w J
  interior : ∀ i, ¬ wall w i →
    0 < RunSeries.field w i J - line w ∧ C < E w J + (RunSeries.field w i J - line w)

theorem all (a : 3 ≤ h) (b : w = h ∨ w = h+1) : Safe w (s h) (E h (s h)) := by
  have d := gap a b (s h)
  have g := large a b
  refine ⟨by omega,by linarith only [g],by linarith only [d,g],?_⟩
  intro i k
  have t := InteriorField.margin a b k
  constructor <;> linarith only [t,d]

theorem two : Safe 2 (s 2) (555/100) := by
  refine ⟨le_rfl,by linarith only [EdgeTwo.single_two],by linarith only [EdgeTwo.single_two],?_⟩
  intro i k
  have t := InteriorField.next (.inl rfl) k
  constructor <;> linarith only [t,EdgeTwo.single_two]

theorem three : Safe 3 (s 2) (455/100) := by
  refine ⟨by decide,by linarith only [EdgeTwo.pair_three],by linarith only [EdgeTwo.pair_three],?_⟩
  intro i k
  have t := InteriorField.next (.inr rfl) k
  constructor <;> linarith only [t,EdgeTwo.pair_three]

end Dipolar.RunSeparation
