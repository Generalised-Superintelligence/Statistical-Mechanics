module

public import Dipolar.SmallExchange
public import Dipolar.SecondReading

/-!
# An integer lower bound on the field at each column of a narrow stripe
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
open Dipolar.Periodization (kernel)
open Dipolar.HarmonicLine (K)
open Dipolar.RunSeries (total field)
open Dipolar.WallProfile (bond)
open Dipolar.SecondReading (residue)
open Dipolar.PatternTable (run)
open Dipolar.ExactPowers (scale)
namespace Dipolar.SmallField

def discount (w : ℕ) (i : ℤ) :=
  ∑ k ∈ range 60, 2/((k:ℝ)+1)^2 * (1-bond w i (k+1))

def opposite (w : ℕ) (i : ℤ) : ℕ := if i % ↑(2*w:ℕ) < (w:ℤ) then 0 else 2

def saved (w v : ℕ) :=
  ∑ k ∈ range 60, 1000000 / (k+1)^2 *
    (opposite w ((k:ℤ)+1+v) + opposite w (-((k:ℤ)+1)+v))

def high (w i : ℕ) : ℕ :=
  if w = 3 then 1338 else if w = 4 then 1700 else
    if w = 5 then (if i = 2 then 2112 else 1842)
    else if i = 2 ∨ i = 3 then 2278 else 1913

def low (w : ℕ) : ℕ := if w = 3 then 731 else if w = 4 then 411 else if w = 5 then 263 else 182

def exchange (h : ℕ) : ℕ := if h = 3 then 2800 else if h = 4 then 3260 else 3660
def ceiling (h : ℕ) : ℕ := if h = 3 then 2826 else if h = 4 then 3318 else 3714
def tax (h : ℕ) : ℕ := if h = 3 then 309 else if h = 4 then 161 else 98
def base (h : ℕ) : ℤ := if h = 3 then 6200000000 else if h = 4 then 7595000000 else 8945000000

def rate (h w v : ℕ) : ℤ :=
  1000000 * ((if v = 0 ∨ v+1 = w then (low w:ℤ) else 4 * ((exchange h:ℤ)-high w v)) - tax h)

variable {i j : ℤ} {w h v : ℕ}

theorem benefit (w : ℕ) (i : ℤ) : discount w i ≤ K 1 - total w i := by
  rw [HarmonicLine.total,RunSeries.total,
    ← (KernelBounds.kernel_sum false).tsum_sub (RunSeries.absolute w i)]
  have g := (KernelBounds.kernel_sum false).sub (RunSeries.absolute w i)
  have q (n : ℕ) : 0 ≤ 1-bond w i (n+1) :=
    sub_nonneg.mpr ((Real.le_norm_self _).trans (WallProfile.bound _ _ _))
  refine le_trans ?_ (g.sum_le_tsum (range 60) ?_)
  · apply sum_le_sum
    intro n _
    have k := mul_nonneg (FieldTail.residual n).1 (q n)
    linarith only [k]
  · intro n _
    linarith only [mul_nonneg (KernelBounds.kernel_pos false n).le (q n)]

theorem reduce (a : 0 < w) (i : ℤ) : discount w i = discount w (i%w) := by
  apply sum_congr rfl
  intro k _
  congr 2
  have e (x l : ℤ) : bond w x l =
      (SpectralGap.sign ((l+x%(w:ℤ))/(w:ℤ)) + SpectralGap.sign ((-l+x%(w:ℤ))/(w:ℤ)))/2 := by
    rw [bond,WallProfile.offset a,WallProfile.offset a]
    linear_combination (SpectralGap.sign ((l+x%(w:ℤ))/(w:ℤ)) +
      SpectralGap.sign ((-l+x%(w:ℤ))/(w:ℤ)))/2 * WallProfile.square w x
  rw [e,e,Int.emod_emod]


theorem read_sign (w : ℕ) (i : ℤ) :
    (opposite w i:ℝ) = 1 - run w i := by
  unfold opposite run;split <;> norm_num

theorem savings (p : v < w) : (saved w v:ℝ) ≤ 1000000 * discount w v := by
  have r : run w v = 1 := by
    unfold run
    rw [Int.emod_eq_of_lt (by omega) (by omega),ite_eq_left (by omega : (v:ℤ) < w)]
  rw [saved,discount,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  have t : ((1000000 / (k+1)^2:ℕ):ℝ) ≤ 1000000 / ((k:ℝ)+1)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self 1000000 ((k+1)^2))
  rw [Nat.cast_mul,Nat.cast_add]
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [read_sign,read_sign,bond,r]
  exact le_of_eq (by ring)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2500000 in
theorem table (p : 3 ≤ w) (q : w ≤ 6) (b : 1 ≤ v) (e : v+2 ≤ w) :
    3314940 ≤ saved w v + 1000 * high w v := by
  have g : v ≤ w-2 := by omega
  interval_cases w <;> interval_cases v <;> decide +kernel

theorem interior (p : 3 ≤ w) (q : w ≤ 6) (u : ¬ wall w i) :
    1000 * total w i ≤ high w (residue w i) := by
  obtain ⟨l,k⟩ := InteriorField.position (by omega) u
  have d := benefit w i
  rw [reduce (by omega),← Int.toNat_of_nonneg (by omega : 0 ≤ i % (w:ℤ))] at d
  have e := savings (show (i%(w:ℤ)).toNat < w by omega)
  have j : (3314940:ℝ) ≤ saved w (i%(w:ℤ)).toNat + 1000 * (high w (i%(w:ℤ)).toNat:ℝ) := by
    exact_mod_cast table p q (by omega : 1 ≤ (i%(w:ℤ)).toNat) (by omega)
  unfold residue
  linarith only [d,e,j,HarmonicBounds.one.2]

theorem endpoints (p : 3 ≤ w) (q : w ≤ 6) : (low w:ℝ) ≤ 1000 * RunSeries.line w := by
  rw [HarmonicLine.line (by omega : 0 < w)]
  have l := HarmonicBounds.enclosure (by omega : 0 < w)
  have u := HarmonicBounds.enclosure (by omega : 0 < 2*w)
  interval_cases w <;> norm_num [HarmonicBounds.err,low] at l u ⊢ <;> linarith only [l,u]

theorem lower (p : 3 ≤ h) (q : h ≤ 5) : (exchange h:ℝ) ≤ 1000*s h := by
  interval_cases h
  · norm_num [exchange];linarith only [MediumExchange.bound3]
  · norm_num [exchange];linarith only [MediumExchange.bound4]
  have b : 3660000 ≤ StencilBounds.lower 5 FiniteWeights.weights5 := by decide +kernel
  have e := (Int.cast_le (R:=ℝ)).mpr b
  have a := e.trans (StencilBounds.bounds FiniteWeights.data5).1
  norm_num [exchange,EdgeIntervals.unit] at a ⊢
  linarith only [a]

theorem nonneg (a : 3 ≤ h) (b : h ≤ 5) (k : w = h ∨ w = h+1) (l : v < w) :
    0 ≤ rate h w v := by
  interval_cases h <;> rcases k with rfl|rfl <;> interval_cases v <;> decide

theorem boundary (p : 3 ≤ w) :
    wall w i ↔ residue w i = 0 ∨ residue w i + 1 = w := by
  have d := Int.emod_nonneg i (by omega : (w:ℤ) ≠ 0)
  unfold wall WallProfile.right residue
  omega

theorem slope (a : 3 ≤ h) (b : h ≤ 5) (k : w = h ∨ w = h+1) (i : ℤ) :
    (rate h w (residue w i):ℝ) ≤ scale * (field w i (s h) - 4*tail (h-1)) := by
  have d : 4000*tail (h-1) ≤ tax h := by
    interval_cases h <;> norm_num [tail,tax,sum_range_succ,cube] <;>
      linarith only [CubeBounds.enclosure.2]
  have p : 3 ≤ w := by omega
  have q : w ≤ 6 := by omega
  rw [rate]
  by_cases y : wall w i
  · rw [ite_eq_left ((boundary p).mp y),RunSeries.endpoint (by omega) y]
    norm_num [scale]
    linarith only [endpoints p q,d]
  rw [ite_eq_right (mt (boundary p).mpr y),RunSeries.field,WallProfile.interior (by omega) y,mul_one]
  norm_num [scale]
  linarith only [lower a b,interior p q y,d]

theorem intercept (a : 3 ≤ h) (b : h ≤ 5) :
    (base h:ℝ) ≤ scale * (4*s h - 4*∑ i ∈ range (h-1), (tail i - tail (h-1))) := by
  have p := lower a b
  interval_cases h <;> norm_num [exchange,base,tail,cube,sum_range_succ,scale] at p ⊢ <;>
    linarith only [p]

theorem truncate (n t : ℕ) : (∑ i ∈ range t, (tail i-tail n)) ≤
    ∑ i ∈ range n, (tail i-tail n) := by
  rcases le_total t n with a|a
  · refine sum_le_sum_of_subset_of_nonneg (range_mono a) fun i k _ => ?_
    exact sub_nonneg.mpr (RunLength.strict.antitone (mem_range.mp k).le)
  induction t,a using Nat.le_induction with
  | base => exact le_rfl
  | succ t p ih =>
    rw [sum_range_succ]
    exact (add_le_of_nonpos_right (sub_nonpos.mpr (RunLength.strict.antitone p))).trans ih

theorem affine (a : 3 ≤ h) (b : h ≤ 5) (k : w = h ∨ w = h+1) (x y : ℤ)
    {t : ℕ} (u : 0 < t) :
    (base h:ℝ) + t * (rate h w (residue w x):ℝ) ≤
      scale * expense w (s h) (boxAt (x,y) 1 t) := by
  have d := truncate (h-1) t
  have j := intercept a b
  have l := mul_le_mul_of_nonneg_left (slope a b k x) (Nat.cast_nonneg (α:=ℝ) t)
  rw [RunEnergy.interval (by omega) _ u,U]
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,scale,Nat.cast_ofNat] at d l j ⊢
  linarith only [d,l,j]

end Dipolar.SmallField
