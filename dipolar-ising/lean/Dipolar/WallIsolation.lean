module

public import Dipolar.WallSpectrum
public import Dipolar.RegionShift

/-!
# Isolation and density of the least excitation at a later tie

The mixed-difference penalty excludes every nonrectangular
competitor. The density estimate uses the bounded primitive of
a centred indicator and applies to arbitrary finite regions.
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
open Dipolar.WallSpectrum (energy)
open Dipolar.BlockDefect (patch)
open Dipolar.BlockCount (places density isolated)
open Dipolar.GibbsStability (exchange)
open scoped Classical
namespace Dipolar.WallIsolation

def anchor (w : ℕ) (i : Site) := right w i.1
def primitive (w : ℕ) (i : Site) : ℝ := (↑(i.1 % (w:ℤ)):ℝ) / w

variable {w h : ℕ} {D : Finset Site} {y : Config} {J : ℝ}

theorem block (p : 2 ≤ w) (J : ℝ) (a : Site) (e : anchor w a) :
    BlockDefect.toll J (phase w) a = energy w := by
  have f : reversal (phase w) (BlockDefect.flip (phase w) a) (patch a) :=
    fun _ => BlockDefect.different
  have s : Agrees (patch a) (phase w) (BlockDefect.flip (phase w) a) :=
    fun i k => not_ne_iff.mp (mt (f i).mp k)
  exact WallSpectrum.square p J e s f

theorem gap (b : 2 ≤ h) (v : w = h ∨ w = h+1) (g : Agrees D (phase w) y)
    (z : y ≠ phase w) (e : ¬∃ i : Site, anchor w i ∧ y = BlockDefect.flip (phase w) i) :
    energy w + 46/1000 < difference (GibbsStability.exchange true h) D (phase w) y := by
  have p : 2 ≤ w := by omega
  have a := (GibbsStability.widths (by omega : 0 < h) true).mpr v
  have k : family true (GibbsStability.exchange true h) (phase w) :=
    ⟨w,a,(GibbsStripes.shape a.1 true _).mpr (Thermal.Patterns.reference _ _)⟩
  rcases lt_or_ge (difference (GibbsStability.exchange true h) D (phase w) y) (36/25) with l|l
  · obtain ⟨i,m,n,r,s,f,t⟩ := StaggeredReduction.rectangle a k g z l
    exact WallSpectrum.rest p b r s g f t e
  exact (WallSpectrum.cutoff p).trans_le l

theorem least (b : 2 ≤ h) (v : w = h ∨ w = h+1) (g : Agrees D (phase w) y)
    (z : y ≠ phase w) :
    energy w ≤ difference (GibbsStability.exchange true h) D (phase w) y := by
  by_cases e : ∃ i : Site, anchor w i ∧ y = BlockDefect.flip (phase w) i
  · obtain ⟨i,u,rfl⟩ := e
    have f : reversal (phase w) (BlockDefect.flip (phase w) i) (patch i) :=
      fun _ => BlockDefect.different
    exact (WallSpectrum.square (by omega) _ u g f).ge
  linarith only [gap b v g z e]

theorem derivative (p : 0 < w) (i : Site) :
    (if anchor w i then (1:ℝ) else 0) - 1/w = primitive w i - primitive w (i+(1,0)) := by
  have l : (0:ℤ) < w := by omega
  have a := Int.emod_nonneg i.1 l.ne'
  have b := Int.emod_lt_of_pos i.1 l
  have t : (0:ℝ) < w := by exact_mod_cast p
  have e : (i.1+1)%(w:ℤ) = (i.1%(w:ℤ)+1)%(w:ℤ) := by rw [Int.emod_add_emod]
  simp only [primitive,Prod.fst_add,e]
  split
  · next s =>
    unfold anchor right at s
    rw [s,sub_add_cancel,Int.emod_self]
    push_cast
    field_simp
    ring
  · next s =>
    unfold anchor right at s
    rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ i.1%(w:ℤ)+1) (by omega)]
    push_cast
    ring

theorem frequency (p : 0 < w) : density (anchor w) (1/w) := by
  have b (i : Site) : |primitive w i| ≤ 1 := by
    have l : (0:ℤ) < w := by omega
    have a : (0:ℝ) ≤ ↑(i.1%(w:ℤ)) := by exact_mod_cast Int.emod_nonneg i.1 l.ne'
    have e : (↑(i.1%(w:ℤ)):ℝ) < w := by exact_mod_cast Int.emod_lt_of_pos i.1 l
    rw [primitive,abs_of_nonneg (div_nonneg a (Nat.cast_nonneg _))]
    exact (div_le_one (a.trans_lt e)).mpr e.le
  refine ⟨2 * (LatticeDecay.size (1,0):ℝ) * 1,fun D => ?_⟩
  have s := sum_congr (s₁ := D) rfl (fun i _ => derivative p i)
  rw [sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,sum_sub_distrib] at s
  rw [places,s,abs_sub_comm]
  exact RegionShift.travel D (1,0) (by norm_num) b

end Dipolar.WallIsolation
