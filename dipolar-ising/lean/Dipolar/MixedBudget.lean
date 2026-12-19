module

public import Dipolar.MixedTile

/-!
# Transferring a weighted Fourier bound to the physical energy
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.LinearFilter
open Dipolar.FiniteChange
open Dipolar.LocalTriangle (localCost)
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open scoped Classical
open Dipolar.MixedTile (tile factor)
open Dipolar.StripeContact (drop)
namespace Dipolar.MixedBudget

structure Weights where
  K : ℕ
  N : ℕ
  c : ℕ → ℕ → ℝ
  ρ : ℝ

def total (B : Weights) (g : ℕ → ℕ → ℝ) :=
  B.ρ * g 1 1 + ∑ j ∈ range B.N, ∑ k ∈ range B.K, B.c (k+1) (j+1)*g (k+1) (j+1)

def valid (B : Weights) := 0 ≤ B.ρ ∧ ∀ i r, 0 ≤ B.c i r

def symbol (B : Weights) (x y : ℝ) := total B (fun i r => drop i x * drop r y)
def signal (B : Weights) (x : Config) := total B (fun i r => tile i r x)
def radius (B : Weights) (k : Space) := total B (fun i r => factor i r k)

def Pays (h : ℕ) (B : Weights) :=
  ∀ x y, symbol B x y ≤ TriangleSymbol.Z h (TriangleLift.split h) x y

variable {B : Weights} {h w : ℕ} {μ : Measure Config} [IsProbabilityMeasure μ]
  {ν : ProbabilityMeasure Space} {A D : Finset Site} {y : Config}

@[fun_prop] theorem continuous (B : Weights) : Continuous (signal B) := by unfold signal total;fun_prop
@[fun_prop] theorem spectral (B : Weights) : Continuous (radius B) := by unfold radius total;fun_prop

theorem nn (b : valid B) (x : Config) : 0 ≤ signal B x :=
  add_nonneg (mul_nonneg b.1 (MixedTile.nonneg ..)) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (b.2 ..) (MixedTile.nonneg ..))

theorem value (inv : Invariant μ) (p : Represents (pair μ) ν) (B : Weights) :
    (∫ x, signal B x ∂μ) = ∫ k, radius B k ∂(ν : Measure Space) := by
  unfold signal radius total
  rw [Corners.add,FirstIntegral.split,integral_const_mul,integral_const_mul,
    MixedTile.average inv p,integral_finsetSum,integral_finsetSum] <;>
    try fun_prop
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum,integral_finsetSum]
  simp only [integral_const_mul,MixedTile.average inv p]
  all_goals intro i _;first | exact Corners.integrable (by fun_prop) | exact LinearFilter.integrable (by fun_prop)

theorem law (t : 1 ≤ h) (d : Pays h B) (inv : Invariant μ) :
    (∫ x, localCost h x + signal B x ∂μ) ≤ LocalLoss.gap h μ := by
  obtain ⟨ν,p⟩ := spectrum inv
  have a (k : Space) : radius B k ≤ LocalLoss.rest h k := by
    obtain ⟨x,y,e⟩ := Torus.angles k
    rw [LocalLoss.formula t e]
    simpa only [radius,total,MixedTile.angles e,symbol] using d x y
  rw [Corners.add,LocalLoss.decomposition inv p,value inv p]
  · exact add_le_add le_rfl (integral_mono (LinearFilter.integrable (spectral _))
      (LocalLoss.integral_rest _ _) a)
  all_goals fun_prop

theorem optimal (a : 1 ≤ h) (k : w = h ∨ w = h+1) :
    StripeLaw.optimal (s h) h (phase w) := by
  rw [PatternTable.ordinary (BandCost.chosen a)]
  exact ⟨w,(GibbsStability.widths a false).mpr k,
    (GibbsStripes.shape (by omega : 0 < w) false _).mpr (Thermal.Patterns.reference _ _)⟩

theorem bound (a : 1 ≤ h) (k : w = h ∨ w = h+1)
    (b : valid B) (d : Pays h B) (g : Agrees D (phase w) y) (A : Finset Site) :
    (∑ i ∈ A, (localCost h (shift i y) + signal B (shift i y))) ≤
      difference (s h) D (phase w) y := by
  have l := optimal a k
  exact LocalPenalty.transfer StripeCell.preserved
    (fun _ _ inv t => StripeMinimum.sufficient inv (BandCost.chosen a) t 0)
    l (StripePeierls.periodic l) g ((LocalTriangle.cont_cost h).add (continuous B))
    (fun x => add_nonneg (LocalTriangle.cost_nn ..) (nn b x)) (fun _ _ inv => law a d inv) A

end Dipolar.MixedBudget
