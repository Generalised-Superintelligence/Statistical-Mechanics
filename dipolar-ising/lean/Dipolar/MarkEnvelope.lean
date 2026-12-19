module

public import Dipolar.HeatKernels
public import Dipolar.MarkEnergy

/-!
# Temperature-independent kernels for the marks

Symmetrization preserves mass. The cutoff is chosen after fixing the
small window and before the larger window is specified. In particular
the tail estimate does not depend on the size of the cell alphabet.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.FiniteFilter Dipolar.DefectCore
open Dipolar.HeatKernels Dipolar.MarkEnergy Dipolar.BoundaryBudget
open Dipolar.LatticeDecay (scale)
namespace Dipolar.MarkEnvelope

variable (P : Exponent)

def main (n : ℕ) (B : Finset Site) :=
  reflect (fun a => |bulk P (SpectralLaw.box n) B a|)

def short (n : ℕ) (B : Finset Site) :=
  reflect (OffsetMass.kernel P (Nat.succ_pos n) (SpectralLaw.box n) B)

def price (n : ℕ) (a : Site) :=
  |P.effective (SpectralLaw.box n) a| * 4 + 2 * CutRemainder.price P (n+1) (SpectralLaw.box n) a

theorem weighted (n : ℕ) (B : Finset Site) :
    BoundaryBudget.Finite (fun a => |bulk P (SpectralLaw.box n) B a|) := by
  refine ⟨fun _ => abs_nonneg _,?_⟩
  have h := SurfaceSplit.removed ((HalfMoment.main P (SpectralLaw.box n)).mul_right 4) B
  apply h.congr
  intro a
  by_cases e : a ∈ B <;> simp [bulk,outside,e,abs_mul,mul_assoc]

theorem finite (n : ℕ) (B : Finset Site) : BoundaryBudget.Finite (main P n B) := even (weighted P n B)

theorem moment (n : ℕ) (B : Finset Site) : Summable fun a => scale a * short P n B a :=
  even_sum flip_scale (OffsetMass.moment P _ (SpectralLaw.point n) B)

theorem pos (n : ℕ) (B : Finset Site) (a : Site) : 0 ≤ short P n B a :=
  nonneg (OffsetMass.positive P _ _ _) a

theorem total (n : ℕ) (B : Finset Site) : BoundaryBudget.Finite (main P n B + short P n B) :=
  together (finite ..) (fromFirst (pos P n B) (moment ..))

theorem series (n : ℕ) : Summable (price P n) :=
  ((PowerMask.effective_sum P (SpectralLaw.box n)).abs.mul_right 4).add ((CutRemainder.series P _ (SpectralLaw.point n)).mul_left 2)

theorem bound (n : ℕ) (B : Finset Site) :
    mass (main P n B + short P n B) ≤ mass (outside B (price P n)) := by
  let f := fun a => |bulk P (SpectralLaw.box n) B a|
  let g := OffsetMass.rate P (n+1) (SpectralLaw.box n) B
  have s : Summable f := BoundaryBudget.summable (weighted P n B)
  have t : Summable g := OffsetMass.series P _ (SpectralLaw.point n) B
  have e : outside B (price P n) = f+g := by
    funext a
    by_cases w : a ∈ B <;> simp [f,g,bulk,price,OffsetMass.rate,outside,w,abs_mul]
  have sum (x y : Site → ℝ) (a : Summable x) (b : Summable y) : mass (x+y) = mass x + mass y :=
    a.tsum_add b
  have w := BoundaryBudget.summable (fromFirst (OffsetMass.positive P _ _ _)
    (OffsetMass.moment P (Nat.succ_pos n) (SpectralLaw.point n) B))
  rw [sum _ _ (BoundaryBudget.summable (finite ..))
    (BoundaryBudget.summable (fromFirst (pos P n B) (moment ..))),e,sum _ _ s t,main,short,
    HeatKernels.same s,HeatKernels.same w]
  exact add_le_add le_rfl (OffsetMass.total P _ (SpectralLaw.point n) B)

theorem cutoff (n : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ B : Finset Site, ∀ C : Finset Site, B ⊆ C → mass (main P n C + short P n C) < ε := by
  obtain ⟨B,v⟩ := SurfaceSplit.small (series P n) e
  exact ⟨B,fun C h => (bound P n C).trans_lt (v C h)⟩

end Dipolar.MarkEnvelope
