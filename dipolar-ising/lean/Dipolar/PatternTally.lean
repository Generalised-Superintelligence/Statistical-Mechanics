module

public import Dipolar.PeriodicTally
public import Dipolar.CompactSpectrum

/-!
# A finite exponential sum with physical multiplicities
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.LabelSlope Dipolar.SpinWindow
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.CellLabels Dipolar.ThermalInput
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open Dipolar.BoundaryBudget (mass)
open Thermal Dipolar.SpinCutoff
open scoped Classical
open Dipolar.CargoRealization
open Dipolar.CargoRadius (radius)
open Dipolar.FinitePattern
open Dipolar.BlockDefect (pad ext_pad)
open Dipolar.TiledSquare (wrap tile)
open Dipolar.CompactSpectrum (patterns mem_patterns cost Gap)
open Dipolar.TiledSquare (area area_pos)
namespace Dipolar.PatternTally

variable {O : OrbitPair} {c : O.Setup} {q : O.Label} {D Q : Finset Site}
  {A Y θ : ℝ} {x : Config}
variable {B β Z : ℝ} {a : Site} {F : Finset Site} {m n : ℕ}

abbrev Pattern := Site × Finset Site

def costAt (q : O.Label) (p : Pattern) := cost q p.1 p.2
def flipAt (q : O.Label) (p : Pattern) := FinitePattern.modify q.val p.1 p.2

def entries (q : O.Label) (m : ℕ) (B : ℝ) (D : Finset Site) :=
  (D ×ˢ patterns m).filter (fun p => costAt q p ≤ B)

theorem mem {p : Pattern} : p ∈ entries q m B D ↔
    p.1 ∈ D ∧ p.2 ⊆ square m ∧ normalized p.2 ∧ costAt q p ≤ B := by
  rw [entries,mem_filter,mem_product,mem_patterns,and_assoc,and_assoc]

def term (q : O.Label) (β : ℝ) (p : Pattern) := exp (-(β*costAt q p))

def localSum (q : O.Label) (m : ℕ) (B β : ℝ) (a : Site) :=
  ∑ F ∈ patterns m, if cost q a F ≤ B then exp (-(β*cost q a F)) else 0

def series (q : O.Label) (m n : ℕ) (B β : ℝ) :=
  (∑ p ∈ entries q m B (SpectralLaw.box n), term q β p) / area n

theorem local_eq (q : O.Label) (m : ℕ) (B β : ℝ) (D : Finset Site) :
    ∑ p ∈ entries q m B D, term q β p = ∑ i ∈ D, localSum q m B β i := by
  rw [entries,sum_filter,sum_product]
  rfl

theorem average (q : O.Label) (m n : ℕ) (B β : ℝ) :
    series q m n B β = PeriodicTally.average n (localSum q m B β) := by
  rw [series,local_eq]
  rfl

theorem periodic (v : tile n q.val = q.val) (m : ℕ) (B β : ℝ) (a : Site) :
    localSum q m B β (wrap n a) = localSum q m B β a := by
  have h : cost q (wrap n a) = cost q a := funext (FinitePattern.periodic O.R O.J v a)
  rw [localSum,localSum,h]

theorem floor (u : CostFloor q A) {p : Pattern} (h : p ∈ entries q m B D) :
    A ≤ costAt q p := u _ _ (exterior _ p.1 p.2) (FinitePattern.live (mem.mp h).2.2.1 _ _)

theorem bounded (u : CostFloor q A) (k : 0 ≤ A) (v : 0 < β) (a : Site) :
    0 ≤ localSum q m B β a ∧ localSum q m B β a ≤ (patterns m).card := by
  constructor
  · exact sum_nonneg fun _ _ => by split <;> positivity
  rw [localSum,← mul_one ((patterns m).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun F t => ?_
  split
  · have l := u _ _ (exterior _ a F) (FinitePattern.live (mem_patterns.mp t).2 _ _)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg v.le (k.trans l)))
  exact zero_le_one

theorem growth (u : CostFloor q A) (n m : ℕ) (B : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ β : ℝ, 0 < β →
      0 ≤ series q m n B β ∧ series q m n B β ≤ N*exp (-(β*A)) := by
  let L := entries q m B (SpectralLaw.box n)
  have e := area_pos n
  refine ⟨L.card / area n,by positivity,fun β k =>
    ⟨div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) e.le,?_⟩⟩
  rw [series,div_mul_eq_mul_div,div_le_div_iff_of_pos_right e,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i r => exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (floor u r) k.le))

theorem smooth (q : O.Label) (m n : ℕ) (B : ℝ) :
    Differentiable ℝ (series q m n B) := by
  unfold series term
  fun_prop

end Dipolar.PatternTally
