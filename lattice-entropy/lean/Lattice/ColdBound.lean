module

public import Lattice.ColdStability
public import Lattice.ColdGridRankOscillation
public import Lattice.ColdSpectralCut
public import Lattice.ColdComparison
public import Lattice.ColdTightOccupation

/-!
# One error budget for all ordered partitions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier Lattice.Symbol
open Lattice.ConvexSample (sites)
open Lattice.ColdTight (Op)
open Lattice.Atoms (region)
open Lattice.ColdSpectral (TraceClass word_finite)
open Lattice.ColdTelescope Lattice.ColdBridge
open Continuum.BlockRotation Lattice.ColdCumulant
namespace Lattice.ColdBound

variable {ι d : Type*} [Fintype d] [Fintype ι] {A B C : Op d}
variable {u v : ℝ}

def budget (ι : Type*) [Fintype ι] :=
  ∑ l ∈ partitions (Finset.univ : Finset ι), |coefficient l| * l.length

theorem budget_nn (ι : Type*) [Fintype ι] : 0 ≤ budget ι :=
  Finset.sum_nonneg (fun _ _ => by positivity)

def blocks (l : List (Finset ι)) := l.map (fun t => t.card)

def gap (M : ℕ → Op d) (A B : Op d) (l : List (Finset ι)) :=
  tr (word M A (blocks l)) - tr (word M B (blocks l))

theorem total (M P : ℕ → Op d) (hu : 0 ≤ u)
    (g : ∀ l ∈ partitions (Finset.univ : Finset ι),
      u * ‖gap M A B l - gap P A C l‖ ≤ (l.length:ℝ) * v) :
    u * ‖operatorDifference ι M A B - operatorDifference ι P A C‖ ≤ budget ι * v := by
  unfold operatorDifference budget
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hu).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc,mul_comm u,
    mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (g l hl) (abs_nonneg _)

def good (M P : ℕ → Op d) (A B : Op d) (l : List ℕ) (ε : ℝ) :=
  ∀ j, ∀ h : j < l.length, ∀ a b,
    ‖⟪basis d b, ((cyclicContexts M A B l)[j]'(by simpa using h) -
      (cyclicContexts P A B l)[j]'(by simpa using h)) (basis d a)⟫_ℂ‖ ≤ ε

variable {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}
variable (p : 0 < r) (h : Momentum.Interior b Γ r)
    (m : MeasurableSet Γ) (op : IsOpen D) (bnd : Bornology.IsBounded D)

def smoothFactor (b : d → ℝ) (p : 0 < r) (m : MeasurableSet Γ) :=
  factorOp b p (sea (Wrapped.measurable b m))

def sharp (b : d → ℝ) (m : MeasurableSet Γ) : ℕ → Op d :=
  fun _ => multiplier (sea (Wrapped.measurable b m))

include h in
theorem factor_tight (k : ℕ) (hk : 1 ≤ k) :
    ColdTight.Tight (Set.range (fun j => smoothFactor b p m j k) ∪ {sharp b m k}) ∧
    ColdTight.UniformBasisLimit (fun j => smoothFactor b p m j k) (sharp b m k) := by
  have a := ColdSymbol.factor_limit b p h m k hk
  exact ⟨ColdTight.tight_occupations _ _ a,ColdTight.basis_limit _ _ a⟩

def Accurate (ι : Type*) [Fintype ι] (b : d → ℝ) (p : 0 < r) (m : MeasurableSet Γ)
    (j : ℕ) (ε : ℝ) : Prop :=
  ∀ l ∈ partitions (Finset.univ : Finset ι),
    ∀ A ∈ ColdLocal.family b p, ∀ B ∈ ColdLocal.family b p,
      good (smoothFactor b p m j) (sharp b m) A B (blocks l) ε

include op in
/-- Neither constant depends on the smoothing scale or on the grid refinement. -/
theorem uniform (b : d → ℝ) (sm : Continuum.GraphWindow.Smooth (region D))
    (i : 0 < Fintype.card ι) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      ∀ j ε, 0 ≤ ε → Accurate ι b p m j ε →
      ∀ N : ℕ, 0 < N → ∀ L : ℝ, 1 ≤ L → ∀ t ∈ unitCell,
        areaInv d L * ‖operatorDifference ι (smoothFactor b p m j)
            (ColdSurface.sample b p bnd L t) (ColdRefine.refined b p bnd L N t) -
          operatorDifference ι (sharp b m)
            (ColdSurface.sample b p bnd L t) (ColdAverage.mean b p bnd L)‖ ≤
          budget ι * (ε * U + V / N) := by
  obtain ⟨U,hu,coarse⟩ := ColdGridRank.sample_refined_rank b p bnd sm
  obtain ⟨V,hv,fine⟩ := ColdGridRank.refined_refined_rank b p bnd sm
  refine ⟨U,V,hu,hv,?_⟩
  intro j ε he hg N hn L hL t ht
  have a : 0 ≤ areaInv d L := ShiftTrace.area_nonnegative hL
  apply total _ _ a
  intro l hl
  have pos : 0 < (blocks l).length := List.length_pos_iff.mpr (partition_blocks hl i).1
  have s := ColdSpectral.sample_traceClass b p bnd L t
  have u := ColdSpectral.refined_traceClass b p bnd L hn t ht
  have z := ColdSpectral.mean_traceClass b p bnd op sm L hL
  obtain ⟨I,x,y,c,hc,sc,k⟩ := coarse L hL N hn t ht
  have g := hg l hl _ (ColdLocal.frame_mem b p (sites bnd L t) ht) _
    (ColdLocal.grid_mem b p bnd L hn ht)
  have co := ColdStability.word_bound x y c (smoothFactor b p m j) (sharp b m)
    (blocks l) hc k s u pos g
  have fi := ColdRefine.refined_word_bound b p bnd op sm L hL hn (fine L hL N hn)
    (sharp b m) (fun _ => multiplier_norm _) (blocks l) t ht
    (word_finite u _ _ pos) (word_finite z _ _ pos)
  let A := ColdSurface.sample b p bnd L t
  let B := ColdRefine.refined b p bnd L N t
  let C := ColdAverage.mean b p bnd L
  apply (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (gap (sharp b m) A B l) _) a).trans
  rw [mul_add,mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left co a).trans
    rw [blocks,List.length_map]
    convert mul_le_mul_of_nonneg_left sc (mul_nonneg (Nat.cast_nonneg l.length) he) using 1 <;> ring
  rw [gap,gap,sub_sub_sub_cancel_left,norm_sub_rev]
  simpa only [blocks,List.length_map] using fi

#print axioms uniform

end Lattice.ColdBound
