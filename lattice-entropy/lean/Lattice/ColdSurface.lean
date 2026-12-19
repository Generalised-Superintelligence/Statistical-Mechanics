module

public import Lattice.ColdResidue

/-!
# Coefficients of the surface correction at a moving cut
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
open Lattice.ColdRank
open Lattice.LatticeFourier (Torus basis)
open Lattice.Symbol
open UnitAddTorus
open Lattice.ColdCutoff (cutoff phase lifted)
open Lattice.ColdDecay (c)
open Continuum.Multipliers (Acts)
open Lattice.ColdPad
open Lattice.ColdProjection (proj)
open Lattice.ColdMatrix (select)
open Lattice.ConvexSample (sites)
open Lattice.ColdResidue
open Lattice.Atoms (region)
open scoped FourierTransform
namespace Lattice.ColdSurface

variable {d : Type*} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}
variable (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
variable (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ))

def entry (t : d → ℝ) : Entry V :=
  select V (discrepancy b p (sites bnd L t) (sites bnd L 0) t)

def sample (t : d → ℝ) := frame b p (sites bnd L t) t

def common := reference b p (sites bnd L 0)

structure Cover (C : ℝ) : Prop where
  small : ∀ h, ((V h).card:ℝ) ≤ (C / areaInv d L) * (2+‖latticeCast h‖)
  outside : ∀ t ∈ unitCell, ∀ h m, m ∉ V h →
    (m ∈ sites bnd L t ↔ m+h ∈ sites bnd L 0)

theorem covers (sm : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∃ V, Cover bnd L V C := by
  obtain ⟨C,hC,s⟩ := ColdCover.uniform bnd sm
  refine ⟨C,hC,?_⟩
  intro L hL
  have p : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨V,h⟩ := s L hL
  have a : 0 < areaInv d L := by unfold areaInv; positivity
  refine ⟨V,⟨?_,?_⟩⟩
  · intro k
    rw [div_mul_eq_mul_div,le_div_iff₀ a,mul_comm]
    exact (h k).1
  intro t ht k m h₀
  exact (h k).2 t ht 0 (by intro i _; exact ⟨le_rfl,zero_lt_one⟩) _ h₀

theorem c_continuous (h : d → ℤ) : Continuous (fun t => c b p t h) := by
  unfold c ColdCutoff.coefficient
  exact (𝓕 (ColdCutoff.profile b p)).continuous.comp (by fun_prop)

theorem link_continuous (h k : d → ℤ) : Continuous (fun t => link b p t h k) :=
  (c_continuous b p h).mul (c_continuous b p k).star

theorem measurable (op : IsOpen D) (hp : 0 < L) (z : Index V) :
    AEStronglyMeasurable (fun t => entry b p bnd L V t z)
      (volume.restrict unitCell) := by
  let f := fun t => link b p t z.1.1 z.1.2
  let A := {t | latticeCast z.2.val + t ∈ L • D}
  have hA : MeasurableSet A := (op.smul₀ hp.ne').measurableSet.preimage
    (measurable_const.add measurable_id)
  have m : Measurable f := (link_continuous b p _ _).measurable
  have s : Measurable fun t => (if t ∈ A then f t else 0) -
      (if z.2.val+z.1.1 ∈ sites bnd L 0 then f t else 0) := by
    refine (Measurable.ite hA m measurable_const).sub ?_
    by_cases u : z.2.val+z.1.1 ∈ sites bnd L 0
    · simp only [ite_eq_left u]; exact m
    simp only [ite_eq_right u]; exact measurable_const
  refine s.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with t ht
  simp only [entry,select,discrepancy,ConvexSample.sampled bnd L t ht,A,Set.mem_ofPred_eq,f]

theorem entry_bound {t : d → ℝ} {w : (d → ℤ) → ℝ} (g : ∀ i, ‖c b p t i‖ ≤ w i) :
    Bounded w (entry b p bnd L V t) :=
  fun _ => ColdResidue.entry_bound b p _ _ t g _ _ _

variable {L V} {C : ℝ}

theorem majorant {w : (d → ℤ) → ℝ} (h : Cover bnd L V C) (f : Envelope w 1) :
    Summable (fun z : Index V => w z.1.1 * w z.1.2) ∧
    (∑' z : Index V, w z.1.1 * w z.1.2) ≤ (C / areaInv d L) * price w 1 := by
  simpa only [Real.rpow_one] using summable_blocks f h.small

theorem absolute (h : Cover bnd L V C) {t : d → ℝ} (ht : t ∈ unitCell) :
    Summable (fun z => ‖entry b p bnd L V t z‖) := by
  obtain ⟨w,a,g,_⟩ := ColdDecay.uniform b p zero_lt_one
  exact (majorant bnd h a).1.of_nonneg_of_le (fun _ => norm_nonneg _)
    (entry_bound b p bnd L V (g t ht))

theorem expand (h : Cover bnd L V C) {t : d → ℝ} (ht : t ∈ unitCell) :
    sample b p bnd L t - common b p bnd L = matrix (basis d) (entry b p bnd L V t) :=
  residue b p _ _ t V (h.outside t ht) (absolute b p bnd h ht)

theorem rank_sum (h : Cover bnd L V C) {t : d → ℝ} (ht : t ∈ unitCell) :
    HasSum (fun z : Index V => entry b p bnd L V t z •
      rankOne ℂ (basis d (z.2.val+z.1.1)) (basis d (z.2.val+z.1.2)))
      (sample b p bnd L t - common b p bnd L) := by
  rw [expand b p bnd h ht]
  exact ColdMatrix.matrix_sum _ (fun i => ((basis d).orthonormal.norm_eq_one i).le)
    (absolute b p bnd h ht)

#print axioms rank_sum

end Lattice.ColdSurface
