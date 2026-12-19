module

public import Thermal.TranslationAverage
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Translation-invariant Gibbs measures on the plane

Work with the single-spin balance identities. Each average of a balanced
law is balanced. A weak limit adds one translation to the collection of
invariances. Compactness handles all lattice translations simultaneously,
and the finite-block DLR equations then follow by the flip argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Thermal.Specification Thermal.SquareSignal
open Thermal.Pure Thermal.TranslationAverage Thermal.PeriodicDefects

namespace Thermal.InvariantLaw

def Uniform (P : Pair Plane) := ∀ i j a, P.K (i+a) (j+a) = P.K i j

variable {P : Pair Plane} {β : ℝ} {μ : Law Plane}

theorem commute (a i : Plane) (x : State) :
    slide a (flip (i+a) x) = flip i (slide a x) := by
  funext j
  simp [slide,Patterns.move,Specification.flip]

theorem field (u : Uniform P) (a i : Plane) (x : State) :
    row P (i+a) x = row P i (slide a x) := by
  rw [row,row,← (Equiv.addRight a).tsum_eq (bond P x (i+a))]
  apply tsum_congr
  intro j
  change bond P x (i+a) (j+a) = _
  unfold bond
  rw [u]
  rfl

theorem balance (u : Uniform P) (h : ∀ i, balanced P β i μ) (a : Plane) (n : ℕ) :
    ∀ i, balanced P β i (average a μ n) := by
  intro i f c
  rw [formula (f := fun x => f (flip i x)) _ _ _ (c.comp (continuous_flip i)),
    formula (f := fun x => Real.exp (2 * β * row P i x) * f x) _ _ _ ((Real.continuous_exp.comp (continuous_const.mul (continuous_row P i))).mul c)]
  congr 1
  apply sum_congr rfl
  intro k _
  simpa only [Function.comp_apply,commute,field u] using
    h (i + k • a) (f ∘ slide (k • a)) (c.comp (cont _))

theorem next (u : Uniform P) (h : ∀ i, balanced P β i μ) (a : Plane) :
    ∃ ν : Law Plane, (∀ i, balanced P β i ν) ∧ fixed a ν ∧ ∀ b, fixed b μ → fixed b ν := by
  obtain ⟨ν,φ,s,t⟩ := CompactSpace.tendsto_subseq (average a μ)
  refine ⟨ν,fun i => (closed_balanced P β i).mem_of_tendsto t
    (Eventually.of_forall fun n => balance u h a (φ n) i),?_,fun b hb => ?_⟩
  · intro f c
    have l := ((continuous_mean (f := fun x => f (slide a x)) (c.comp (cont a))).tendsto ν).comp t
    have r := ((continuous_mean c).tendsto ν).comp t
    exact sub_eq_zero.mp (tendsto_nhds_unique (l.sub r)
      ((asymptotic a μ ⟨f,c⟩).comp s.tendsto_atTop))
  · exact (closed b).mem_of_tendsto t (Eventually.of_forall fun n => persists hb a (φ n))

theorem finite (u : Uniform P) (β : ℝ) (S : Finset Plane) :
    ∃ μ : Law Plane, (∀ i, balanced P β i μ) ∧ ∀ b ∈ S, fixed b μ := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨μ,h⟩ := exists_balanced P β
    exact ⟨μ,h,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨μ,h,k⟩ := ih
    obtain ⟨ν,r,z,w⟩ := next u h a
    refine ⟨ν,r,fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl|f
    · exact z
    · exact w b (k b f)

theorem existence (u : Uniform P) (β : ℝ) :
    ∃ μ : Law Plane, IsGibbs P β μ ∧ Invariant μ := by
  have cp : IsCompact {μ : Law Plane | ∀ i, balanced P β i μ} := by
    apply IsClosed.isCompact
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (closed_balanced P β)
  have a (S : Finset Plane) :
      ({μ : Law Plane | ∀ i, balanced P β i μ} ∩ ⋂ b ∈ S, {μ | fixed b μ}).Nonempty := by
    obtain ⟨μ,h,w⟩ := finite u β S
    exact ⟨μ,h,Set.mem_iInter.mpr fun b => Set.mem_iInter.mpr fun hb => w b hb⟩
  obtain ⟨μ,h,f⟩ := cp.inter_iInter_nonempty (fun b => {μ | fixed b μ}) closed a
  exact ⟨μ,balanced_gibbs P β h,fun b => preserving (Set.mem_iInter.mp f b)⟩

theorem physical (J β : ℝ) :
    ∃ μ : Law Plane, IsGibbs (dipolar J) β μ ∧ Invariant μ :=
  existence (P := dipolar J) (fun i j a => by simp [dipolar]) β

end Thermal.InvariantLaw
