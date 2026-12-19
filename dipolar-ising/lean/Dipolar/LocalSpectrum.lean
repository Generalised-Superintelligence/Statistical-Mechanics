module

public import Dipolar.LocalFrequency

/-!
# From local changes to a list of contour activities

Each type of change has an energy and an anchor density. Neither
depends on the size of the region. Only the boundary discrepancy
depends on the diameter of the detection window.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.Stationary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.LabelSlope
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow Dipolar.CellLabels
open Dipolar.ThermalDisplacement Dipolar.FiniteChange
open scoped Classical
open Dipolar.BlockDefect (ground nonempty injective pad ext_pad)
open Dipolar.BlockCount (places density cost rim fits price)
open Dipolar.LocalFamily (Shape)
open Dipolar.LocalFrequency
namespace Dipolar.LocalSpectrum

variable {h : ℕ} {t : Bool} {c : Choice h t} {q : Labels h t}
  {D : Finset Site} {a b i : Site} {x : Config}
variable {ι : Type} {F : Config → Site → ι → Config} {k : ι}
variable [Fintype ι] {P : ι → Site → Prop} {ρ E : ι → ℝ} {A Y : ℝ}

def weight (ρ E : ι → ℝ) (β : ℝ) := ∑ i, ρ i * exp (-(β*E i))

structure ListAt (J : ℝ) (x : Config) (F : Config → Site → ι → Config) (P : ι → Site → Prop)
    (ρ E : ι → ℝ) (A Y : ℝ) : Prop where
  shape : Shape F
  zero : 0 ≤ A
  order : A ≤ Y
  start : ∀ i, A ≤ E i
  density : ∀ i, BlockCount.density (P i) (ρ i)
  positive : ∀ i, 0 ≤ ρ i
  cost : ∀ D y, Agrees D x y → ∀ i a, P i a → y = F x a i → difference J D x y = E i
  cover : ∀ D y, Agrees D x y → y ≠ x → difference J D x y < Y →
    ∃ i a, P i a ∧ y = F x a i

variable (v : ListAt (exchange t h) q.val F P ρ E A Y)
include v

omit [Fintype ι] in
theorem eval (c : Choice h t) (D : Finset Site) (k : ι) (g : Cargo (cells c) q D)
    (a : g ∈ leaders F c q (P k) D k) : energy c g = E k :=
  v.cost _ _ (ground g) k _ (chosen a).1 (chosen a).2

omit [Fintype ι] in
theorem floor (c : Choice h t) : FieldCharge.floor c q A := by
  intro D g
  rcases lt_or_ge (energy c g) Y with y|y
  · obtain ⟨i,a,p,e⟩ := v.cover _ _ (ground g) (nonempty g) y
    exact (v.start i).trans_eq (v.cost _ _ (ground g) _ _ p e).symm
  exact v.order.trans y

theorem data (c : Choice h t) :
    EnergyList.Data c q A Y (weight ρ E) := by
  refine ⟨floor v c,?_,?_⟩
  · refine ⟨∑ i, ρ i,sum_nonneg (fun i _ => v.positive i),fun β b => ?_⟩
    rw [weight,sum_mul]
    exact ⟨sum_nonneg fun i _ => mul_nonneg (v.positive i) (exp_pos _).le,
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (v.start i) b.le))) (v.positive i)⟩
  choose C e using fun i => discrepancy v.shape c q i (v.density i)
  refine ⟨(SpinWindow.square (c.d+v.shape.radius+1)).card,∑ i, C i,fun D => ?_⟩
  let T := fun i => leaders F c q (P i) D i
  refine ⟨univ.biUnion T,?_,?_,?_⟩
  · intro g h
    obtain ⟨i,_,a⟩ := mem_biUnion.mp h
    exact LocalFamily.size_bound v.shape _ (chosen a).2
  · intro g z
    by_contra! r
    obtain ⟨i,a,p,y⟩ := v.cover _ _ (ground g) (nonempty g) r
    exact z (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,a,p,y⟩⟩)
  intro β b
  have r : Set.PairwiseDisjoint ↑(univ : Finset ι) T :=
    fun _ _ _ _ h => LocalFrequency.disjoint v.shape _ _ P _ h
  rw [sum_biUnion r,weight,mul_sum,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  have j : ∑ g ∈ T i, exp (-(β * energy c g)) = (T i).card * exp (-(β*E i)) := by
    rw [sum_congr rfl (g := fun _ => exp (-(β * E i)))
      (fun g a => by rw [eval v c D i g a]),sum_const,nsmul_eq_mul]
  rw [j,← mul_assoc,← sub_mul,abs_mul,abs_of_pos (exp_pos _)]
  have x := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg b.le (v.zero.trans (v.start i))))
  exact (mul_le_of_le_one_right (abs_nonneg _) x).trans (e i D)

end Dipolar.LocalSpectrum
