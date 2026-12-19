module

public import Lattice.PropagationRange
public import Lattice.FlowRelative
public import Lattice.FlowMixed

/-!
# The error cost is controlled by the occupation distance
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.LatticeFourier
open Lattice.CropBox (Grid)
open Lattice.RationalDegree (Band)
open Lattice.Propagation
open Lattice.FlowMarker (sign apply_sign)
open Continuum.PhaseDefect (comm)
open Continuum.RankBound (Cost)
open Lattice.WarmCut (cutPoint cutPoint_norm mask_rank_sum)
open Lattice.FlowSpatial (cut)
open Lattice.FlowRelative (distance)
open Lattice.PropagationRange (Covers)
open Lattice.RationalDegree (radius)
open Lattice.RationalGate (approx)
namespace Lattice.PropagationResidue

variable {d : Type*} [Fintype d] {a b : UnitAddTorus d → ℝ} {δ q : ℝ}

theorem point_bound (ha : Occupation a) (hb : Occupation b) (i : Grid d) :
    ‖(op ha-op hb) (point i)‖^2 ≤ distance a b := by
  rw [sub_apply,energy_difference,point_transform]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact (ha.integral.sub hb.integral).abs
  filter_upwards [coeFn_mFourierLp 2 (-i)] with t u
  rw [u]
  have r := FlowRelative.abs_diff_le_one ha hb t
  have g := Gram.bounded (-i) t
  calc
    _ ≤ (a t-b t)^2 := mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) g)
    _ ≤ _ := by rw [← sq_abs];exact pow_le_of_le_one (abs_nonneg _) r (by decide)

theorem rows (ha : Occupation a) (hb : Occupation b) (S : Finset (Grid d))
    (p : 0 < δ) (h : distance a b ≤ δ^2) :
    Cost (cut S ∘L (op ha-op hb)) q ((S.card:ℝ)*δ^q) := by
  let D := op ha-op hb
  let x (i : S) := cutPoint i.1
  rw [← Fintype.card_coe]
  refine FiniteToll.rows x (fun i => D (x i)) p (fun i => (cutPoint_norm _).le) ?_ ?_
  · intro i
    have a : ‖D (x i)‖^2 ≤ δ^2 := (point_bound ha hb i).trans h
    exact le_of_sq_le_sq a p.le
  · intro u
    have self : adjoint D = D := by
      rw [show D = op ha-op hb from rfl,map_sub,LatticeFourier.selfAdjoint ha,
        LatticeFourier.selfAdjoint hb]
    change (SiteMask.mask (S : Set (Grid d))) (D u) = _
    rw [mask_rank_sum,sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [rankOne_apply,← adjoint_inner_left D,self]

def residue (q δ : ℝ) (S : Finset (Grid d)) :=
  (2:ℝ)^q*((S.card:ℝ)*δ^q+(S.card:ℝ)*δ^q)

theorem difference (ha : Occupation a) (hb : Occupation b) (S : Finset (Grid d))
    (p : 0 < δ) (h : distance a b ≤ δ^2) :
    Cost (comm (sign S) (op ha-op hb)) q (residue q δ S) := by
  have u := rows (q:=q) ha hb S p h
  have v := FiniteToll.adj u
  rw [adjoint_comp,map_sub,LatticeFourier.selfAdjoint ha,LatticeFourier.selfAdjoint hb,
    cut,WarmCut.mask_adjoint] at v
  rw [FlowMarker.sign_difference]
  have g := Continuum.RankBound.scale (Continuum.RankBound.sub u v) (2:ℂ)
  simpa only [residue,cut,Continuum.PhaseDefect.comm,Complex.norm_ofNat] using g

theorem cost {e : UnitAddTorus d → ℝ} {n k : ℕ} {S E : Finset (Grid d)}
    (ha : Occupation a) (he : Measurable e) (w : Narrow (fun t => (e t:ℂ)) n)
    (cover : Covers S E (n * radius k)) (p : 0 < δ)
    (h : distance a (fun t => approx k (e t)) ≤ δ^2) :
    FlowMixed.toll ha S q ((E.card:ℝ)*4^q+residue q δ S) := by
  have hb : Occupation (fun t => approx k (e t)) :=
    ⟨(RationalDegree.approx_continuous k).measurable.comp he,fun _ => RationalGate.approx_unit ..⟩
  have c := PropagationRange.approximate (q:=q) hb w cover
  have u := Continuum.RankBound.add c (difference ha hb S p h)
  have eq : comm (sign S) (op hb)+comm (sign S) (op ha-op hb) = comm (sign S) (op ha) := by
    simp only [Continuum.PhaseDefect.comm,comp_sub,sub_comp]
    abel
  rwa [eq] at u

#print axioms cost

end Lattice.PropagationResidue
