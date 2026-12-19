module

public import Lattice.ColdAverage
public import Lattice.ColdBasis
public import Lattice.ColdFrameTorus
public import Lattice.ColdRefinePad

/-!
# The continuum spectral trace as an average of lattice operators
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate RealInnerProductSpace
open Continuum.OrthogonalJoin (embed)
open Continuum.CutTrace (Represents)
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier Lattice.Symbol
open Lattice.ConvexSample (sites)
open Lattice.ColdFrame
open Lattice.Atoms (region)
namespace Lattice.ColdComparison

variable {d : Type*} [Fintype d] {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}
variable (p : 0 < r) (h : Momentum.Interior b Γ r)
    (m : MeasurableSet Γ) (bd : Bornology.IsBounded Γ)
    (op : IsOpen D) (bnd : Bornology.IsBounded D)

def model (L : ℝ) (f : ℝ → ℝ) :=
  if hp : 0 < L then Continuum.Band.trace (window m bd) (spatial op bnd L hp) f else 0

theorem phase_eq (x : d → ℝ) (v : EuclideanSpace ℝ d) :
    ColdCutoff.phase (WithLp.toLp 2 x) v = phaseAt x v := by
  unfold ColdCutoff.phase phaseAt Continuum.FourierRows.phase
  rw [real_inner_smul_left,real_inner_comm v]
  congr 1
  push_cast
  ring

theorem row_projected (t : d → ℝ) (i : d → ℤ) :
    multiplier (sea (Wrapped.measurable b m)) (ColdPad.row b p t i) =
      torusWave m bd (Momentum.inside h p) (latticeCast i+t) := by
  apply Lp.ext
  filter_upwards [multiplier_acts (sea (Wrapped.measurable b m)) (ColdPad.row b p t i),
    ColdRefine.row_phase b p t i,torusWave_ae m bd (Momentum.inside h p) (latticeCast i+t)]
    with k a u v
  rw [a,u,v,phase_eq,ColdRefine.location]
  by_cases g : k ∈ Wrapped.block b Γ
  · simp [ColdCutoff.cutoff_one p h (show Wrapped.lift b k ∈ Γ from g)]
  simp [filled,g]

theorem project (t : d → ℝ) (A : Finset (d → ℤ)) :
    embed (multiplier (sea (Wrapped.measurable b m))) (ColdPad.frame b p A t) =
      torusR m bd (Momentum.inside h p) A t := by
  rw [← ColdRefine.frame_eq,embed_frame]
  simp only [row_projected p h m bd,torusR]

include h bd

theorem agreement (L : ℝ) (t : d → ℝ) :
    Represents (embed (multiplier (sea (Wrapped.measurable b m))) (ColdSurface.sample b p bnd L t))
      (fun f => SiteTrace.trace (sea (Wrapped.measurable b m)) f (sites bnd L t)) := by
  rw [ColdSurface.sample,project p h m bd]
  exact torusR_represents ..

theorem average (sm : Continuum.GraphWindow.Smooth (region D))
    {L : ℝ} (hL : 1 ≤ L) :
    embed (multiplier (sea (Wrapped.measurable b m))) (ColdAverage.mean b p bnd L) =
      embed (torusMap m bd (Momentum.inside h p))
        (Continuum.Band.kernel (window m bd) (spatial op bnd L (zero_lt_one.trans_le hL))) := by
  obtain ⟨_,_,s⟩ := ColdSurface.covers bnd sm
  obtain ⟨V,u⟩ := s L hL
  have it := ColdAverage.integrable b p bnd op (zero_lt_one.trans_le hL) u
  let P := multiplier (sea (Wrapped.measurable b m))
  apply ColdProjection.ext
  intro i j
  rw [← torus_average]
  let f := (innerSL ℂ (basis d i)) ∘L P ∘L
    ContinuousLinearMap.apply ℂ (Torus d) (adjoint P (basis d j))
  refine (f.integral_comp_comm it).symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
  dsimp only
  rw [← project p h m bd]
  rfl

theorem represents (sm : Continuum.GraphWindow.Smooth (region D))
    {L : ℝ} (hL : 1 ≤ L) :
    Represents (embed (multiplier (sea (Wrapped.measurable b m))) (ColdAverage.mean b p bnd L))
      (model m bd op bnd L) := by
  rw [average p h m bd op bnd sm hL]
  have hp : 0 < L := zero_lt_one.trans_le hL
  unfold model
  simp only [dite_eq_left hp]
  exact Continuum.CutTrace.isometry _ (torusMap_inner m bd (Momentum.inside h p))
    (Continuum.Band.represents _ _)

include p in
theorem control (sm : Continuum.GraphWindow.Smooth (region D)) :
    ColdBasis.RankControl (Torus d) bnd (Wrapped.measurable b m) (model m bd op bnd) := by
  intro q hq
  obtain ⟨M,hM,s⟩ := ColdAverage.uniform b p bnd op sm hq.1 hq.2.le
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro t ht
  let P := multiplier (sea (Wrapped.measurable b m))
  refine ⟨_,_,agreement p h m bd bnd L t,represents p h m bd op bnd sm hL,?_⟩
  have k := Continuum.RankBound.sandwich (s L hL t ht) P P
    (multiplier_norm _) (multiplier_norm _)
  simpa only [embed,sub_comp,comp_sub] using k

#print axioms control

end Lattice.ColdComparison
