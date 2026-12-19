module

public import Lattice.PolyEntropyMean

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.SiteChange Lattice.LocalRule Lattice.EditWindows Lattice.OrderCost
open Lattice.FejerSymbol (box)
open Lattice.OrderBulk Lattice.TiedLayer
open Lattice.Crystal Lattice.ShiftTrace Lattice.WindowMean
open Lattice.ConvexSample Lattice.Rescale Lattice.Atoms Lattice.SamplingFloor
open Lattice.SamplingPoly (FlatBoundary)

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d] [LinearOrder d] {D : Set (d → ℝ)}

/-- The one-sided discrepancy bound extends to regular-open polyhedra.
All windows with two possible boundary planes are paid for by a
vanishing edge correction. -/
theorem floor_uniform (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D) :
    ∃ C : ℝ, 0 ≤ C ∧ Comparison bnd C := by
  obtain ⟨C,hC,H⟩ := SamplingPoly.common_exact D bnd flat
  obtain ⟨P,hP,cover,distinct⟩ := flat.distinct_cover
  refine ⟨C+1,by positivity,?_⟩
  rintro q κ hκ ⟨r,zero,l⟩ ε hε
  let η := ε/6
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨n,w,p,env,small⟩ := (envelope r hη).exists
  let B := box d n
  obtain ⟨K,hK,bads⟩ := bad_bound bnd hP distinct B
  have hlim : Tendsto (fun L : ℝ => K*r.K/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have err : ∀ᶠ L : ℝ in atTop, K*r.K/L < ε/2 :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (1:ℝ),err] with L hL hLerr
  intro θ ht
  obtain ⟨V,F,j,_,_,f,v⟩ := H L hL
  let Bad := badCenters P B V L
  have plane (z : d → ℤ) (hz : z ∉ Bad) : Planar (sites bnd L) B V z θ 0 :=
    good_centers bnd op regular hP cover B V (zero_lt_one.trans_le hL) v ht le_rfl z hz
  have a := comparison_except r zero l hκ (show 0 ≤ (0:ℝ) from le_rfl) env p
    (fun u hu => changes_on (bnd:=bnd) v ht hu)
    (sites_integrable op bnd (zero_lt_one.trans_le hL)) Bad plane f ht
    (Lattice.SiteBoxes.card_pos n) small
  simp only [zero_mul,add_zero] at a
  have b := mul_le_mul_of_nonneg_left a (area_nonnegative (d:=d) hL)
  rw [mul_add,← mul_assoc,← mul_assoc] at b
  have vbound := mul_le_mul_of_nonneg_right j (show 0 ≤ κ+3*η by positivity)
  have e := mul_le_mul_of_nonneg_right (bads L hL V v) r.k0
  rw [show K/L*r.K = K*r.K/L by ring] at e
  unfold error
  dsimp [η] at *
  nlinarith only [b,vbound,e,hLerr,hC,hκ,hε,
    mul_nonneg hC hε.le,mul_nonneg hκ (show 0 ≤ ε from hε.le)]

#print axioms floor_uniform

end Lattice.PolyEntropy
