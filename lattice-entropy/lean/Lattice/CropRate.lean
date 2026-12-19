module

public import Lattice.CropGeometry

/-!
# Power-saving convergence for localizable lattice statistics
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.ConvexSample Lattice.Rescale Lattice.CropBox
open Lattice.Atoms Lattice.Sampling Lattice.TubeCounting Lattice.Pattern
open Continuum.Directions Continuum.SpectralBody
open Continuum.GraphWindow (Smooth)
open Lattice.CropDrift Lattice.CropGeometry
namespace Lattice.CropRate

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {V η K β : ℝ}

structure Input (bd : Bornology.IsBounded D) (V η K : ℝ)
    (q : Finset (Grid d) → ℝ) (a : ℝ) : Prop where
  empty : q ∅ = 0
  invariant : Invariant q
  small : Subextensive q
  bound : ∀ A, |q A| ≤ V*(A.card:ℝ)
  mixed : CropCurvature.Controls bd q η K
  limit : Tendsto (mean bd q) atTop (𝓝 a)

/-- The constants have no dependence on the particular statistic, its
limiting coefficient, or the rate in the last field of Input. -/
theorem average (geom : Regular D bd) (v : 0 ≤ V) (p : 0 < η) (k : 0 ≤ K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ q a, Input bd V η K q a →
      ∀ L : ℝ, 1 ≤ L → avgError bd q L a ≤ C/L^δ ∧ |mean bd q L-a| ≤ C/L^δ := by
  obtain ⟨ν,f,_,model⟩ := geom.model
  obtain ⟨_,exits⟩ := geom.exits
  obtain ⟨_,changes⟩ := geom.changes
  obtain ⟨A,hA,loc⟩ := CropLocalization.uniform geom.tube p k
  obtain ⟨B,hB,drift⟩ := CropLocalRate.uniform D geom.op bd ν model exits changes V v
  obtain ⟨δ,C,hδ,hC,lim⟩ := CropBalance.rate (3*Fintype.card d+2) p
    (by norm_num : (0:ℝ) < 1/4) (by positivity : 0 ≤ 2*A) hB
  refine ⟨δ,C,hδ,hC,?_⟩
  intro q a h L hL
  have e := loc q h.empty h.invariant h.small h.mixed
  have t := drift q h.empty h.bound
  have result : |mean bd q L-a| + avgError bd q L (mean bd q L) ≤ C/L^δ := by
    apply lim _ _ h.limit (fun s => avgError bd q s (mean bd q s)) _ L hL
    intro s hs n hn
    have u (l : ℝ) (hl : 1 ≤ l) (θ) (ht : θ ∈ unitCell) :
        |areaInv d l*(q (sites bd l θ)-localize q n (sites bd l θ))| ≤ A/(n:ℝ)^η :=
      e l hl θ ht n hn
    rw [mul_div_assoc]
    exact max_le (CropDrift.double geom.op hs u (t s hs n hn).1)
      (fluctuation geom.op hs (u s hs) (t s hs n hn).2)
  exact ⟨(uncenter geom.op bd hL q a).trans result,
    (le_add_of_nonneg_right (show 0 ≤ avgError bd q L (mean bd q L) from
      integral_nonneg fun _ => abs_nonneg _)).trans result⟩

#print axioms average

theorem weaken {A L δ τ : ℝ} (p : 0 ≤ A) (h : 1 ≤ L) (e : τ ≤ δ) :
    A/L^δ ≤ A/L^τ :=
  div_le_div_of_nonneg_left p (by positivity) (Real.rpow_le_rpow_of_exponent_le h e)

/-- Under the short-exit estimate the conclusion is valid for every sampling shift. -/
theorem sample (geom : Regular D bd) (short : Short bd β) (hb : 0 < β) (hu : β ≤ 1/4)
    (v : 0 ≤ V) (p : 0 < η) (k : 0 ≤ K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ q a, Input bd V η K q a →
      ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, |areaInv d L*q (sites bd L θ)-a| ≤ C/L^δ := by
  obtain ⟨τ,F,hτ,hF,est⟩ := average geom v p k
  obtain ⟨ν,f,_,model⟩ := geom.model
  obtain ⟨_,exits⟩ := geom.exits
  obtain ⟨_,changes⟩ := geom.changes
  obtain ⟨_,sm⟩ := short
  obtain ⟨A,hA,loc⟩ := CropLocalization.uniform geom.tube p k
  obtain ⟨B,hB,fl⟩ := CropLocalRate.pointwise D geom.op bd ν model exits changes hb hu sm V v
  obtain ⟨δ,C,hδ,hC,choose⟩ := CropBalance.select (3*Fintype.card d+2) p hb
    (by positivity : 0 ≤ 2*A) hB
  refine ⟨min δ τ,C+F,lt_min hδ hτ,add_nonneg hC hF,?_⟩
  intro q a h L hL θ ht
  obtain ⟨n,hn,price⟩ := choose L hL
  have u (φ) (hφ : φ ∈ unitCell) :
      |areaInv d L*(q (sites bd L φ)-localize q n (sites bd L φ))| ≤ A/(n:ℝ)^η :=
    loc q h.empty h.invariant h.small h.mixed L hL φ hφ n hn
  have x := fl q h.empty h.bound L hL n hn θ ht
  rw [mul_div_assoc] at price
  have z : |areaInv d L*q (sites bd L θ)-mean bd q L| ≤ C/L^δ := by
    refine (three (y:=areaInv d L*localize q n (sites bd L θ))
      (by rw [← mul_sub];exact u θ ht) (close geom.op hL u) ?_).trans price
    rw [mean,← mul_sub]
    exact x
  rw [add_div]
  exact (abs_sub_le _ (mean bd q L) _).trans (add_le_add
    (z.trans (weaken hC hL (min_le_left ..)))
    ((est q a h L hL).2.trans (weaken hF hL (min_le_right ..))))

#print axioms sample

end Lattice.CropRate
