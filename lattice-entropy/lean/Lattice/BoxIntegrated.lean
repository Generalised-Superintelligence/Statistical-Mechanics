module

public import Lattice.BoxCharge
public import Lattice.TiltRate

/-!
# Interior and exterior response under a single boundary count
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp ENNReal
open Lattice.Symbol Lattice.CropBox
open Lattice.WarmCut (Operator)
open Lattice.LatticeFourier (Torus Space op toTorus point)
open Lattice.HilbertToll (Bound)
open Continuum.FiniteKernel (Bounded pair energy)
open Lattice.WaveKernel (Represents)
open Lattice.SiteDiagonal (Acts)
open scoped Lattice.Angular
open Lattice.WavePacket (Plan)
open Lattice.WavePhase (phase slope)
open Lattice.WaveInteraction (err)
open Lattice.TiltAlgebra (bracket)
open Lattice.TiltTransfer (Orbit)
open scoped Lattice.WaveGenerator
open Lattice.WaveGenerator (kernel delta)
open Lattice.WaveAverage (int)
open Lattice.WaveMoments (mass size first second Mixed)
open Lattice.LevelCooling (tail tail_range)
open Lattice.FlowLogistic (p)
open Lattice.WaveThermal (Modulus step Profile)
open Lattice.WaveCone (Transverse near)
open scoped ContDiff
open Lattice.WaveDisjoint (residual envelope penalty)
open Lattice.WavePacket (On poly)
open scoped Pointwise
open Lattice.BoxSeries (block multiplier)
open Lattice.BoxSmooth (smooth wave cover)
open Lattice.PropagationSmooth (cube)
open Continuum.WavePrice (logWeight)
open Continuum.RealResolvent (price)
open Continuum.SquareFTC (unit)
open Lattice.TiltInputs (tag Separator Smoothed)
open Lattice.TiltProfile (Level logProfile)
open Lattice.WaveData (Cut Approx)
open Lattice.BoxProfiles (field)
open Lattice.BoxScreen (Gap screen width)
open Lattice.BoxQuiet (Stable Same)
open Lattice.BoxApprox (constant Rates make)
open Lattice.WaveData (scale)
open Lattice.WaveEdge (rowCost)
open Lattice.BoxMetrics (Summary)
open Lattice.BoxScale (Sizes)
open Lattice.BoxEnergy (Cold)
open Lattice.WaveData (toll motion)
open Lattice.BoxSaving (target)
open Lattice.TiltInputs (Estimate)
open Lattice.WaveData (Bounds)
open Lattice.BoxCharge (area Cap)
open Lattice.Rescale (areaInv)
open Lattice.BoxScale (exponent)
open Lattice.FlowResponse (Flat)
namespace Lattice.BoxIntegrated

universe v
variable {d : Type v} [Fintype d] {S X Y Z : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H r n R : ℕ} {z A C : ℝ}
variable {u t : ℝ} {E : Finset (Grid d)}
variable {K ρ T τ x U M : ℝ} {Q : ℕ} {s g : UnitAddTorus d → ℝ}

def width (d : Type v) [Fintype d] (r : ℕ) (x z M : ℝ) :=
  M*Real.sqrt (area d r)/x*price z^2

theorem square (d : Type v) [Fintype d] (r : ℕ) (x z M : ℝ) :
    width d r x z M ^ 2 = M^2 * target d r x (price z) := by
  have a : 0 ≤ area d r := by unfold area; positivity
  rw [width,mul_pow,div_pow,mul_pow,Real.sq_sqrt a,target,area]
  ring

theorem small (hr : 1 ≤ r) (gap : Gap X Y r) (hp : 0 < H) (h : H ≤ r) (p : r ≤ R)
    (e : Stable X Y Z H R E) (hz : -1 < z) (hu : u ∈ unit) (ht : t ∈ unit)
    (sc : Sizes (Fintype.card d) r H R Q x) (b : Cold T τ ρ r Q x)
    (hk : 1 ≤ K) (o : 0 ≤ U) (n : 0 < Q)
    (cap : Cap d K ρ U M) (count : E.card ≤ U*H*area d r) :
    Bounds (make hr gap hp h p e hz hu ht) K ρ T τ (29*R) Q (width d r x z M) := by
  have f := BoxMetrics.summary hr gap hp h p e hz hu ht
  have price1 : 1 ≤ price z := by linarith [TiltResolve.pair hz]
  have rp : 0 < (r:ℝ) := by positivity
  have y := BoxCharge.target_pos d rp x (price z)
  have j := BoxScreen.count hr gap
  have s' := j.trans (BoxMetrics.count d rp.le)
  refine ⟨BoxEnergy.positive sc b,n,BoxEnergy.span_bound sc b,by positivity,
    f.radius,?_,?_,?_,?_⟩
  · rw [div_pow,square]
    refine (BoxCharge.near sc cap hk o price1 (BoxMetrics.separator hr gap)
      (Nat.cast_nonneg _) count).trans_eq ?_
    ring
  · rw [div_pow,square]
    refine (BoxCharge.far sc cap hk price1 f.outer (Nat.cast_nonneg _) s').trans_eq ?_
    ring
  · rw [square]
    exact (BoxResidual.residue sc b (zero_le_one.trans hk) price1 f.tilt).trans
      (mul_le_mul_of_nonneg_right cap.packing y)
  · intro G hG
    rw [square]
    exact (BoxSaving.save sc b (zero_le_one.trans hk) (zero_le_one.trans price1)
      f.tilt (f.probes G hG)).trans (mul_le_mul_of_nonneg_right cap.commute y)

theorem estimate (hs : Occupation s) (eq : ∀ y, s y = p (g y/T))
    (hT : 0 < T) (k : Profile g K) (j : Transverse g ρ)
    (hr : 1 ≤ r) (gap : Gap X Y r) (hp : 0 < H) (h : H ≤ r) (p : r ≤ R)
    (e : Stable X Y Z H R E) (hz : -1 < z) (hu : u ∈ unit) (ht : t ∈ unit)
    (sc : Sizes (Fintype.card d) r H R Q x) (o : 0 ≤ U) (n : 0 < Q)
    (cap : Cap d K ρ U M) (count : E.card ≤ U*H*area d r) :
    Estimate hs X Y (logProfile X Y Z u t z) z (width d r x z M) (M*Real.sqrt (area d r)) := by
  have rp : 0 < (r:ℝ) := by positivity
  have pos := cap.pos
  have xu := sc.base
  have a : 0 ≤ area d r := by unfold area;positivity
  refine WaveData.estimate hs eq hT k j hz (by unfold width;positivity) (by positivity)
    rp (screen hr gap) ?_ ?_
  · rw [mul_pow,Real.sq_sqrt a]
    exact BoxCharge.weak cap k.large rp (BoxMetrics.separator hr gap)
  rcases le_total (x^2/r) T with q|q
  · left
    rw [square]
    exact BoxCharge.hot cap k.large rp (by positivity) (by linarith [TiltResolve.pair hz])
      q (BoxMetrics.separator hr gap)
  · right
    have b : Cold T (BoxEnergy.cutoff ρ r Q) ρ r Q x := ⟨hT,j.pos,j.radius,q,rfl⟩
    exact ⟨_,_,_,_,small hr gap hp h p e hz hu ht sc b k.large o n cap count⟩

theorem flat (hs : Occupation s) (eq : ∀ y, s y = p (g y/T))
    (hT : 0 < T) (k : Profile g K) (j : Transverse g ρ)
    (hr : 1 ≤ r) (gap : Gap X Y r) (hp : 0 < H) (h : H ≤ r) (p : r ≤ R)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (e : Stable X Y Z H R E) (sc : Sizes (Fintype.card d) r H R Q x)
    (o : 0 ≤ U) (n : 0 < Q) (cap : Cap d K ρ U M)
    (count : E.card ≤ U*H*area d r) (lx : 1/x ≤ 2 * (r:ℝ)^(-exponent (Fintype.card d))) :
    Flat hs X Y Z (areaInv d r) r (exponent (Fintype.card d)) 36 (500*502*(2*M)^2) := by
  have rp : 0 < (r:ℝ) := by positivity
  have a : 0 ≤ area d r := by unfold area;positivity
  have pos := cap.pos
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  have u := sc.base
  have t : TiltRate.Inputs hs X Y Z (areaInv d r) r (exponent (Fintype.card d)) (2*M) 2 := by
    intro z hz u' hu t ht
    refine ⟨_,_,Real.sqrt (area d r),?_,?_,?_,?_,?_,
      estimate hs eq hT k j hr gap hp h p e hz hu ht sc o n cap count⟩
    · unfold width;positivity
    · positivity
    · rw [Real.sq_sqrt a,areaInv,abs_of_pos (by positivity),area]
      exact le_of_eq (by field_simp)
    · have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lx
        (show 0 ≤ M*Real.sqrt (area d r) by positivity)) (sq_nonneg (price z))
      unfold width
      convert v using 1 <;> ring
    · linarith [show 0 ≤ M*Real.sqrt (area d r) by positivity]
  have j' := TiltRate.flat hs xy xz yz b (BoxScale.positive (Fintype.card d)) t
  rw [show ((32+2*2:ℕ):ℝ)=36 by norm_num] at j'
  exact j'

#print axioms flat

end Lattice.BoxIntegrated
