module

public import Lattice.BoxIntegrated
public import Lattice.FlowBoth

/-!
# A uniform estimate for the sample and the complementary region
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
open scoped Pointwise ContDiff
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
open Lattice.FlowBoth (Both)
open Lattice.FlowExterior (outside)
open Lattice.OuterTrace (Exhausts)
namespace Lattice.BoxBoth

universe v
variable {d : Type v} [Fintype d] {S X Y Z : Finset (Grid d)}
    {w : Grid d → ℝ} {F : UnitAddTorus d → ℂ} {H r n R : ℕ} {z A C : ℝ}
variable {u t : ℝ} {E : Finset (Grid d)}
variable {K ρ T τ x U M : ℝ} {Q : ℕ} {s g : UnitAddTorus d → ℝ}

def Boundary (X Y Z : Finset (Grid d)) (r : ℕ) (U : ℝ) :=
  ∀ H : ℕ, 0 < H → H ≤ r → ∃ E : Finset (Grid d),
    E.card ≤ U*H*area d r ∧ ∀ i ∉ E, ∀ j, ‖i-j‖ ≤ 9*(H:ℝ) → Same X Y Z i j

theorem exterior {A : Finset (Grid d)} (h : H ≤ r) (p : r ≤ R)
    (big : ∀ i ∈ cube d (24*R), i ∈ A)
    (eq : ∀ i ∉ E, ∀ j, ‖i-j‖ ≤ 9*(H:ℝ) → Same X Y Z i j) :
    Stable X Y (outside X Y Z A) H R E := by
  intro i hi e j hj
  obtain ⟨a,b,c⟩ := eq i e j hj
  have q : (H:ℝ) ≤ R := by exact_mod_cast h.trans p
  have ii : i ∈ A := big i (BoxProfiles.inside.mpr (by push_cast;linarith))
  have jj : j ∈ A := big j (BoxProfiles.inside.mpr (by
    push_cast;linarith [norm_sub_norm_le j i,norm_sub_rev j i]))
  refine ⟨a,b,?_⟩
  simp only [outside, Finset.mem_sdiff,ii,jj,true_and,Finset.mem_union,a,b,c]

theorem both (hs : Occupation s) (eq : ∀ y, s y = p (g y/T))
    (hT : 0 < T) (k : Profile g K) (j : Transverse g ρ) (o : 0 ≤ U) (cap : Cap d K ρ U M)
    (hr : 1 ≤ r) (gap : Gap X Y r) (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (b : Boundary X Y Z r U) :
    Both hs X Y Z (areaInv d r) r (exponent (Fintype.card d)) 36 (500*502*(2*M)^2) := by
  obtain ⟨H,R,Q,x,hp,h,p,n,sc,lx⟩ := BoxScale.choose (Fintype.card d) hr
  obtain ⟨E,e,t⟩ := b H hp h
  refine ⟨BoxIntegrated.flat hs eq hT k j hr gap hp h p xy xz yz
    (fun i _ => t i) sc o n cap e lx,fun m => cube d m,?_,?_⟩
  · intro i
    filter_upwards [eventually_ge_atTop ⌈‖i‖⌉₊] with m hm
    exact BoxProfiles.inside.mpr (Nat.ceil_le.mp hm)
  · filter_upwards [eventually_ge_atTop (24*R)] with m hm
    have q := FlowBoth.disjoint_outside X Y Z (cube d m)
    exact BoxIntegrated.flat hs eq hT k j hr gap hp h p xy q.1 q.2
      (exterior h p (fun i u => BoxProfiles.inside.mpr
        ((BoxProfiles.inside.mp u).trans (Nat.cast_le.mpr hm))) t) sc o n cap e lx

theorem uniform (hg : ContDiff ℝ ∞ (LevelChart.lift g))
    (reg : ∀ x, LevelChart.lift g x = 0 → fderiv ℝ (LevelChart.lift g) x ≠ 0)
    (o : 0 ≤ U) :
    ∃ A ≥ 0, ∀ {T : ℝ}, 0 < T → ∀ {s : UnitAddTorus d → ℝ} (hs : Occupation s),
    (∀ y, s y = p (g y/T)) →
    ∀ {r : ℕ}, 1 ≤ r → ∀ {X Y Z : Finset (Grid d)}, Gap X Y r →
    Disjoint X Y → Disjoint X Z → Disjoint Y Z → Boundary X Y Z r U →
    Both hs X Y Z (areaInv d r) r (exponent (Fintype.card d)) 36 A := by
  obtain ⟨a⟩ := LevelChart.exists_coordinates hg reg
  obtain ⟨K,k⟩ := WaveLift.profile a hg
  obtain ⟨ρ,j⟩ := WaveCone.exists_line hg reg
  obtain ⟨M,m⟩ := BoxCharge.exists_cap d K ρ U
  refine ⟨500*502*(2*M)^2,by positivity,?_⟩
  intro T hT s hs e r hr X Y Z gap xy xz yz b
  exact both hs e hT k j o m hr gap xy xz yz b

#print axioms uniform

end Lattice.BoxBoth
