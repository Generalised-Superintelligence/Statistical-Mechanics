module

public import Lattice.WaveInteraction
public import Lattice.WaveProduct
public import Lattice.WavePacket

/-!
# The generator, its exact residual, and the double difference identity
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
namespace Lattice.WaveGenerator

universe v
variable {d : Type v} [Fintype d] {A B J : Operator (Grid d)}
    {w v : Grid d → ℝ} {F G : UnitAddTorus d → ℂ}
    {g s : UnitAddTorus d → ℝ} {T τ : ℝ}

scoped instance negInvariant (d : Type v) [Fintype d] :
    Measure.IsNegInvariant (volume : Measure (UnitAddTorus d)) :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular _

def kernel (T τ : ℝ) (g : UnitAddTorus d → ℝ) (F : UnitAddTorus d → ℂ)
    (x y : UnitAddTorus d) : ℂ := (phase T τ (g x-g y):ℂ) / 2 * F (x-y)

theorem realize (hT : 0 < T) (ht : 0 < τ) (cg : Continuous g) (f : Plan w F) :
    ∃ J, Represents J (kernel T τ g F) ∧ Orbit J := by
  have c := WavePacket.smooth f
  have k := WavePhase.continuous hT ht
  have u : Continuous (Function.uncurry (kernel T τ g F)) := by
    unfold Function.uncurry kernel
    fun_prop
  obtain ⟨J,h⟩ := WaveKernel.realize (WaveKernel.bounded u)
  refine ⟨J,h,WaveProduct.orbit (WaveProduct.skew h fun x y => ?_)⟩
  rw [kernel,kernel,map_mul,map_div₀,Complex.conj_ofReal,map_ofNat,
    WavePacket.symmetry f,show g y-g x = -(g x-g y) by ring,WavePhase.odd,Complex.ofReal_neg]
  ring

theorem defect (hs : Occupation s) (eq : ∀ x, s x = FlowLogistic.p (g x/T))
    (f : Plan w F) (u : Acts A w) (j : Represents J (kernel T τ g F)) :
    Represents (FlowConjugate.defect A J (op hs))
      (fun x y => (err T τ (g x) (g y):ℂ) / 2 * F (x-y)) := by
  have a := WavePacket.acts f u
  have r := WaveKernel.right a hs
  have l := WaveKernel.left a hs
  refine WaveKernel.congr (WaveKernel.sub (WaveKernel.sub (WaveKernel.right j hs)
    (WaveKernel.left j hs)) (WaveKernel.sub (WaveKernel.scale (WaveKernel.add r l) (1/2))
      (WaveKernel.right l hs))) fun x y => ?_
  simp only [eq,err,kernel,WaveInteraction.cost,FlowLogistic.interaction]
  push_cast
  ring

theorem bare (hs : Occupation s) (f : Plan w F) (u : Acts A w) :
    Represents (bracket A (op hs)) (fun x y => ((s y-s x:ℝ):ℂ)*F (x-y)) := by
  have a := WavePacket.acts f u
  refine WaveKernel.congr (WaveKernel.sub (WaveKernel.right a hs) (WaveKernel.left a hs))
    fun x y => ?_
  rw [Complex.ofReal_sub]
  ring

def delta (T τ : ℝ) (g : UnitAddTorus d → ℝ) (x y r : UnitAddTorus d) : ℝ :=
  phase T τ (g x - g (y+r)) - phase T τ (g (x-r) - g y)

theorem mixed (hT : 0 < T) (ht : 0 < τ) (cg : Continuous g)
    (f : Plan w F) (b : Plan v G) (u : Acts B v)
    (j : Represents J (kernel T τ g F)) :
    Represents (J*B-B*J) (fun x y => ∫ r, G r * (delta T τ g x y r:ℂ) / 2 * F (x-y-r)) := by
  have a := WavePacket.acts b u
  have fc := WavePacket.smooth f
  have bc := WavePacket.smooth b
  have pc := WavePhase.continuous hT ht
  refine WaveKernel.congr (WaveKernel.sub (WaveProduct.product j a) (WaveProduct.product a j))
    fun x y => ?_
  unfold WaveProduct.join kernel
  rw [← integral_add_left_eq_self (fun r => _ * G (r-y)) y,
    ← integral_sub_left_eq_self (fun r => G (x-r) * _) volume x]
  rw [← integral_sub]
  · apply integral_congr_ae
    filter_upwards with r
    rw [delta,Complex.ofReal_sub,add_sub_cancel_left,sub_sub_cancel,
      show x-(y+r)=x-y-r by abel,show x-r-y=x-y-r by abel]
    ring
  all_goals
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

#print axioms realize
#print axioms defect
#print axioms mixed

end Lattice.WaveGenerator
