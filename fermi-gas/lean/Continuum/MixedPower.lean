module

public import Continuum.PatchAverage

/-!
# A criterion for the difference between mixed entropy and mixed number variance
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
open Continuum.Rates (Scale Poly Rapid)
open Continuum.SmoothFamily (Movable)
open Continuum.MultiplierFamily (Spatial)
open Continuum.RegularPacket (Regular)
open Continuum.HardySplit (lower)
open Continuum.HardyLog (Data part first)
open Continuum.LipFamily (LipschitzOn)
open Continuum.FlatPhase (spin rotation)
open Continuum.FlatResponse (response)
open Continuum.PacketModel (Models Preserves)
open Continuum.DressedProjection (Solves left right)
open Continuum.Band (Window Dom)
open Continuum.PlaneRows (plane fourier projection)
open Continuum.ZeroExtension (pad)
open Continuum.CountKernel (unitMass)
open Continuum.SpatialMask (mask)
open Continuum.AngularBand (occupied)
open Continuum.PacketFrame (frame compress)
open Continuum.SquareFTC (unit)
open Continuum.RealResolvent (price)
open Continuum.WaveComparison (factor primary secondary)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WaveMask (pencil potential)
open Continuum.WaveResponse (deformed forward)
open Continuum.FlatPhase (amplitude)
open Continuum.SeparableResponse (attenuation)
open Continuum.SignedDuality (spec)
open Continuum.TraceDefect (Cross)
open Continuum.WindowVariation (Variation vector)
open Continuum.WavePrice (logWeight)
open Continuum.WindowLog (label logarithm)
open Continuum.FullPotential (operator)
open Continuum.MarkedSea (Problem cost gain base actual localWeight globalWeight logField
  direct reverse primaryOp secondaryOp Target)
open Continuum.SeaFamily (Control)
open Continuum.FlatModel (plain dressed turn)
open Continuum.TangentFit (Fit test)
open Continuum.BalancedPair (Balanced)
open Continuum.PacketBound (Small)
open Continuum.PatchComparison (L R Matches)
open Continuum.FiniteAverage (mean)
open Continuum.Exceptional (Grid Many good)
open Continuum.PatchAverage (Scheme)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.VarianceResolvent (variance)
namespace Continuum.MixedPower

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Z Γ : Window E} {z u v : ℝ}

def Supports (Γ : Window E) : Prop :=
  ∀ {D : Window E} {b : Scale} {p : ℕ → Problem D} {r : ℕ → ℝ},
    Control b p → (∀ i, 1 ≤ r i) → Rapid b (fun i => (r i)⁻¹) →
      (∀ i, (p i).Γ = scale Γ (r i)) → ∃ g W, Scheme b p g W

structure Trial (D Γ : Window E) (M : ℝ) where
  data : Problem D
  radius : ℝ
  lower : 1 ≤ radius
  sea : data.Γ = scale Γ radius
  perimeter : MarkedSea.Bounded data M

variable {M N δ α : ℝ} {n : ℕ}

theorem uniform (h : Supports Γ) (d : Variation D N) (M : ℝ) :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧ ∀ x : Trial D Γ M,
      Target x.data (A*x.radius^(-k)*cost x.data^(5+1:ℝ)) := by
  refine PowerChoice.uniform (r := fun x : Trial D Γ M => x.radius)
    (w := fun x => cost x.data) (P := fun x => Target x.data)
    (fun x => x.lower) (fun _ => MarkedSea.unit_cost _) (PacketCost.constant_bound D)
    (by norm_num) (fun _ => MarkedSea.monotone _) (fun _ => PacketCost.coarse _) ?_
  intro b x t w
  have o := SeaFamily.control (p := fun i => (x i).data) d w (fun i => (x i).perimeter)
  obtain ⟨g,W,y⟩ := h o (fun i => (x i).lower) t (fun i => (x i).sea)
  obtain ⟨r,j,k⟩ := PatchAverage.bound o y
  exact ⟨r,j,Eventually.of_forall k⟩

theorem reduction (h : Supports Γ) (b : PatchCover.Local n (frontier Γ.region))
    (d : Variation D N) (M : ℝ) (t : 0 < δ) (p : 0 < α) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {X Y Z : Window E} {r : ℝ}, Cuts D X Y Z → Variation X M →
        Variation Y M → Variation Z M → Gap X Y δ → 1 ≤ r →
        |(r^n)⁻¹ * mixed X Y Z (scale Γ r) (Renyi.entropy α) -
          (r^n)⁻¹ * mixed X Y Z (scale Γ r) variance * (Real.pi^2/6*(1+α⁻¹))| ≤ K*r^(-η) := by
  obtain ⟨k,A,j,m,e⟩ := uniform h d M
  obtain ⟨η,K,a,c,v⟩ := PlaneCriterion.reduction D Γ b t p j
    (show (0:ℝ) ≤ 5+1 by norm_num) m
  refine ⟨η,K,a,c,?_⟩
  intro X Y Z r l x y z q u
  refine v l q u ?_
  intro w w₀ b i s g
  exact e ⟨⟨X,Y,Z,scale Γ r,w,b,s,l,w₀,i,g⟩,r,u,rfl,x,y,z⟩

end Continuum.MixedPower
