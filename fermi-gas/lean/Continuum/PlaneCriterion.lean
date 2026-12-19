module

public import Continuum.PacketLibrary

/-!
# Reducing the bulk trace error to two operator estimates on individual waves
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.RowOperator (Family)
open Continuum.HilbertRows (Rows)
open Continuum.FourierRows (wave phase)
open Continuum.FourierTrace (transform)
open Continuum.Band (Window Dom kernel)
open Continuum.CompressionPair (pull push)
open Continuum.SpatialMask (mask)
open Continuum.PhaseModulation (shift)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec weightOf)
open Continuum.DressedProjection (Solves Separates)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WindowHessian (current overlap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.PlaneRows (fourier plane projection radius expectation)
open Continuum.WaveMask (potential pencil)
open Continuum.WaveResponse (deformed forward)
open Continuum.BalancedPair (Balanced out back)
open Continuum.SeparableResponse (attenuation)
open Continuum.SquareFTC (unit)
open Continuum.PacketBound (Small budget)
open Continuum.PacketProducts (Bound)
open Continuum.UniformMixed (Area Gap)
open Continuum.ScaledMixed (scale)
open Continuum.WaveComparison (factor primary secondary)
open Continuum.RealResolvent (price)
open Continuum.VarianceResolvent (variance)
open Metric
namespace Continuum.PlaneCriterion

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

def Approximation (z u v e : ℝ) : Prop :=
  ∃ (L R : Dom D →L[ℂ] Dom D) (l o : ℝ),
    Balanced (forward D X Y (projection D Γ))
      (forward D Y X (deformed D X Y Z Γ z u v)) L R ∧
    Small (primary D X Y Z Γ z u v L) l ∧ Small (secondary D X Y Γ z u v R) o ∧
    l + ‖factor z u v‖*o ≤ e

def volumeCost (B : ℝ) := 2*(radius D*(B*volume.real (closedBall (0:E) 2)))

theorem positive {B : ℝ} (b : 0 ≤ B) : 0 ≤ volumeCost D B := by
  unfold volumeCost radius
  positivity

variable {D X Y Z Γ} {B z u v e c A : ℝ}

theorem normalized {w : Finset E} (k : |c| * w.card ≤ B) :
    |c| * budget D w ≤ volumeCost D B := by
  unfold budget PlaneShell.skin volumeCost
  have r : 0 ≤ radius D := Real.sqrt_nonneg _
  calc
    _ = 2*(radius D*((|c| * w.card)*volume.real (closedBall (0:E) 2))) := by ring
    _ ≤ _ := by gcongr

theorem estimate (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit) (r : v ∈ unit)
    {χ : Dom D →L[ℂ] Dom D} {f : E → ℂ} (m : Acts χ f)
    (x : ∀ p ∈ X.region, f p = 1) (y : ∀ p ∈ Y.region, f p = 0)
    (g : Bound χ A) (w : Area Γ c B) (d : Approximation D X Y Z Γ z u v e) :
    ‖c • (current X Y Z Γ z u v - attenuation z u v • overlap X Y Γ)‖ ≤
      A*volumeCost D B*e := by
  obtain ⟨L,R,l,o,t,i,j,k⟩ := d
  obtain ⟨P,s,p⟩ := w
  have n := PacketProducts.nonneg g
  have n₁ := PacketBound.nonneg i
  have n₂ := PacketBound.nonneg j
  have y₀ : 0 ≤ B := (by positivity : 0 ≤ |c| * P.card).trans s
  have y₁ := positive D y₀
  rw [WaveComparison.cancel a h b r m x y t,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg c)).trans ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (g.shift i p) (mul_le_mul_of_nonneg_left (g.shift j p) (norm_nonneg _)))
    (abs_nonneg c)).trans ?_
  calc
    _ = A * (|c| * budget D P) * (l+‖factor z u v‖*o) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (normalized s) n) k
      (by positivity) (by positivity)

theorem reduction (D Γ : Window E) {n : ℕ} {α δ k m : ℝ}
    (b : PatchCover.Local n (frontier Γ.region)) (d : 0 < δ) (p : 0 < α)
    (k₀ : 0 < k) (m₀ : 0 ≤ m) (A₀ : 0 ≤ A) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {X Y Z : Window E} {r : ℝ}, Cuts D X Y Z → Gap X Y δ → 1 ≤ r →
        (∀ z : ℝ, -1 < z → ∀ u ∈ unit, ∀ v ∈ unit,
          Approximation D X Y Z (scale Γ r) z u v (A*r^(-k)*price z^m)) →
        |(r^n)⁻¹ * mixed X Y Z (scale Γ r) (Renyi.entropy α) -
          (r^n)⁻¹ * mixed X Y Z (scale Γ r) variance * (Real.pi^2/6*(1+α⁻¹))| ≤ K*r^(-η) := by
  obtain ⟨B,l,e⟩ := ScaledMixed.cover Γ b
  obtain ⟨C,t,q⟩ := PacketLibrary.common D d
  have w := positive D l
  obtain ⟨η,K,g,j,y⟩ := ResponseTransfer.reduction D Γ b d p k₀ m₀
    (show 0 ≤ C*volumeCost D B*A by positivity)
  refine ⟨η,K,g,j,?_⟩
  intro X Y Z r a h s x
  obtain ⟨f,T,O,u,i,j',o,z⟩ := q X.region (fun _ k => a.inside (Or.inl (Or.inl k)))
    Y.region (fun _ k => a.inside (Or.inl (Or.inr k))) h
  apply y a h s
  intro w' k' v m' v' n'
  refine (estimate a k' m' n' u i j' o (e r s) (x _ k' _ m' _ n')).trans ?_
  have r₀ : 0 < r := zero_lt_one.trans_le s
  have r₁ := zero_lt_one.trans_le (LogResolvent.unit k')
  rw [← mul_assoc,← mul_assoc]
  gcongr

end Continuum.PlaneCriterion
