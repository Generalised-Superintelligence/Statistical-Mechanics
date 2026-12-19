module

public import Continuum.SmallWindow

/-!
# Uniform dependence of the spectral excess on the spatial mask
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
open Continuum.PowerEnvelope (moment)
namespace Continuum.TraceModulus

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

def empty (E : Type u) [NormedAddCommGroup E] [MeasurableSpace E] : Window E :=
  ⟨∅,MeasurableSet.empty,Bornology.isBounded_empty⟩

theorem kernel_zero (Γ : Window E) : kernel Γ (empty E) = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  change ⟪kernel Γ (empty E) f,f⟫_ℂ = ⟪(0:Dom Γ),f⟫_ℂ
  rw [Band.diagonal,show (empty E).region = ∅ from rfl,setIntegral_empty,
    Complex.ofReal_zero,inner_zero_left]

theorem bounded (D Γ : Window E) (p : 0 < α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {X : Window E} {r : ℝ}, X.region ⊆ D.region → 1 ≤ r →
      |value α X (scale Γ r)| ≤ A * r^Module.finrank ℝ E := by
  obtain ⟨q,h,K,k,w⟩ := EntropyBudget.control p
  obtain ⟨M,m,g⟩ := PowerEnvelope.uniform D Γ h
  have l := TraceExcess.positive p
  refine ⟨(K+2*weight α)*M,by positivity,?_⟩
  intro X r a j
  have d := RankBound.mono (SmallWindow.cost h.1 _ _) (g a j)
  have b := TraceExcess.control p h w (Band.represents (scale Γ r) X)
    (Band.represents (scale Γ r) (empty E)) (M := M*r^Module.finrank ℝ E)
    (by rw [kernel_zero,sub_zero]; exact d)
  rw [← value,← value,← TraceExcess.exchange p X,
    ← TraceExcess.exchange p (empty E),TraceExcess.void p (D := empty E) rfl,sub_zero,← mul_assoc] at b
  exact b

theorem holder (D Γ : Window E) (p : 0 < α) :
    ∃ s ∈ Ioo (0:ℝ) 1, ∃ A : ℝ, 0 ≤ A ∧
      ∀ {X Y : Window E} {r t : ℝ}, X.region ⊆ D.region → Y.region ⊆ D.region →
        1 ≤ r → volume.real (symmDiff X.region Y.region) ≤ t →
        |value α X (scale Γ r)-value α Y (scale Γ r)| ≤
          A * (r^Module.finrank ℝ E)^2 * t^s := by
  obtain ⟨q,h,K,k,w⟩ := EntropyBudget.control p
  obtain ⟨M,m,g⟩ := SmallWindow.difference D Γ h
  have l := TraceExcess.positive p
  refine ⟨q/2,⟨half_pos h.1,by linarith [h.2]⟩,(K+2*weight α)*M,by positivity,?_⟩
  intro X Y r t x y u v
  rw [TraceExcess.exchange p X,TraceExcess.exchange p Y]
  exact (TraceExcess.control p h w (Band.represents _ _) (Band.represents _ _)
    (g x y u v)).trans_eq (by ring)

theorem agrees (p : 0 < α) (X Y Γ : Window E)
    (w : volume.real (symmDiff X.region Y.region) = 0) : value α X Γ = value α Y Γ := by
  obtain ⟨s,h,A,_,g⟩ := holder (Band.union X Y) Γ p
  have k := g (X := X) (Y := Y) subset_union_left subset_union_right (r := 1) le_rfl w.le
  have j : scale Γ 1 = Γ := by cases Γ; simp [scale]
  rwa [j,Real.zero_rpow h.1.ne',mul_zero,abs_nonpos_iff,sub_eq_zero] at k

end Continuum.TraceModulus
