module

public import Continuum.PhaseSwitch
public import Continuum.CutTrace

/-!
# From a phase commutator and one family of scalar tests to the mixed entropy
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.SpectrumCount (Light)
open Continuum.OrthogonalJoin (embed)
open WithLp
open Continuum.Copies (Pair left right block)
open Continuum.Mixer (turn anti UnitaryMap)
open Continuum.RankBound (Cost)
open Continuum.RealResolvent (test price)
open Continuum.LogResolvent (ell)
open Continuum.VarianceResolvent (variance)
open Continuum.CutTrace (Profile Represents)
open Continuum.PhaseSwitch (Marker)
open Continuum.PhaseDefect (comm)
namespace Continuum.MixedReduction

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Functional := (ℝ → ℝ) → ℝ

def Controls (S : Functional) (a c r k m A : ℝ) : Prop :=
  (∀ z : ℝ, -1 < z → |c*S (test z) - a*(Real.log (1+z)/(1+z))| ≤ A*r^(-k)*price z^m) ∨
  (∀ z : ℝ, -1 < z → |c*S (ell z) - a*((Real.log (1+z))^2/2)| ≤ A*r^(-k)*price z^m)

def Conclusion (S : Functional) (a c r α k η K V : ℝ) : Prop :=
  |c*S (Renyi.entropy α) - a*(Real.pi^2/6*(1+α⁻¹))| ≤ K*r^(-η) ∧
  |c*S variance - a| ≤ V*r^(-(k/8))

def Criterion (α q k m A M η K V : ℝ) : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L N : H →L[ℂ] H} {F G : Functional} {a c r B : ℝ}, 1 ≤ r →
    Represents L F → Represents N G → Cost (L-N) q B →
    |c| * (2*B) + |a| * (2+q⁻¹) ≤ M*Real.log (2+r) →
    Controls (F-G) a c r k m A → Conclusion (F-G) a c r α k η K V

theorem exists_criterion {α : ℝ} (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ k m A M : ℝ, 0 < k → 0 ≤ m → 0 ≤ A → 0 ≤ M →
      ∃ η K V : ℝ, 0 < η ∧ 0 ≤ K ∧ 0 ≤ V ∧ Criterion.{u} α q k m A M η K V := by
  obtain ⟨q,h,d⟩ := TraceReduction.reduction.{u,u} p
  refine ⟨q,h,?_⟩
  intro k m A M k₀ m₀ A₀ M₀
  obtain ⟨η,K,V,z,g,v,e⟩ := d k m A M k₀ m₀ A₀ M₀
  refine ⟨η,K,V,z,g,v,?_⟩
  intro E _ _ _ L N F G a c r B r₀ f j t h b
  obtain ⟨s,x,y⟩ := f
  obtain ⟨w,l,n⟩ := j
  obtain ⟨ι,ω,u,v',d',m',h'⟩ := t
  have eq {f : ℝ → ℝ} (o : Profile.{u} f) :
      RankShift.difference s w c f = c*(F-G) f := by
    rw [RankShift.difference,y f o,n f o]; rfl
  have u' := le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2))
      (abs_nonneg c)) _) h
  unfold Conclusion
  rw [← eq (CutTrace.entropy p),← eq CutTrace.fluctuation]
  refine e s w r₀ x l d' m' u' ?_
  rcases b with b|b
  · left
    intro z a
    rw [eq (CutTrace.resolvent a)]
    exact b _ a
  right
  intro z a
  rw [eq (CutTrace.logarithm a)]
  exact b _ a

/-- Both sides use the same real-test amplitude. The commutator is
estimated before either spatial mask is applied. -/
theorem mixed {α q k m A M η K V : ℝ} (p : Criterion.{u} α q k m A M η K V)
    {U P X Y Z : H →L[ℂ] H} {F G J L : Functional} {a c r B : ℝ}
    (r₀ : 1 ≤ r) (d : Marker U X Y Z) (x : ‖X+Z‖ ≤ 1) (y : ‖Y+Z‖ ≤ 1)
    (f : Represents (embed (X+Y+Z) P) F) (g : Represents (embed Z P) G)
    (j : Represents (embed (X+Z) P) J) (l : Represents (embed (Y+Z) P) L)
    (b : Cost (comm U P) q B)
    (h : |c| * (2*(2^q*B)) + |a| * (2+q⁻¹) ≤ M*Real.log (2+r))
    (t : Controls ((F+G)-(J+L)) a c r k m A) :
    Conclusion ((F+G)-(J+L)) a c r α k η K V :=
  p r₀ (CutTrace.unitary (Mixer.unit d.unit) (CutTrace.join f g)) (CutTrace.join j l)
    (PhaseSwitch.bound d P x y b) h t

end Continuum.MixedReduction
