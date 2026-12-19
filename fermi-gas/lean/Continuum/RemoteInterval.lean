module

public import Continuum.RemoteResponse

/-!
# A power bound on the response to extending a distant interval
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res)
open Continuum.PencilBound (Effect)
open Continuum.Band (Window Dom kernel data)
open Continuum.SignedDuality (spec effect weightOf)
open Continuum.MixedWindow (Cuts combined)
open Continuum.WindowHessian (overlap current)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (attenuation)
open Continuum.ScaledMixed (scale)
open Continuum.UniformMixed (Gap)
open Continuum.WindowVariation (Variation)
namespace Continuum.RemoteInterval

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D X Y Z Γ : Window E} {z u v r k A m δ N M : ℝ}

open Continuum.RoundWindow (reference)
open Continuum.RemoteResponse (readout)

variable {W : Window ℝ}

theorem uniform (d : Variation W N) (M : ℝ) (t : 0 < δ) :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧
      ∀ {X Y Z : Window ℝ} {r : ℝ}, Cuts W X Y Z → Variation X M →
        Variation Y M → Variation Z M → Gap X Y δ → 1 ≤ r →
        ∀ z : ℝ, -1 < z → ∀ u ∈ unit,
          ‖readout X Y Z (scale (reference ℝ) r) z u 0 -
            readout X Y Z (scale (reference ℝ) r) z u 1 -
            (Real.log (1+z) / (1+u*z)) • overlap X Y (scale (reference ℝ) r)‖ ≤
              |z| * (A*r^(-k)*price z^(5+1:ℝ)) := by
  let Γ := reference ℝ
  have g := RoundWindow.smooth (E:=ℝ)
  obtain ⟨C,c,o⟩ := GraphAtlas.tangent Γ.bounded g
  obtain ⟨k,A,j,m,e⟩ := MixedPower.uniform (QuadraticEstimate.supports o c) d M
  obtain ⟨B,l,f⟩ := ScaledMixed.cover Γ (GraphChart.charts g (n:=0) (by simp))
  obtain ⟨H,h,q⟩ := PacketLibrary.common W t
  have w := PlaneCriterion.positive W l
  refine ⟨k,H*PlaneCriterion.volumeCost W B*A,j,by positivity,?_⟩
  intro X Y Z r a x y z s i v p u b
  obtain ⟨F,T,O,α,β,γ,σ,τ⟩ := q X.region (fun _ k => a.inside (Or.inl (Or.inl k)))
    Y.region (fun _ k => a.inside (Or.inl (Or.inr k))) s
  refine RemoteResponse.estimate a p b (fun v' n' => ?_)
  have l' := e ⟨⟨X,Y,Z,scale Γ r,v,u,v',a,p,b,n'⟩,r,i,rfl,x,y,z⟩
  have y' := PlaneCriterion.estimate a p b n' α β γ σ (f r i) l'
  simp only [pow_zero,inv_one,one_smul] at y'
  refine y'.trans ?_
  have r₀ := zero_lt_one.trans_le i
  have r₁ := zero_lt_one.trans_le (LogResolvent.unit p)
  change O*PlaneCriterion.volumeCost W B*(A*r^(-k)*price v^(5+1:ℝ)) ≤ _
  rw [← mul_assoc,← mul_assoc]
  gcongr

def change (X Y Z Γ : Window ℝ) (z u : ℝ) :=
  (1+u*z) • (readout X Y Z Γ z u 0 - readout X Y Z Γ z u 1)

def cost (z u : ℝ) := |1+u*z| * |z| * price z^(5+1:ℝ)

theorem linear (d : Variation W N) (M : ℝ) (t : 0 < δ) :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧
      ∀ {X Y Z : Window ℝ} {r : ℝ}, Cuts W X Y Z → Variation X M →
        Variation Y M → Variation Z M → Gap X Y δ → 1 ≤ r →
        ∀ z : ℝ, -1 < z → ∀ u ∈ unit,
          ‖change X Y Z (scale (reference ℝ) r) z u -
            Real.log (1+z) • overlap X Y (scale (reference ℝ) r)‖ ≤ A*r^(-k)*cost z u := by
  obtain ⟨k,A,p,c,f⟩ := uniform d M t
  refine ⟨k,A,p,c,?_⟩
  intro X Y Z r a x y w g i z h u b
  have j := f a x y w g i z h u b
  have m := (SeparableResponse.positive h b).ne'
  unfold change
  nth_rw 1 [← mul_div_cancel₀ (Real.log (1+z)) m]
  rw [← smul_smul,← smul_sub,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left j (abs_nonneg _)).trans_eq ?_
  unfold cost
  ring

def referenceShift := Real.exp 1 - 1

def residual (X Y Z Γ : Window ℝ) (z u : ℝ) :=
  change X Y Z Γ z u - Real.log (1+z) • change X Y Z Γ referenceShift u

def budget (z u : ℝ) := cost z u + |Real.log (1+z)| * cost referenceShift u

theorem cancel (d : Variation W N) (M : ℝ) (t : 0 < δ) :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧
      ∀ {X Y Z : Window ℝ} {r : ℝ}, Cuts W X Y Z → Variation X M →
        Variation Y M → Variation Z M → Gap X Y δ → 1 ≤ r →
        ∀ z : ℝ, -1 < z → ∀ u ∈ unit,
          ‖residual X Y Z (scale (reference ℝ) r) z u‖ ≤ A*r^(-k)*budget z u := by
  obtain ⟨k,A,p,c,f⟩ := linear d M t
  refine ⟨k,A,p,c,?_⟩
  intro X Y Z r a x y w g i z h u b
  have j := f a x y w g i z h u b
  have l : -1 < referenceShift := by unfold referenceShift; linarith [Real.exp_pos 1]
  have v := f a x y w g i referenceShift l u b
  rw [show 1+referenceShift = Real.exp 1 by unfold referenceShift;ring,
    Real.log_exp,one_smul] at v
  unfold residual budget
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Real.log (1+z) • overlap X Y
    (scale (reference ℝ) r)) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,norm_sub_rev (overlap _ _ _)]
  exact (add_le_add j (mul_le_mul_of_nonneg_left v (abs_nonneg _))).trans_eq (by ring)

end Continuum.RemoteInterval
