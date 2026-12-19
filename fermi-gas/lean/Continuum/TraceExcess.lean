module

public import Continuum.EntropyBudget
public import Continuum.TubeVariation

/-!
# Entropy after subtracting the universal variance contribution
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
namespace Continuum.TraceExcess

universe u
variable {α q K M : ℝ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →L[ℂ] H} {F G : Functional}

def weight (α : ℝ) := Real.pi^2/6*(1+α⁻¹)

def excess (α : ℝ) (F : Functional) := F (Renyi.entropy α) - F variance * weight α

theorem positive (p : 0 < α) : 0 < weight α := by unfold weight; positivity

theorem control (h : 0 < α) (a : q ∈ Ioo (0:ℝ) 1) (w : Controlled α q K)
    (x : Represents A F) (y : Represents B G) (d : Cost (A-B) q M) :
    |excess α F-excess α G| ≤ (K+2*weight α)*M := by
  have j := VarianceBudget.difference x y a.1 a.2.le d 1
  rw [one_mul,abs_one,one_mul,Pi.sub_apply] at j
  rw [excess,excess,sub_sub_sub_comm,← sub_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (positive h)]
  exact (add_le_add (EntropyBudget.bound h a w x y d)
    (mul_le_mul_of_nonneg_right j (positive h).le)).trans_eq (by ring)

theorem free (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Cost (0 : H →L[ℂ] H) q 0 := by
  refine ⟨PEmpty,fun _ => 0,fun _ => 0,fun _ => 0,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> simp

theorem unique (h : 0 < α) (x : Represents A F) (y : Represents A G) :
    excess α F = excess α G := by
  obtain ⟨q,p,K,_,l⟩ := EntropyBudget.control h
  have w := control h p l x y (M := 0) (by rw [sub_self]; exact free _ _)
  rwa [mul_zero,abs_nonpos_iff,sub_eq_zero] at w

omit [CompleteSpace H] in
theorem empty (h : 0 < α) (x : Represents (0 : H →L[ℂ] H) F) : excess α F = 0 := by
  obtain ⟨s,_,e⟩ := x
  have w (i) : s.level i = 0 := by
    have b := congrArg norm (s.eigen i)
    simpa only [zero_apply,norm_zero,norm_smul,s.basis.orthonormal.norm_eq_one,mul_one,
      Complex.norm_real,norm_eq_zero] using b.symm
  rw [excess,← e _ (CutTrace.entropy h),← e _ CutTrace.fluctuation]
  simp [w,FourierDuality.endpoint h,variance]

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def value (α : ℝ) (D Γ : Window E) := excess α (Band.trace D Γ)

theorem exchange (h : 0 < α) (D Γ : Window E) : value α D Γ = value α Γ D := by
  rw [value,value,excess,excess,SignedDuality.exchange D Γ (CutTrace.entropy h),
    SignedDuality.exchange D Γ CutTrace.fluctuation]

theorem move (h : 0 < α) (D Γ : Window E) (a : E) :
    value α (Band.move D a) Γ = value α D Γ := by
  rw [exchange h,exchange h D Γ]
  have p := ShiftedBand.unit Γ a
  have y : Mixer.UnitaryMap (adjoint (ShiftedBand.mode Γ a)) := by
    rw [Mixer.UnitaryMap,adjoint_adjoint]
    exact ⟨p.2,p.1⟩
  have k := CutTrace.unitary y (Band.represents Γ D)
  rw [embed,adjoint_adjoint,ShiftedBand.conjugate] at k
  exact unique h (Band.represents _ _) k

theorem void (h : 0 < α) {D : Window E} (e : D.region = ∅) (Γ : Window E) :
    value α D Γ = 0 := by
  rw [exchange h]
  have t : kernel Γ D = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (ext_inner_map _ _).mp
    intro f
    change ⟪kernel Γ D f,f⟫_ℂ = ⟪(0:Dom Γ),f⟫_ℂ
    rw [Band.diagonal,e,setIntegral_empty,Complex.ofReal_zero,inner_zero_left]
  have k := Band.represents Γ D
  rw [t] at k
  exact empty h k

end Continuum.TraceExcess
