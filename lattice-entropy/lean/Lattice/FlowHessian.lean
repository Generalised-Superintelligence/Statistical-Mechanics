module

public import Lattice.FlowHessianCore
public import Lattice.CropBox
public import Lattice.SiteTrace

/-!
# Mixed logarithmic trace as an integral of dressed frame correlations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder MatrixOrder Classical InnerProductSpace ComplexConjugate
open Continuum.LogResolvent (ell)
open Continuum.CutTrace (Represents)
open Continuum.PencilBound (Effect)
open Continuum.LogPotential (potential)
open Continuum.SquareFTC (unit)
open Lattice.Symbol
namespace Lattice.FlowHessian

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type*} [DecidableEq G] {z u t : ℝ}

omit [DecidableEq G] in
theorem potential_eq (v : G → H) {X : Finset G} {F : (ℝ → ℝ) → ℝ}
    (s : Represents (frame v X) F) (hz : -1 < z) :
    potential (z • frame v X) (z • weight v X) = Complex.ofReal (F (ell z)) := by
  have e := effect_of_represents s
  obtain ⟨b,_,h⟩ := s
  rw [Continuum.LogSpectrum.formula b (weight_represents v X) e hz,Continuum.LogSpectrum.total,
    h _ (Continuum.CutTrace.logarithm hz)]

omit [DecidableEq G] in
theorem response_eq (v : G → H) (X Y Z : Finset G)
    (e : Effect (u • frame v X + (t • frame v Y+frame v Z))) (hz : -1 < z) :
    Continuum.MixedHessian.response (z • weight v X)
      (z • frame v X) (z • frame v Y) (z • frame v Z) u t =
      Complex.ofReal (z^2*current v X Y Z z u t) := by
  have r := weighted_square v X Y _ (dressed_symmetric v e hz)
  unfold Continuum.MixedHessian.response
  dsimp only
  rw [← smul_comm z u,← smul_comm z t,← smul_add z,← smul_add z,
    smul_apply,mul_smul_comm,smul_mul_assoc,map_smul_of_tower]
  change z • z • weight v X (dressed v X Y Z z u t * frame v Y * dressed v X Y Z z u t) = _
  rw [r,Complex.ofReal_mul,pow_two,Complex.ofReal_mul,← mul_smul,← Complex.coe_smul,
    smul_eq_mul,Complex.ofReal_mul]
  rfl

theorem difference (v : G → H) (F : Finset G → (ℝ → ℝ) → ℝ)
    (rep : ∀ U, Represents (frame v U) (F U)) {X Y Z : Finset G}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (hz : -1 < z) :
    (F (X ∪ Y ∪ Z) (ell z)+F Z (ell z)) - (F (X ∪ Z) (ell z)+F (Y ∪ Z) (ell z)) =
      -(∫ u in (0:ℝ)..1, ∫ t in (0:ℝ)..1, z^2*current v X Y Z z u t) := by
  have e := effect_of_represents (rep (X ∪ (Y ∪ Z)))
  have iu : ∀ s ∈ unit, ∀ u ∈ unit, ∀ t ∈ unit,
      IsUnit (1+s • (u • (z • frame v X)+(t • (z • frame v Y)+z • frame v Z))) := by
    intro s hs u hu t ht
    have j := Continuum.PencilBound.invertible (Continuum.PencilBound.path
      (pencil_effect v xy xz yz e hu ht) hs) hz
    rwa [smul_comm z s,smul_add z,smul_add z,smul_comm z u,smul_comm z t] at j
  have eq := Continuum.MixedHessian.difference
    (Continuum.TraceWeight.smul (weight_represents v X) z)
    (Continuum.TraceWeight.smul (weight_represents v Y) z)
    (Continuum.TraceWeight.smul (weight_represents v Z) z) iu
  apply Complex.ofReal_injective
  rw [Finset.union_assoc,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
    ← potential_eq v (rep _) hz,← potential_eq v (rep _) hz,
    ← potential_eq v (rep _) hz,← potential_eq v (rep _) hz,
    frame_union v (Finset.disjoint_union_right.mpr ⟨xy,xz⟩),
    weight_union v (Finset.disjoint_union_right.mpr ⟨xy,xz⟩),
    frame_union v yz,weight_union v yz,frame_union v xz,weight_union v xz,Complex.ofReal_neg]
  simp only [smul_add]
  refine Eq.trans (Eq.trans (by abel) eq) ?_
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro u hu
  dsimp only
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact response_eq v X Y Z (pencil_effect v xy xz yz e hu ht) hz

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem site (ha : Occupation a) (U : Finset (d → ℤ)) :
    Represents (frame (Gram.vector ha) U) (fun f => SiteTrace.trace ha f U) := by
  rw [frame_subtype]
  exact ColdFrame.represents_frame _ (Gram.positive ha U).isHermitian
    (fun i j => (Gram.inner_eq ha i.1 j.1).symm) (SiteTrace.eigenvalue_mem ha U)

theorem identity (ha : Occupation a) {X Y Z : Finset (d → ℤ)}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (hz : -1 < z) :
    CropBox.mixed (SiteTrace.trace ha (ell z)) X Y Z =
      -(∫ u in (0:ℝ)..1, ∫ t in (0:ℝ)..1, z^2*current (Gram.vector ha) X Y Z z u t) :=
  difference (Gram.vector ha) (fun U f => SiteTrace.trace ha f U) (site ha) xy xz yz hz

#print axioms identity

end Lattice.FlowHessian
