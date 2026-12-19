module

public import Continuum.SpectralHessian
public import Lattice.ColdFrameSpectrum

/-!
# Finite frames and the dressed off-diagonal square

The logarithmic Hessian can be evaluated using the actual finite list
of frame vectors. Its trace weight is independent of an eigenbasis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.GramSeries (quad)
open Continuum.TraceWeight (Represents)
open Continuum.PencilBound (Effect)
open Continuum.ResolventPath (res)
open Continuum.SquareFTC (unit)
namespace Lattice.FlowHessian

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type*} [DecidableEq G]

def frame (v : G → H) (X : Finset G) : H →L[ℂ] H :=
  ∑ i ∈ X, rankOne ℂ (v i) (v i)

def weight (v : G → H) (X : Finset G) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  ∑ i ∈ X, (innerSL ℂ (v i)).comp (ContinuousLinearMap.apply ℂ H (v i))

def dressed (v : G → H) (X Y Z : Finset G) (z u t : ℝ) : H →L[ℂ] H :=
  res (z • (u • frame v X+(t • frame v Y+frame v Z)))

def current (v : G → H) (X Y Z : Finset G) (z u t : ℝ) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, ‖⟪v i,dressed v X Y Z z u t (v j)⟫_ℂ‖^2

omit [CompleteSpace H] in
theorem frame_union (v : G → H) {X Y : Finset G} (h : Disjoint X Y) :
    frame v (X ∪ Y) = frame v X+frame v Y := by
  exact Finset.sum_union h

omit [CompleteSpace H] in
theorem weight_union (v : G → H) {X Y : Finset G} (h : Disjoint X Y) :
    weight v (X ∪ Y) = weight v X+weight v Y := by
  exact Finset.sum_union h

omit [CompleteSpace H] [DecidableEq G] in
theorem weight_apply (v : G → H) (X : Finset G) (T : H →L[ℂ] H) :
    weight v X T = ∑ i ∈ X, ⟪v i,T (v i)⟫_ℂ := by
  simp [weight,sum_apply,comp_apply,apply_apply,innerSL_apply_apply]

omit [CompleteSpace H] [DecidableEq G] in
theorem frame_apply (v : G → H) (X : Finset G) (x : H) :
    frame v X x = ∑ i ∈ X, ⟪v i,x⟫_ℂ • v i := by
  simp [frame,sum_apply,rankOne_apply]

omit [CompleteSpace H] [DecidableEq G] in
theorem frame_subtype (v : G → H) (X : Finset G) :
    frame v X = ColdFrame.frame (fun i : X => v i.1) := by
  rw [frame,ColdFrame.frame]
  exact (Finset.sum_attach X _).symm

omit [DecidableEq G] in
theorem weight_represents (v : G → H) (X : Finset G) :
    Represents (frame v X) (weight v X) := by
  intro I b L R
  rw [weight_apply]
  have h (i : G) : HasSum (fun j => ⟪v i,R (b j)⟫_ℂ * ⟪b j,L (v i)⟫_ℂ)
      ⟪v i,R (L (v i))⟫_ℂ := by
    simpa only [adjoint_inner_left] using b.hasSum_inner_mul_inner (adjoint R (v i)) (L (v i))
  refine (hasSum_sum fun i (_ : i ∈ X) => h i).congr_fun fun j => ?_
  rw [frame_apply,map_sum,inner_sum]
  simp only [map_smul,inner_smul_right]

omit [DecidableEq G] in
theorem frame_symmetric (v : G → H) (X : Finset G) : (frame v X).IsSymmetric := by
  have eq : Continuum.GramSeries.op (fun i : X => v i.1) = frame v X := by
    rw [Continuum.GramSeries.op,tsum_fintype,frame_subtype,ColdFrame.frame]
  rw [← eq]
  exact Continuum.GramSeries.symmetric (v := fun i : X => v i.1) Summable.of_finite

omit [DecidableEq G] in
theorem frame_form (v : G → H) (X : Finset G) (x : H) :
    quad (frame v X) x = ∑ i ∈ X, ‖⟪v i,x⟫_ℂ‖^2 := by
  have eq : Continuum.GramSeries.op (fun i : X => v i.1) = frame v X := by
    rw [Continuum.GramSeries.op,tsum_fintype,frame_subtype,ColdFrame.frame]
  rw [← eq]
  have h := (Continuum.GramSeries.form (v := fun i : X => v i.1) Summable.of_finite x).tsum_eq
  rw [tsum_fintype] at h
  exact h.symm.trans (Finset.sum_attach X (fun i => ‖⟪v i,x⟫_ℂ‖^2))

theorem effect_of_represents {A : H →L[ℂ] H} {F : (ℝ → ℝ) → ℝ}
    (h : Continuum.CutTrace.Represents A F) : Effect A := by
  obtain ⟨s,hs,_⟩ := h
  intro x
  refine ⟨s.nonneg x,?_⟩
  have hnorm := Continuum.HilbertRows.parseval s.basis x
  rw [← (s.form x).tsum_eq,← hnorm.tsum_eq]
  exact (s.form x).summable.tsum_le_tsum (fun i => by
    rw [norm_inner_symm x]
    exact mul_le_of_le_one_left (sq_nonneg _) (hs.upper i)) hnorm.summable

omit [DecidableEq G] in
theorem restricted_effect (v : G → H) {X Y : Finset G} (h : X ⊆ Y)
    (he : Effect (frame v Y)) : Effect (frame v X) := by
  intro x
  rw [frame_form]
  refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  have ht := (he x).2
  rw [frame_form] at ht
  exact (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans ht

theorem pencil_effect (v : G → H) {X Y Z : Finset G}
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (he : Effect (frame v (X ∪ (Y ∪ Z)))) {u t : ℝ} (hu : u ∈ unit) (ht : t ∈ unit) :
    Effect (u • frame v X+(t • frame v Y+frame v Z)) := by
  intro x
  have h1 := (he x).2
  rw [frame_union v (Finset.disjoint_union_right.mpr ⟨hxy,hxz⟩),frame_union v hyz,
    Continuum.PencilBound.add,Continuum.PencilBound.add] at h1
  simp only [Continuum.PencilBound.add,Continuum.PencilBound.scale,frame_form] at h1 ⊢
  have hX : 0 ≤ ∑ i ∈ X, ‖⟪v i,x⟫_ℂ‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hY : 0 ≤ ∑ i ∈ Y, ‖⟪v i,x⟫_ℂ‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hZ : 0 ≤ ∑ i ∈ Z, ‖⟪v i,x⟫_ℂ‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact ⟨add_nonneg (mul_nonneg hu.1 hX) (add_nonneg (mul_nonneg ht.1 hY) hZ),
    (add_le_add (mul_le_of_le_one_left hX hu.2)
      (add_le_add (mul_le_of_le_one_left hY ht.2) le_rfl)).trans h1⟩

omit [CompleteSpace H] in
theorem inverse_symmetric {T : H →L[ℂ] H} (hT : T.IsSymmetric) (hU : IsUnit T) :
    (Ring.inverse T).IsSymmetric := by
  intro x y
  change ⟪Ring.inverse T x,y⟫_ℂ = ⟪x,Ring.inverse T y⟫_ℂ
  have hcancel (x : H) : T (Ring.inverse T x) = x := by
    change (T*Ring.inverse T) x = x
    rw [Ring.mul_inverse_cancel _ hU]
    rfl
  calc
    _ = ⟪Ring.inverse T x,T (Ring.inverse T y)⟫_ℂ := by rw [hcancel]
    _ = ⟪T (Ring.inverse T x),Ring.inverse T y⟫_ℂ := (hT _ _).symm
    _ = _ := by rw [hcancel]

omit [DecidableEq G] in
theorem dressed_symmetric (v : G → H) {X Y Z : Finset G}
    {z u t : ℝ} (hp : Effect (u • frame v X+(t • frame v Y+frame v Z))) (hz : -1 < z) :
    (dressed v X Y Z z u t).IsSymmetric := by
  unfold dressed res
  apply inverse_symmetric _ (Continuum.PencilBound.invertible hp hz)
  intro x y
  have hs (S : Finset G) : ⟪frame v S x,y⟫_ℂ = ⟪x,frame v S y⟫_ℂ := frame_symmetric v S _ _
  simp [inner_add_left,inner_add_right,← Complex.coe_smul,inner_smul_left,inner_smul_right,hs]

omit [CompleteSpace H] [DecidableEq G] in
theorem weighted_square (v : G → H) (X Y : Finset G) (R : H →L[ℂ] H)
    (hR : R.IsSymmetric) :
    weight v X (R*frame v Y*R) = Complex.ofReal (∑ i ∈ X, ∑ j ∈ Y, ‖⟪v i,R (v j)⟫_ℂ‖^2) := by
  rw [weight_apply]
  simp only [mul_apply_eq_comp,frame_apply,map_sum,inner_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_right,← (show ⟪R (v j),v i⟫_ℂ = ⟪v j,R (v i)⟫_ℂ from hR _ _),← inner_conj_symm (𝕜:=ℂ) (R (v j)),mul_comm]
  rw [RCLike.mul_conj,← RCLike.ofReal_pow]
  rfl

#print axioms weighted_square

end Lattice.FlowHessian
