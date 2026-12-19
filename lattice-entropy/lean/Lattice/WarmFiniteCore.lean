module

public import Lattice.WarmCut
public import Lattice.SitePowerFinite
public import Continuum.TraceWeight
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial traces of a split finite window

A trimmed operator acts on finite site coordinates by its compression.
Two disjoint trims preserve their respective subspaces. Constant
polynomial terms cancel on the exterior of the finite window, so the
trace weight is the sum of three ordinary finite diagonals.
-/

@[expose] public section
noncomputable section
open Set Filter Topology ContinuousLinearMap InnerProductSpace Polynomial
open scoped Classical InnerProductSpace lp
open Lattice.SiteMask
open Lattice.WarmCut (Operator trim splitAt)
open Lattice.SitePower (FiniteSpace lift lower compression point)
open Continuum.TraceWeight (Represents)
namespace Lattice.WarmFinite

variable {G : Type*}

def latticeBasis (G : Type*) : HilbertBasis G ℂ (Space G) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (Space G))

theorem latticeBasis_point (i : G) : latticeBasis G i = point i := rfl

theorem trim_inter (U V : Set G) (X : Operator G) :
    trim U (trim V X) = trim (U ∩ V) X := by
  calc
    _ = (mask U*mask V)*X*(mask V*mask U) := by unfold trim; simp only [mul_assoc]
    _ = _ := by rw [WarmCut.mask_mul,WarmCut.mask_mul,Set.inter_comm V U]; rfl

theorem split_trim_subset (E U : Finset G) (h : E ⊆ U) (X : Operator G) :
    splitAt E (trim (U : Set G) X) = trim (E : Set G) X + trim ((U \ E : Finset G) : Set G) X := by
  rw [splitAt,trim_inter,trim_inter]
  have e : (E : Set G) ∩ (U : Set G) = (E : Set G) := Set.inter_eq_left.mpr h
  have c : (E : Set G)ᶜ ∩ (U : Set G) = ((U \ E : Finset G) : Set G) := by
    ext i
    simp only [mem_inter_iff,mem_compl_iff,Finset.mem_coe,Finset.mem_sdiff]
    tauto
  rw [e,c]

theorem trim_lift (S : Finset G) (X : Operator G) (v : FiniteSpace S) :
    trim (S : Set G) X (lift S v) = lift S (compression X S v) := by
  have e : mask (S : Set G) (lift S v) = lift S v :=
    DFunLike.congr_fun (SitePower.mask_lift S) v
  rw [WarmCut.trim_apply,e]
  change mask (S : Set G) (X (lift S v)) = lift S (lower S (X (lift S v)))
  exact (DFunLike.congr_fun (range_projection S) _).symm

theorem trim_lift_disjoint (S T : Finset G) (h : Disjoint (T : Set G) (S : Set G))
    (X : Operator G) (v : FiniteSpace S) : trim (T : Set G) X (lift S v) = 0 := by
  have e : mask (S : Set G) (lift S v) = lift S v :=
    DFunLike.congr_fun (SitePower.mask_lift S) v
  have q : mask (T : Set G) (lift S v) = 0 := by
    rw [← e,← mul_apply_eq_comp,WarmCut.mask_mul,disjoint_iff_inter_eq_empty.mp h,
      mask_empty,zero_apply]
  rw [WarmCut.trim_apply,q,map_zero,map_zero]

theorem mask_point_zero (S : Set G) {i : G} (h : i ∉ S) :
    mask S (point i) = 0 := by
  apply Subtype.ext
  funext j
  change mask S (point i) j = 0
  rw [SiteMask.mask_apply,SitePower.point,lp.single_apply]
  by_cases e : j = i
  · subst j
    simp [h]
  · simp [e]

theorem trim_point_zero (S : Set G) (X : Operator G) {i : G} (h : i ∉ S) :
    trim S X (point i) = 0 := by
  rw [WarmCut.trim_apply,mask_point_zero S h,map_zero,map_zero]

theorem polynomial_intertwine {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (X : E →L[ℂ] E) (Y : F →L[ℂ] F)
    (V : F →L[ℂ] E) (h : ∀ v, X (V v) = V (Y v)) (p : ℝ[X]) (v : F) :
    (aeval X p) (V v) = V ((aeval Y p) v) := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp only [sum_apply,smul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [SitePower.pow_intertwine X Y V h n v]
  exact (V.map_smul_of_tower (p.coeff n) _).symm

theorem polynomial_equal_on_zero {X Y : Operator G} {v : Space G}
    (hx : X v = 0) (hy : Y v = 0) (p : ℝ[X]) :
    (aeval X p) v = (aeval Y p) v := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp only [sum_apply,smul_apply]
  apply Finset.sum_congr rfl
  intro n _
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ X,pow_succ Y,mul_apply_eq_comp,mul_apply_eq_comp,hx,hy,map_zero,map_zero]

def diagonal (X : Operator G) (i : G) : ℂ := ⟪point i,X (point i)⟫_ℂ

def finiteDiagonal (X : Operator G) (S : Finset G) (p : ℝ[X]) : ℂ :=
  ∑ i : S, ⟪EuclideanSpace.basisFun S ℂ i,
    (aeval (compression X S) p) (EuclideanSpace.basisFun S ℂ i)⟫_ℂ

theorem diagonal_of_action (X Y : Operator G) (S : Finset G)
    (h : ∀ v, Y (lift S v) = lift S ((compression X S) v)) (p : ℝ[X]) :
    (∑ i ∈ S, diagonal (aeval Y p) i) = finiteDiagonal X S p := by
  rw [← Finset.sum_coe_sort]
  unfold finiteDiagonal
  apply Finset.sum_congr rfl
  intro i _
  unfold diagonal
  have e : lift S (EuclideanSpace.basisFun S ℂ i) = point (i:G) := embed_basis S i
  rw [← e]
  have h' := polynomial_intertwine Y (compression X S) (lift S) h p
    (EuclideanSpace.basisFun S ℂ i)
  calc
    _ = ⟪lift S (EuclideanSpace.basisFun S ℂ i),
        lift S ((aeval (compression X S) p) (EuclideanSpace.basisFun S ℂ i))⟫_ℂ :=
      congrArg (fun v => ⟪lift S (EuclideanSpace.basisFun S ℂ i),v⟫_ℂ) h'
    _ = _ := (embed S).inner_map_map _ _

theorem split_action_left (E U : Finset G) (h : E ⊆ U)
    (X : Operator G) (v : FiniteSpace E) :
    splitAt E (trim (U : Set G) X) (lift E v) =
      lift E ((compression X E) v) := by
  rw [split_trim_subset E U h,add_apply,trim_lift,trim_lift_disjoint E (U \ E),add_zero]
  exact Set.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hi).2 hj

theorem split_action_right (E U : Finset G) (h : E ⊆ U)
    (X : Operator G) (v : FiniteSpace (U \ E)) :
    splitAt E (trim (U : Set G) X) (lift (U \ E) v) =
      lift (U \ E) ((compression X (U \ E)) v) := by
  rw [split_trim_subset E U h,add_apply,trim_lift,trim_lift_disjoint (U \ E) E,zero_add]
  exact Set.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi

/-- The infinite trace weight of the polynomial difference reduces
exactly to the three finite coordinate diagonals. -/
theorem finite_diagonal_identity (E U : Finset G) (h : E ⊆ U)
    (X : Operator G) (p : ℝ[X]) {F : Operator G →L[ℂ] ℂ}
    (hF : Represents (aeval (splitAt E (trim (U : Set G) X)) p -
      aeval (trim (U : Set G) X) p) F) :
    F 1 = finiteDiagonal X E p + finiteDiagonal X (U \ E) p - finiteDiagonal X U p := by
  let A := splitAt E (trim (U : Set G) X)
  let B := trim (U : Set G) X
  have t := hF (latticeBasis G) 1 1
  simp only [latticeBasis_point,one_apply_eq_self,one_mul] at t
  rw [← t.tsum_eq,tsum_eq_sum (s := U) (fun i hi => ?_)]
  · simp only [sub_apply,inner_sub_right]
    change (∑ i ∈ U, (diagonal (aeval A p) i - diagonal (aeval B p) i)) = _
    rw [Finset.sum_sub_distrib]
    have eq : (∑ i ∈ U, diagonal (aeval A p) i) =
        (∑ i ∈ E, diagonal (aeval A p) i)+(∑ i ∈ U \ E, diagonal (aeval A p) i) := by
      rw [add_comm,Finset.sum_sdiff h]
    rw [eq,diagonal_of_action X A E (split_action_left E U h X),
      diagonal_of_action X A (U \ E) (split_action_right E U h X),
      diagonal_of_action X B U (trim_lift U X)]
  · have b : B (point i) = 0 := trim_point_zero (U : Set G) X hi
    have a : A (point i) = 0 := by
      dsimp [A]
      rw [split_trim_subset E U h,add_apply,trim_point_zero _ _ (fun e => hi (h e)),
        trim_point_zero _ _ (fun e => hi (Finset.mem_sdiff.mp e).1),zero_add]
    change ⟪point i,(aeval A p-aeval B p) (point i)⟫_ℂ = 0
    rw [sub_apply,polynomial_equal_on_zero a b p,sub_self,inner_zero_right]

#print axioms finite_diagonal_identity

end Lattice.WarmFinite
