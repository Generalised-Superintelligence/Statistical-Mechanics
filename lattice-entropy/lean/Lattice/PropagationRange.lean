module

public import Lattice.Propagation
public import Lattice.FlowMarker
public import Lattice.FiniteToll

/-!
# Commutator cost through a boundary observation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.LatticeFourier
open Lattice.CropBox (Grid)
open Lattice.RationalDegree (Band)
open Lattice.Propagation
open Lattice.FlowMarker (sign apply_sign)
open Continuum.PhaseDefect (comm)
open Continuum.RankBound (Cost)
namespace Lattice.PropagationRange

variable {d : Type*} {S E : Finset (Grid d)} {n : ℕ}
    {P A Q : Space d →L[ℂ] Space d} {q B : ℝ}

/-- On the complement of E, the sign of S is constant on the entire
propagation neighborhood. -/
def Covers (S E : Finset (Grid d)) (n : ℕ) : Prop :=
  ∀ i ∉ E, ∀ j, Near n i j → (j ∈ S ↔ i ∈ S)

theorem observe (inj : Function.Injective Q)
    (support : ∀ x, ∀ i ∉ E, Q (A x) i = 0)
    (hB : 0 < B) (bound : ‖A‖ ≤ B) : Cost A q ((E.card:ℝ)*B^q) := by
  let V := LinearMap.range A.toLinearMap
  let F : V →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun v i => Q v.1 i.1
      map_add' := by
        intro x y
        funext i
        simp only [Submodule.coe_add,map_add,lp.coeFn_add,Pi.add_apply]
      map_smul' := by
        intro c x
        funext i
        simp only [Submodule.coe_smul_of_tower,map_smul,lp.coeFn_smul,Pi.smul_apply,
          RingHom.id_apply] }
  have j : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro u hu
    have ex : ∃ x, A x = u.1 := u.2
    obtain ⟨x,hx⟩ := ex
    apply Subtype.ext
    apply inj
    rw [Submodule.coe_zero,map_zero]
    apply Subtype.ext
    funext i
    by_cases h : i ∈ E
    · exact congrFun hu ⟨i,h⟩
    · rw [← hx]
      exact support x i h
  let : FiniteDimensional ℂ V := FiniteDimensional.of_injective F j
  have r := LinearMap.finrank_le_finrank_of_injective j
  rw [Module.finrank_pi,Fintype.card_coe] at r
  exact FiniteToll.observed (V:=V) (fun u => ⟨u,rfl⟩) inferInstance r hB bound

theorem outside (h : Covers S E n) (a : Local A n) (x : Space d) {i : Grid d} (hi : i ∉ E) :
    A (sign S x) i = sign S (A x) i := by
  rw [apply_sign]
  split
  next g =>
    exact a _ _ i fun j hj => by rw [apply_sign,ite_eq_left ((h i hi j hj).mpr g)]
  next g =>
    rw [← Pi.neg_apply,← lp.coeFn_neg,← map_neg]
    exact a _ _ i fun j hj => by rw [apply_sign,ite_eq_right (mt (h i hi j hj).mp g)];rfl

theorem support (h : Covers S E n) (a : Local A n) (b : Local Q n)
    (e : Q ∘L P = A) (x : Space d) (i : Grid d) (hi : i ∉ E) :
    Q (comm (sign S) P x) i = 0 := by
  have eq (u : Space d) : Q (P u) = A u := DFunLike.congr_fun e u
  rw [Continuum.PhaseDefect.comm,sub_apply,comp_apply,comp_apply,map_sub,lp.coeFn_sub,
    Pi.sub_apply,outside h b _ hi,eq,eq,outside h a _ hi,sub_self]

theorem sign_bound (S : Finset (Grid d)) : ‖sign S‖ ≤ 2 := by
  unfold FlowMarker.sign
  exact (norm_sub_le ..).trans ((add_le_add (SiteMask.norm_mask_le _) (SiteMask.norm_mask_le _)).trans_eq
    (by norm_num))

theorem comm_bound (S : Finset (Grid d)) (p : ‖P‖ ≤ 1) : ‖comm (sign S) P‖ ≤ 4 := by
  unfold Continuum.PhaseDefect.comm
  have a := (sign S).opNorm_comp_le P
  have b := P.opNorm_comp_le (sign S)
  refine (norm_sub_le ..).trans ((add_le_add a b).trans ?_)
  nlinarith [mul_le_mul (sign_bound S) p (norm_nonneg P) (by norm_num)]

theorem quotient (h : Covers S E n) (a : Local A n) (b : Local Q n)
    (inj : Function.Injective Q) (e : Q ∘L P = A) (p : ‖P‖ ≤ 1) :
    Cost (comm (sign S) P) q ((E.card:ℝ)*4^q) :=
  observe inj (support h a b e) (by norm_num) (comm_bound S p)

#print axioms quotient

open Lattice.RationalDegree Lattice.RationalGate

variable [Fintype d]

theorem approximate {a : UnitAddTorus d → ℝ} {k : ℕ}
    (ha : Occupation (fun t => approx k (a t)))
    (b : Narrow (fun t => (a t:ℂ)) n) (c : Covers S E (n * radius k)) :
    Cost (comm (sign S) (op ha)) q ((E.card:ℝ)*4^q) := by
  obtain ⟨A,u,an⟩ := band b (degree k).1
  obtain ⟨Q,v,bn⟩ := band b (degree k).2
  have j := Propagation.injective v (fun t => by exact_mod_cast (bottom_pos k (a t)).ne')
  refine quotient c an bn j ?_ (op_norm ha)
  apply Propagation.unique _ u
  have e := acts_mul v (op_acts ha)
  simpa only [← Complex.ofReal_mul,fraction] using e

#print axioms approximate

end Lattice.PropagationRange
