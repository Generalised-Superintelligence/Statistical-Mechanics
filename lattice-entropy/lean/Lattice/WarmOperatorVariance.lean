module

public import Lattice.WarmOperator
public import Lattice.OuterVariance

@[expose] public section

noncomputable section
open Filter Topology ContinuousLinearMap InnerProductSpace Polynomial
open scoped Classical InnerProductSpace lp ComplexConjugate Lattice.WarmSeriesLimit Polynomial
open Lattice.Symbol (Occupation)
open Lattice.WarmCut
open Lattice.LatticeFourier (op)
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)
open Lattice.LayerTransfer (variance)

namespace Lattice.WarmOperatorVariance

def p : ℝ[X] := C (1/4) * (1-X^2)

theorem p_eval (s : ℝ) : p.eval (2*s-1) = variance s := by
  simp [p,LayerTransfer.variance]
  ring

private theorem aeval_p {G : Type*} (A : Operator G) :
    aeval A p = (1/4:ℝ) • (1-A^2) := by
  simp only [p,map_mul,map_sub,map_one,aeval_C,aeval_X,map_pow]
  exact (Algebra.smul_def (1/4:ℝ) (1-A^2)).symm

theorem difference_weight {G : Type*} (E : Finset G) (X : Operator G)
    (hx : ‖X‖ ≤ 1) : ∃ F : Operator G →L[ℂ] ℂ,
    Represents (aeval (splitAt E X) p-aeval X p) F := by
  let A := splitAt E X
  have hD := split_cost E X hx
  have hL : Cost (A*(A-X)) 1 (2*E.card) := Continuum.ProductCost.left hD (split_bound E X hx)
  have hR : Cost ((A-X)*X) 1 (2*E.card) := Continuum.ProductCost.right hD hx
  have hsum := Continuum.RankBound.add hL hR
  have eq : aeval A p-aeval X p = (-1/4:ℂ) • (A*(A-X)+(A-X)*X) := by
    rw [aeval_p,aeval_p]
    have h : (1/4:ℝ) • (1-A^2) - (1/4:ℝ) • (1-X^2) =
        (1/4:ℝ) • ((1-A^2)-(1-X^2)) := (smul_sub (1/4:ℝ) (1-A^2) (1-X^2)).symm
    rw [h]
    have hr := RCLike.real_smul_eq_coe_smul (K := ℂ) (1/4:ℝ) ((1-A^2)-(1-X^2))
    rw [hr]
    change (↑(1/4:ℝ):ℂ) • ((1-A^2)-(1-X^2)) = _
    have hc : (↑(1/4:ℝ):ℂ) = (1/4:ℂ) := by norm_num
    rw [hc]
    rw [show (1-A^2)-(1-X^2)=-(A*(A-X)+(A-X)*X) by
      simp only [pow_two,mul_sub,sub_mul]
      abel]
    rw [smul_neg]
    calc
      _ = (-(1/4:ℂ)) • (A*(A-X)+(A-X)*X) := (neg_smul _ _).symm
      _ = _ := by congr 1; ring
  obtain ⟨F,hF,_⟩ := WarmTrace.weight_of_cost (Continuum.RankBound.scale hsum (-1/4:ℂ))
  refine ⟨F,?_⟩
  change Represents (aeval A p-aeval X p) F
  rwa [eq]

theorem variance_cfc {G : Type*} (A : Operator G) (ha : IsSelfAdjoint A) :
    cfc variance ((2:ℝ)⁻¹ • (1+A)) = aeval A p := by
  let q : ℝ[X] := C (2⁻¹) * (1+X)
  have hq (x : ℝ) : q.eval x = (1+x)/2 := by simp [q,div_eq_inv_mul]
  have opq : aeval A q = ((2:ℝ)⁻¹) • (1+A) := by
    simp only [q,map_mul,map_add,map_one,aeval_C,aeval_X]
    exact (Algebra.smul_def (2:ℝ)⁻¹ (1+A)).symm
  have hc : Continuous variance := by unfold LayerTransfer.variance; fun_prop
  have hcomp := cfc_comp_polynomial q variance A hc.continuousOn ha
  have point : (fun x : ℝ => variance (q.eval x)) = p.eval := by
    funext x
    simp [hq,p,LayerTransfer.variance]
    ring
  rw [point,opq,cfc_polynomial _ _ ha] at hcomp
  exact hcomp.symm

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- The relative variance trace of the infinite cut exactly equals twice
the bulk-subtracted variance, for every occupation. -/
theorem variance_relative (ha : Occupation a) (E : Finset (d → ℤ)) :
    ∃ F : Operator (d → ℤ) →L[ℂ] ℂ,
      Represents (cfc variance (splitAt E (op ha))-cfc variance (op ha)) F ∧
      F 1 = ((2*Surface.excess a E:ℝ):ℂ) := by
  let X := center ha
  let U : ℕ → Finset (d → ℤ) := fun n => E ∪ InsertionLimit.exhaust (d → ℤ) n
  have hU : OuterTrace.Exhausts U := by
    intro i
    exact (InsertionLimit.exhaust_eventually i).mono (fun _ hi => Finset.mem_union_right E hi)
  have incl (n : ℕ) : E ⊆ U n := Finset.subset_union_left
  have hx : ‖X‖ ≤ 1 := center_contract ha
  obtain ⟨F,hF⟩ := difference_weight E X hx
  choose Fn hn using fun n => difference_weight E (trim (U n : Set (d → ℤ)) X) (trim_bound _ _ hx)
  have lim := WarmLink.polynomial_tendsto E X U hU hx (split_cost E X hx) p hF hn
  let q := fun n => SiteTrace.trace ha variance E +
    SiteTrace.trace ha variance (U n \ E)-SiteTrace.trace ha variance (U n)
  have eq (n : ℕ) : Fn n 1 = (q n : ℂ) := by
    have h := WarmFinite.trace_identity ha E (U n) (incl n) p (hn n)
    simpa only [p_eval,q] using h
  have limR : Tendsto q atTop (𝓝 (2*Surface.excess a E)) := by
    refine ((OuterVariance.variance_tendsto ha hU E).const_mul (2:ℝ)).congr' ?_
    exact Eventually.of_forall fun n => by dsimp [q]; ring
  have limC : Tendsto (fun n => Fn n 1) atTop (𝓝 ((2*Surface.excess a E:ℝ):ℂ)) := by
    rw [funext eq]
    exact (Complex.continuous_ofReal.tendsto _).comp limR
  refine ⟨F,?_,tendsto_nhds_unique lim limC⟩
  rw [← WarmOperator.uncenter_split ha E,← WarmOperator.uncenter ha,
      variance_cfc _ (split_selfAdjoint E (center_selfAdjoint ha)),
      variance_cfc _ (center_selfAdjoint ha)]
  exact hF

#print axioms variance_relative

end Lattice.WarmOperatorVariance
