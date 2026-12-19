module

public import Lattice.ColdBasisBounds
public import Lattice.ColdTransferTrace

/-! Transfer from higher cumulants to arbitrary polynomial tests. -/

@[expose] public section
noncomputable section
open scoped Classical Polynomial
open Set Filter Topology Polynomial
open Continuum.CutTrace (Represents)
open Lattice.ColdPolynomial Lattice.ColdTransfer
namespace Lattice.ColdBasis

universe u
variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Set (UnitAddTorus d)}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (op : IsOpen D) (bnd : Bornology.IsBounded D) (m : MeasurableSet S)
  (G : ℝ → (ℝ → ℝ) → ℝ)

include op

theorem eventually_polynomial_add (h : RankControl H bnd m G)
    (p q : ℝ[X]) (hp : p.eval 0=0) (hq : q.eval 0=0) :
    ∀ᶠ L in atTop, delta bnd m G (p+q).eval L = delta bnd m G p.eval L+delta bnd m G q.eval L := by
  filter_upwards [comparison_representation bnd m G h,eventually_gt_atTop (0:ℝ)] with L hL hpos
  obtain ⟨B,hB⟩ := hL
  rw [show (p+q).eval = fun t => p.eval t+q.eval t by funext t; exact eval_add]
  exact delta_add op bnd m G hpos hB (polynomial_profile p hp) (polynomial_profile q hq)

theorem eventually_polynomial_mul (h : RankControl H bnd m G)
    (p : ℝ[X]) (hp : p.eval 0=0) (c : ℝ) :
    ∀ᶠ L in atTop, delta bnd m G (c • p).eval L = c*delta bnd m G p.eval L := by
  filter_upwards [comparison_representation bnd m G h,eventually_gt_atTop (0:ℝ)] with L hL hpos
  obtain ⟨B,hB⟩ := hL
  rw [show (c • p).eval = fun t => c*p.eval t by funext t; exact eval_smul c p t]
  exact delta_mul op bnd m G hpos hB (polynomial_profile p hp) c

def higherTests : Set ℝ[X] := Set.range (fun n : ℕ => cumulant (Finset.univ : Finset (Fin (n+3))))

theorem higher_span_limit (h : RankControl H bnd m G)
    (hgen : ∀ n : ℕ, Tendsto (fun L : ℝ =>
      delta bnd m G (cumulant (Finset.univ : Finset (Fin (n+3)))).eval L) atTop (𝓝 0))
    {p : ℝ[X]} (hp : p ∈ Submodule.span ℝ higherTests) :
    p.eval 0 = 0 ∧ Tendsto (fun L : ℝ => delta bnd m G p.eval L) atTop (𝓝 0) := by
  refine Submodule.span_induction (p := fun p _ => p.eval 0=0 ∧
    Tendsto (fun L : ℝ => delta bnd m G p.eval L) atTop (𝓝 0)) ?_ ?_ ?_ ?_ hp
  · rintro r ⟨n,rfl⟩
    refine ⟨?_,hgen n⟩
    dsimp only
    rw [show cumulant (Finset.univ : Finset (Fin (n+3))) = bern (n+2) from bern_univ (n+2)]
    exact (bern_endpoints (n+1)).1
  · refine ⟨eval_zero,?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [comparison_representation bnd m G h] with L hL
    obtain ⟨B,hB⟩ := hL
    rw [show (0 : ℝ[X]).eval = fun _ => 0 by funext t; exact eval_zero]
    exact (delta_zero bnd m G hB).symm
  · intro x y hx hy hx' hy'
    refine ⟨by rw [eval_add,hx'.1,hy'.1,add_zero],?_⟩
    have l := hx'.2.add hy'.2
    rw [add_zero] at l
    exact l.congr' ((eventually_polynomial_add op bnd m G h x y hx'.1 hy'.1).mono fun L hL => hL.symm)
  · intro c x hx hx'
    refine ⟨by rw [eval_smul,hx'.1,smul_zero],?_⟩
    have l := hx'.2.const_mul c
    rw [mul_zero] at l
    exact l.congr' ((eventually_polynomial_mul op bnd m G h x hx'.1 c).mono fun L hL => hL.symm)

omit op in
theorem variancePolynomial_eval : variancePolynomial.eval = LayerTransfer.variance := by
  funext t
  simp [variancePolynomial,LayerTransfer.variance]

/-- Subtract the unique variance coefficient before taking the large-window
limit. The remaining polynomial is a linear combination of higher cumulants. -/
theorem polynomial_reduced_limit (h : RankControl H bnd m G)
    (hgen : ∀ n : ℕ, Tendsto (fun L : ℝ =>
      delta bnd m G (cumulant (Finset.univ : Finset (Fin (n+3)))).eval L) atTop (𝓝 0))
    (p : ℝ[X]) (hp0 : p.eval 0=0) (hp1 : p.eval 1=0) :
    Tendsto (fun L : ℝ => delta bnd m G p.eval L - mass p * delta bnd m G LayerTransfer.variance L)
      atTop (𝓝 0) := by
  let v := variancePolynomial
  let c := mass p
  let r := p+(-c) • v
  have rv : r=p-C c*(X*(1-X)) := by
    dsimp only [r,v,variancePolynomial]
    rw [neg_smul,smul_eq_C_mul]
    ring
  have hr : r ∈ Submodule.span ℝ higherTests := by rw [rv]; exact higher_span p hp0 hp1
  have hv : v.eval 0 = 0 := by simp [v,variancePolynomial]
  have hcv : ((-c) • v).eval 0 = 0 := by rw [eval_smul,hv,smul_zero]
  refine (higher_span_limit op bnd m G h hgen hr).2.congr' ?_
  filter_upwards [eventually_polynomial_add op bnd m G h p ((-c) • v) hp0 hcv,
    eventually_polynomial_mul op bnd m G h v hv (-c)] with L hL hL'
  change delta bnd m G (p+(-c) • v).eval L = delta bnd m G p.eval L - c*delta bnd m G LayerTransfer.variance L
  rw [hL,hL']
  change delta bnd m G p.eval L + (-c)*delta bnd m G variancePolynomial.eval L = _
  rw [variancePolynomial_eval]
  ring

end Lattice.ColdBasis
