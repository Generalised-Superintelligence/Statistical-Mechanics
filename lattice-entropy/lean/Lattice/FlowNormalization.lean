module

public import Lattice.FlowBudget

/-!
# Normalizing the rank estimate before applying trace reduction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.LogResolvent (ell)
open Continuum.CutTrace (Represents)
open Continuum.PencilBound (Effect)
open Continuum.LogPotential (potential)
open Continuum.SquareFTC (unit)
open Lattice.Symbol
open Lattice.FlowHessian Lattice.CropBox Lattice.FlowVariance
open Continuum.SquareAverage (avg)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (model attenuation)
open Continuum.MixedReduction (Controls Conclusion)
open Lattice.FlowSpatial (cut)
open Lattice.FlowResponse (interaction Flat)
open Continuum.RankBound (Cost)
open Continuum.MixedReduction (Criterion)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.FlowMixed (toll)
open Continuum.VarianceResolvent (variance)
namespace Lattice.FlowNormalization

universe v
variable {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ}
    {X Y Z S : Finset (Grid d)} {q r c W B k m A : ℝ}

def allowance (q : ℝ) : ℝ := (2*(2:ℝ)^q)*(1+(2+q⁻¹))

theorem log_lower (p : 1 ≤ r) : 1 ≤ Real.log (2+r) :=
  (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans (by linarith))

theorem allowance_pos (h : 0 < q) : 0 ≤ allowance q := by
  unfold allowance
  positivity

theorem budget (ha : Occupation a) (p : q ∈ Ioo (0:ℝ) 1) (u : 1 ≤ r)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (sx : X ⊆ S) (sy : Disjoint Y S) (rank : toll ha S q B) (b : |c| * B ≤ 1) :
    |c| * (2*(2^q*B)) + |c*mixed (Surface.excess a) X Y Z| * (2+q⁻¹) ≤
      allowance q*Real.log (2+r) := by
  have h := FlowBudget.amplitude (c:=c) ha p xy xz yz sx sy rank
  have u' : |c| * (2*(2^q*B)) ≤ 2*(2:ℝ)^q := by
    rw [show |c| * (2*(2^q*B)) = (2*(2:ℝ)^q)*(|c| * B) by ring]
    exact mul_le_of_le_one_right (by positivity) b
  have x : 0 < q := p.1
  calc
    _ ≤ 2*(2:ℝ)^q + 2*(2:ℝ)^q * (2+q⁻¹) :=
      add_le_add u' (mul_le_mul_of_nonneg_right (h.trans u') (by positivity))
    _ = allowance q := by unfold allowance; ring
    _ ≤ _ := le_mul_of_one_le_right (allowance_pos x) (log_lower u)

theorem shrink (ha : Occupation a) (w : 1 ≤ W) (flat : Flat ha X Y Z c r k m A) :
    Flat ha X Y Z (c/W) r k m A := by
  intro z hz s hs t ht
  refine le_trans ?_ (flat z hz s hs t ht)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (zero_le_one.trans w)]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) w) (norm_nonneg _)

theorem undo {E σ K : ℝ} (u : 1 ≤ r) (w : 1 ≤ W)
    (v : |c/(W*r^σ)*E| ≤ K*r^(-(σ+σ))) :
    |c*E| ≤ W*K/r^σ := by
  have rp := zero_lt_one.trans_le u
  have wp := zero_lt_one.trans_le w
  rw [div_mul_eq_mul_div,abs_div,abs_of_pos (by positivity : 0 < W*r^σ),
    div_le_iff₀ (by positivity : 0 < W*r^σ)] at v
  refine v.trans_eq ?_
  rw [Real.rpow_neg rp.le,Real.rpow_add rp]
  field_simp

/-- A tiny loss in the exponent of the rank bound is harmless. The
allowed loss is selected before the multiplicative constant is known. -/
theorem transfer {α : ℝ} (hα : 0 < α) (hk : 0 < k) (hm : 0 ≤ m) (ha : 0 ≤ A) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧
      ∀ {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ} (occ : Occupation a)
      {X Y Z S : Finset (Grid d)} {r c W B : ℝ}, 1 ≤ r → 1 ≤ W →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → X ⊆ S → Disjoint Y S →
      toll occ S q B → |c| * B ≤ W*r^σ → Flat occ X Y Z c r k m A →
      |c*mixed (fun U => SiteTrace.excess occ (entropy α) U -
        weight α*Surface.excess a U) X Y Z| ≤ W*K/r^σ := by
  obtain ⟨q,hq,h⟩ := Continuum.MixedReduction.exists_criterion.{v} hα
  obtain ⟨η,K,V,hη,hK,_,crit⟩ := h k (m+2) A (allowance q) hk (by positivity)
    ha (allowance_pos hq.1)
  let σ := η/2
  have hσ : 0 < σ := half_pos hη
  refine ⟨q,hq,σ,K,hσ,hK,?_⟩
  intro d hd a occ X Y Z S r c W B hr hw xy xz yz sx sy rank cost flat
  have w : 1 ≤ W*r^σ := one_le_mul_of_one_le_of_one_le hw (Real.one_le_rpow hr hσ.le)
  have b : |c/(W*r^σ)| * B ≤ 1 := by
    rw [abs_div,abs_of_nonneg (zero_le_one.trans w),div_mul_eq_mul_div]
    exact (div_le_one (zero_lt_one.trans_le w)).mpr cost
  apply undo hr hw
  rw [show σ+σ=η from add_halves _]
  exact FlowMixed.mixed_residue crit occ xy xz yz sx sy hr ha rank
    (budget occ hq hr xy xz yz sx sy rank b) (shrink occ w flat)

#print axioms transfer

end Lattice.FlowNormalization
