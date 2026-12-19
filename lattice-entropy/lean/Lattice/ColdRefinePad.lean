module

public import Lattice.ColdRefineTrace
public import Lattice.ColdPad
public import Lattice.ColdFrameWave
public import Lattice.SiteTraceMatrix

/-!
# Weighted entries of the padded frame
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace Classical ComplexOrder MatrixOrder
open Lattice.Crystal Lattice.Symbol Lattice.LatticeFourier
namespace Lattice.ColdRefine

variable {d : Type*} [Fintype d] {r : ℝ}

def location (t : d → ℝ) (i : d → ℤ) := latticeCast i+t

def weight (b : d → ℝ) (p : 0 < r) (a : UnitAddTorus d → ℝ) (k : UnitAddTorus d) : ℝ :=
  (ColdCutoff.cutoff b p (Wrapped.lift b k))^2 * a k

theorem phase_add (x y k : EuclideanSpace ℝ d) :
    ColdCutoff.phase (x+y) k = ColdCutoff.phase x k * ColdCutoff.phase y k := by
  unfold ColdCutoff.phase
  rw [← Complex.exp_add,inner_add_right]
  congr 1
  push_cast
  ring

theorem phase_sub (x y k : EuclideanSpace ℝ d) :
    conj (ColdCutoff.phase x k) * ColdCutoff.phase y k = ColdCutoff.phase (y-x) k := by
  unfold ColdCutoff.phase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
    inner_sub_right]
  congr 1
  push_cast
  ring

theorem character_lift (b : d → ℝ) (i : d → ℤ) (k : UnitAddTorus d) :
    mFourier (-i) k = ColdCutoff.phase (Atoms.vec i) (WithLp.toLp 2 (Wrapped.lift b k)) := by
  have h := ColdCutoff.character (-i) (Wrapped.lift b k)
  rw [ColdFrame.wrap_lift,ColdFrame.vec_neg,neg_neg] at h
  exact h

theorem row_phase (b : d → ℝ) (p : 0 < r) (t : d → ℝ) (i : d → ℤ) :
    ColdPad.row b p t i =ᵐ[volume] fun k => (ColdCutoff.cutoff b p (Wrapped.lift b k) : ℂ) *
      ColdCutoff.phase (WithLp.toLp 2 (location t i)) (WithLp.toLp 2 (Wrapped.lift b k)) := by
  refine (ColdPad.row_ae b p t i).trans ?_
  exact ae_of_all _ fun k => by
    simp only [ColdPad.amp,ColdCutoff.lifted,character_lift b i k,location,
      WithLp.toLp_add,phase_add,Atoms.vec]
    ring

theorem weighted_inner (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (t u : d → ℝ) (i j : d → ℤ) :
    ⟪ColdPad.row b p t i, multiplier ha (ColdPad.row b p u j)⟫_ℂ =
      ∫ k, (weight b p a k : ℂ) *
        ColdCutoff.phase (WithLp.toLp 2 (location u j-location t i))
          (WithLp.toLp 2 (Wrapped.lift b k)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [row_phase b p t i,row_phase b p u j,multiplier_acts ha (ColdPad.row b p u j)]
    with k hi hj hm
  rw [hi,hm,hj,RCLike.inner_apply,map_mul,Complex.conj_ofReal,weight,Complex.ofReal_mul,
    Complex.ofReal_pow,WithLp.toLp_sub,← phase_sub]
  ring

theorem padded_entry (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (t : d → ℝ) (i j : d → ℤ) :
    ⟪ColdPad.row b p t i, multiplier ha (ColdPad.row b p t j)⟫_ℂ =
      coeff (weight b p a) (j-i) := by
  rw [weighted_inner,coeff,mFourierCoeff]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  have h : location t j-location t i = latticeCast (j-i) := by
    rw [location,location,map_sub]; abel
  dsimp only
  rw [h,character_lift b (j-i) k]
  change _ = _ * _
  exact mul_comm _ _

theorem frame_eq (b : d → ℝ) (p : 0 < r) (A : Finset (d → ℤ)) (t : d → ℝ) :
    ColdFrame.frame (fun i : A => ColdPad.row b p t i.val) = ColdPad.frame b p A t := by
  rw [ColdFrame.frame,ColdPad.frame,Finset.sum_coe_sort A
    (fun i => rankOne ℂ (ColdPad.row b p t i) (ColdPad.row b p t i))]

theorem padded_matrix (b : d → ℝ) (p : 0 < r) {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (A : Finset (d → ℤ)) (t : d → ℝ) :
    matrix (fun i : A => ColdPad.row b p t i.val) (multiplier ha) =
      compression (coeff (weight b p a)) A := by
  ext i j
  exact padded_entry b p ha t i.val j.val

theorem padded_prod {q : Type*} (b : d → ℝ) (p : 0 < r) (a : q → UnitAddTorus d → ℝ)
    (ha : ∀ k, Occupation (a k)) (A : Finset (d → ℤ)) (t : d → ℝ)
    (as : List q) (h : as ≠ []) :
    HasSum (fun i => ⟪basis d i,
      ((as.map fun k => multiplier (ha k) * ColdPad.frame b p A t).prod) (basis d i)⟫_ℂ)
      (Matrix.trace ((as.map fun k => compression (coeff (weight b p (a k))) A).prod)) := by
  have e := mixed_trace_of_ne_nil (basis d) (fun i : A => ColdPad.row b p t i.val)
    (as.map fun k => multiplier (ha k)) (by simpa using h)
  simpa only [operatorProd,matrixProd,List.map_map,Function.comp_def,frame_eq,padded_matrix] using e

variable {Γ : Set (d → ℝ)} {b : d → ℝ}

theorem weight_sea (p : 0 < r) (inside : Momentum.Interior b Γ r) :
    weight b p (filled (Wrapped.block b Γ)) = filled (Wrapped.block b Γ) := by
  funext t
  by_cases h : t ∈ Wrapped.block b Γ
  · have e : Wrapped.lift b t ∈ Γ := h
    simp [weight,filled,h,ColdCutoff.cutoff_one p inside e]
  · simp [weight,filled,h]

theorem sea_power (p : 0 < r) (inside : Momentum.Interior b Γ r) (m : MeasurableSet Γ)
    (A : Finset (d → ℤ)) (t : d → ℝ) (k : ℕ) (hk : 0 < k) :
    HasSum (fun i => ⟪basis d i,((multiplier (sea (Wrapped.measurable b m)) *
      ColdPad.frame b p A t)^k) (basis d i)⟫_ℂ)
      (Matrix.trace ((compression (coeff (filled (Wrapped.block b Γ))) A)^k)) := by
  have h := power_trace (basis d) (fun i : A => ColdPad.row b p t i.val)
    (multiplier (sea (Wrapped.measurable b m))) k hk
  rw [frame_eq,padded_matrix,weight_sea p inside] at h
  exact h

theorem sea_power_real (p : 0 < r) (inside : Momentum.Interior b Γ r) (m : MeasurableSet Γ)
    (A : Finset (d → ℤ)) (t : d → ℝ) (k : ℕ) (hk : 0 < k) :
    SiteTrace.trace (sea (Wrapped.measurable b m)) (fun x => x^k) A =
      (∑' i, ⟪basis d i,((multiplier (sea (Wrapped.measurable b m)) *
        ColdPad.frame b p A t)^k) (basis d i)⟫_ℂ).re := by
  rw [(sea_power p inside m A t k hk).tsum_eq,SiteTrace.trace_pow]

end Lattice.ColdRefine
#print axioms Lattice.ColdRefine.padded_prod
#print axioms Lattice.ColdRefine.sea_power_real
