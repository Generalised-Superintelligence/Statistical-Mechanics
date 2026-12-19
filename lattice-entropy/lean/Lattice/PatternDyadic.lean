module

public import Lattice.PatternAverage
public import Lattice.PatternMeasure
public import Lattice.PatternBill

/-!
# Area-normalized drift of a finite stencil under dilation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal
open Lattice.Pattern
open Lattice.PatternBill Lattice.PatternMeasure Lattice.Atoms
open Lattice.ConvexSample Lattice.Rescale Lattice.Sampling
open Continuum.Directions Continuum.SpectralBody
namespace Lattice.PatternDyadic

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {ν : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure ν]
  {M H L C R : ℝ} {B : Finset (d → ℤ)}

theorem pool_ratio (y : d → ℤ) (p : 0 < L) :
    (crossings (poolBox d L) y : ℝ) / ((poolBox d L).card:ℝ) ≤
      (Fintype.card d:ℝ)*‖vec y‖/L^(1/4:ℝ) := by
  have b := PatternCube.crossings_bound ⌊L^(1/4:ℝ)⌋₊ y
  have e : L^(1/4:ℝ) ≤ (⌊L^(1/4:ℝ)⌋₊:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have n : 0 < ((poolBox d L).card:ℝ) :=
    by exact_mod_cast (Finset.card_pos.mpr (pool_nonempty (d:=d) L))
  rw [div_le_iff₀ n]
  refine b.trans ?_
  rw [div_mul_eq_mul_div]
  unfold poolBox
  rw [mul_comm _ ((FejerSymbol.box d _).card:ℝ),← mul_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) e

omit [IsFiniteMeasure ν] in
theorem stretch_bound (op : IsOpen D) (bd : Bornology.IsBounded D)
    (model : Models (angular (region D)) ν M) (p : 0 < L) (y : d → ℤ) :
    stretchPenalty D (poolBox d L) L y ≤ 4*Fintype.card d*M*‖vec y‖^2/L^(1/4:ℝ) := by
  have n := model.nonneg
  have s := continuum_linear op bd model p y
  unfold stretchPenalty
  rw [mul_div_assoc, mul_assoc _ (areaInv d L)]
  calc
    _ ≤ 4 * ((crossings (poolBox d L) y:ℝ)/(poolBox d L).card) * (M*‖vec y‖) :=
      mul_le_mul_of_nonneg_left s (by positivity)
    _ ≤ 4 * ((Fintype.card d:ℝ)*‖vec y‖/L^(1/4:ℝ)) * (M*‖vec y‖) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pool_ratio y p) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem penalty_bound (c : 0 ≤ C) (p : 0 < L) (r : 1 ≤ R)
    (h : (d → ℤ) → (d → ℤ)) (b : ∀ a ∈ B, ‖vec (h a)‖ ≤ 2*R) :
    (∑ a ∈ B, ∑ x ∈ B, penalty C L (h x - h a)) ≤
      (B.card:ℝ)^2 * (25*C*R^2/L^(1/4:ℝ)) := by
  have w (x y : d → ℤ) : vec (x-y) = vec x - vec y := by
    simp [vec, map_sub]
  refine le_trans (b := ∑ _a ∈ B, ∑ _x ∈ B, 25*C*R^2/L^(1/4:ℝ)) ?_ ?_
  · apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro x hx
    have u := (norm_sub_le (vec (h x)) (vec (h a))).trans (add_le_add (b x hx) (b a ha))
    unfold penalty
    rw [w,show 25*C*R^2=C*(5*R)^2 by ring]
    gcongr
    linarith
  · simp only [Finset.sum_const,nsmul_eq_mul,sq,mul_assoc,le_refl]

theorem drift (op : IsOpen D) (bd : Bornology.IsBounded D)
    (model : Models (angular (region D)) ν M)
    (hH : ∀ l : ℝ, 1 ≤ l → ∀ θ ∈ unitCell, ∀ y,
      |crossingDefect (l • D) (sites bd l θ) (areaInv d l) y| ≤ H) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 1 ≤ R →
      ∀ B : Finset (d → ℤ), (∀ a ∈ B, ‖vec a‖ ≤ R) →
      ∀ V : ℝ, 0 ≤ V → ∀ q : Finset (d → ℤ) → ℝ, q ∅ = 0 →
      (∀ T, T ⊆ B → |q T| ≤ V) →
      |areaInv d (2*L)*ShiftTrace.mean (score q B id) (sites bd (2*L)) -
        areaInv d L*ShiftTrace.mean (score q B id) (sites bd L)| ≤
      U*V*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ) := by
  obtain ⟨C,c,u⟩ := PatternBill.uniform D op bd ν model hH
  have m := model.nonneg
  refine ⟨75*C+4*(Fintype.card d:ℝ)*M,by positivity,?_⟩
  intro L p R r B hb V v q hq cap
  have lp := zero_lt_one.trans_le p
  have rp := zero_lt_one.trans_le r
  have g : 1 ≤ 2*L := by linarith
  have gp := zero_lt_one.trans_le g
  have w : billControl bd (poolBox d (2*L)) C (2*L) := u (2*L) g
  have t := mean_score_stretch (h:=id) op bd hq v cap (pool_nonempty _) gp w
  have n1 := penalty_bound c gp r id
    (B:=B) (fun a ha => (hb a ha).trans (by linarith))
  have n2 := penalty_bound c gp r (stretched id)
    (B:=B) (fun a ha => by
      have d : vec (a+a) = vec a+vec a := by simp [vec]
      change ‖vec (a+a)‖ ≤ _
      rw [d,two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hb a ha) (hb a ha)))
  let z := ((B.card:ℝ)+1)^2
  have zz : 0 ≤ z := by unfold z; positivity
  have ub : (B.card:ℝ)^2 ≤ z := by unfold z; gcongr; linarith
  have ub' : (B.card:ℝ) ≤ z := by unfold z; nlinarith [Nat.cast_nonneg (α:=ℝ) B.card]
  have n3 : (∑ a ∈ B, stretchPenalty D (poolBox d (2*L)) (2*L) (id a)) ≤
      z * (4*(Fintype.card d:ℝ)*M*R^2/(2*L)^(1/4:ℝ)) := by
    refine le_trans (b:=∑ _a ∈ B, 4*(Fintype.card d:ℝ)*M*R^2/(2*L)^(1/4:ℝ)) ?_ ?_
    · refine Finset.sum_le_sum fun a ha => (stretch_bound op bd model gp a).trans ?_
      have := hb a ha
      gcongr
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ub' (by positivity)
  have ub1 := mul_le_mul_of_nonneg_right ub
    (by positivity : 0 ≤ 25*C*R^2/(2*L)^(1/4:ℝ))
  have h₁ := add_le_add (n2.trans ub1)
    (mul_le_mul_of_nonneg_left (n1.trans ub1) (by norm_num : (0:ℝ) ≤ 2))
  have h₂ := t.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ n3) (by positivity))
  have e : areaInv d (2*L) * ShiftTrace.mean (score q B (stretched id)) (sites bd (2*L)) =
      2 * (areaInv d L * ShiftTrace.mean (score q B id) (sites bd L)) := by
    rw [show stretched (id : (d → ℤ) → (d → ℤ)) = fun i => i+i by rfl,
      PatternAverage.mean_dyadic op bd lp q hq B]
    unfold areaInv
    rw [mul_pow]
    field_simp
  rw [e, mul_assoc 2 (areaInv d (2*L)),← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₂
  have low : L^(1/4:ℝ) ≤ (2*L)^(1/4:ℝ) :=
    Real.rpow_le_rpow lp.le (by linarith) (by norm_num)
  refine le_trans (b:=(75*C+4*(Fintype.card d:ℝ)*M)*V*z*R^2/(2*L)^(1/4:ℝ)) ?_
    (div_le_div_of_nonneg_left (by positivity) (by positivity) low)
  rw [abs_sub_comm]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp
  exact h₂.trans_eq (by ring)

#print axioms drift

end Lattice.PatternDyadic
