module

public import Lattice.RowTurns
public import Lattice.LayerExit
public import Lattice.BadUniversal

/-!
# Uniform excess at every nonzero horizontal displacement
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ENNReal
open Lattice.Atoms (region vec)
open Lattice.Crystal (crossings latticeCast)
open Lattice.ConvexSample (sites)
open Lattice.BadAlternation (Z X)
open Lattice.RowTurns (Frequent site)
open Lattice.Rescale (areaInv)
open Lattice.RootLayer (Layer)
open Lattice.LayerPair (rate)
open Lattice.LayerExit (Joint)
open Lattice.CoolCriterion (exits)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Continuum.Directions (width)
namespace Lattice.RowRate

variable {D : Set X} {bd : Bornology.IsBounded D} {M : ℕ → ℕ}
  {S : Finset (Patch (region D))} {A : Partition S}
  {f : RootNormal.Field D} {σ : Measure (Layer (Fin 2))}

def Spaced (bd : Bornology.IsBounded D) (M : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ j in atTop, Frequent (sites bd (M j) 0) (M j) k

theorem select {N : ℕ → ℕ} (u : RowTurns.Scales bd N M) {φ : ℕ → ℕ}
    (t : Tendsto φ atTop atTop) : Spaced bd (M ∘ φ) := by
  intro k p
  filter_upwards [t.eventually (eventually_ge_atTop k)] with j h
  exact u.turns _ k p (h.trans (Nat.le_succ _))

variable (u : Spaced bd M) (p : ∀ i, 0 < M i)
    (r : Joint bd A (fun i => (M i:ℝ)) (fun _ => 0) f σ)

include u p r

/-- The projected width cancels because it is homogeneous of degree one. -/
theorem recurrence (k : ℕ) (pk : 0 < k) :
    1/5 + rate f σ (site (2*k)) ≤ 2 * rate f σ (site k) := by
  have t := ((r.pairs (site k)).const_mul 2).sub (r.pairs (site (2*k)))
  have h : (1:ℝ)/5 ≤
      2 * (width ((2:ℝ≥0∞)⁻¹ • area A) (vec (site k)) + rate f σ (site k)) -
      (width ((2:ℝ≥0∞)⁻¹ • area A) (vec (site (2*k))) + rate f σ (site (2*k))) := by
    apply ge_of_tendsto t
    filter_upwards [u k pk] with j q
    let B := sites bd (M j) 0
    have b : (M j:ℝ) + 5 * (crossings B (site (2*k)):ℝ) ≤
        10 * (crossings B (site k):ℝ) := by exact_mod_cast q
    have z : (0:ℝ) < M j := by exact_mod_cast p j
    have eq : areaInv (Fin 2) (M j) * (M j:ℝ) = 1 := by
      simp only [areaInv,Fintype.card_fin]
      field_simp
    have y := mul_le_mul_of_nonneg_left b (show 0 ≤ areaInv (Fin 2) (M j) by
      unfold areaInv; positivity)
    change _ ≤ 2 * (areaInv (Fin 2) (M j) * (crossings B (site k):ℝ)) -
      areaInv (Fin 2) (M j) * (crossings B (site (2*k)):ℝ)
    linarith only [y,eq]
  have double : site (2*k) = (2:ℕ) • site k := by rw [RowTurns.site_double,two_smul]
  have z : width ((2:ℝ≥0∞)⁻¹ • area A) (vec (site (2*k))) =
      2 * width ((2:ℝ≥0∞)⁻¹ • area A) (vec (site k)) := by
    rw [double,TubeCounting.direction_scale,Continuum.Directions.scale _ _ (Nat.cast_nonneg _)]
    norm_num
  linarith

/-- Reversals at all dyadic multiples recover the full density. -/
theorem lower (k : ℕ) (pk : 0 < k) : 1/5 ≤ rate f σ (site k) := by
  let _ := r.finite
  have b (n : ℕ) : ∀ j : ℕ, 0 < j → (1-(1/2:ℝ)^n)/5 ≤ rate f σ (site j) := by
    induction n with
    | zero =>
      intro j _
      simpa using (LayerPair.bound f σ (site j)).1
    | succ n ih =>
      intro j hj
      rw [pow_succ]
      linarith [ih (2*j) (by omega),recurrence u p r j hj]
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_sub 1).div_const 5
  rw [sub_zero] at t
  exact le_of_tendsto t (Eventually.of_forall fun n => b n k pk)

def horizontal (h : Z) : Prop := h 1 = 0 ∧ h 0 ≠ 0

theorem both (h : Z) (x : horizontal h) : 1/5 ≤ rate f σ h := by
  let _ := r.finite
  obtain ⟨y,z⟩ := x
  rcases lt_or_gt_of_ne z with a|a
  · have e : h = -site (-h 0).toNat := by
      funext i
      fin_cases i <;> simp [site,y]; omega
    rw [e,LayerPair.symmetric r.stationary]
    exact lower u p r _ (by omega)
  have e : h = site (h 0).toNat := by
    funext i
    fin_cases i <;> simp [site,y]; omega
  rw [e]
  exact lower u p r _ (by omega)

#print axioms both

end Lattice.RowRate
