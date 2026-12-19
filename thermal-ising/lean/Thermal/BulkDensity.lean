module

public import Thermal.DefectBound

/-!
# Passing the coded bound to infinite volume

The measured centers are a translated inner square. The full interaction
leak at the boundary is subextensive, even though its first spatial
moment diverges. No periodicity of the Gibbs law is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open Thermal.Specification Thermal.SquareSignal Thermal.Pure Thermal.Periodic
open Thermal.Patterns Thermal.BlockSupport Thermal.WindowTest Thermal.DefectBound
open Thermal.ExchangeError Thermal.CodedPressure

namespace Thermal.BulkDensity

def side (L m : ℕ) := L + 2*m

def inner (L m : ℕ) : Finset Plane :=
  (ExchangeBox.cube 2 L).image (fun i => i + fun _ => (m:ℤ))

def volume (L : ℕ) := (Fintype.card (Grid.Box 2 L) : ℝ)

theorem vol (L : ℕ) : volume L = (L:ℝ)^2 := Grid.count L

theorem outer_size (L : ℕ) : ((ExchangeBox.cube 2 L).card : ℝ) = volume L := by
  simpa [volume] using congrArg (fun n : ℕ => (n:ℝ))
    (Fintype.card_congr (ExchangeBox.index 2 L).symm)

theorem inner_size (L m : ℕ) : ((inner L m).card : ℝ) = volume L := by
  rw [inner,card_image_of_injective _ (add_left_injective _),outer_size]

theorem cover (S : Finset Plane) :
    ∃ m, ∀ L, Covers (ExchangeBox.cube 2 (side L m)) (inner L m) S := by
  let m := S.sup Grid.width
  refine ⟨m,fun L i hi a ha => ?_⟩
  have t (j : Fin 2) : (a j).natAbs ≤ m :=
    (le_sup (f := fun j => (a j).natAbs) (mem_univ j)).trans
      (le_sup (f := Grid.width) ha)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hz
  let r (j : Fin 2) := a j + ((u j).val : ℤ) + m
  have e (j : Fin 2) : 0 ≤ r j ∧ (r j).toNat < side L m := by
    have := t j
    have v := (u j).isLt
    unfold side r
    omega
  refine mem_image.mpr ⟨fun j => ⟨_,(e j).2⟩,mem_univ _,?_⟩
  funext j
  change ((r j).toNat : ℤ) = a j + ((u j).val + (m:ℤ))
  rw [Int.toNat_of_nonneg (e j).1]
  exact add_assoc ..

theorem fraction (m : ℕ) :
    Tendsto (fun L => volume L / volume (side L m)) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := ((2*m : ℕ) : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at a
  have b := (a.inv₀ one_ne_zero).pow 2
  rw [inv_one,one_pow] at b
  refine b.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L h
  simp only [vol,side,Nat.cast_add,← div_pow]
  have v : (L:ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

theorem limit (J K β κ u : ℝ) :
    Tendsto (fun L => budget J K β κ u (ExchangeBox.cube 2 L) / volume L)
      atTop (𝓝 (4 * |K-J| + rate β (κ-u))) := by
  have a (R : ℝ) : Tendsto (fun L => leak (dipolar R) (ExchangeBox.cube 2 L) /
      volume L) atTop (𝓝 0) :=
    ExchangeBox.leak_limit (s := 3) (by norm_num : ((2:ℕ):ℝ)<3) R
  have b := (((((a J).add (a K)).const_mul 3).add
    (tendsto_const_nhds (x := 4 * |K-J|))).add (tendsto_const_nhds (x := rate β (κ-u))))
  rw [add_zero,mul_zero,zero_add] at b
  refine b.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L h
  have v : volume L ≠ 0 := by rw [vol]; positivity
  rw [budget,expense,boundary,outer_size]
  field_simp

variable {P : State → Prop} {S : Finset Plane} {J K β κ u : ℝ} {n : ℕ}
variable {q : State} {μ : Law Plane}

theorem bulk (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (lo : 0 ≤ u) (hi : u ≤ κ) (law : IsGibbs (dipolar K) β μ) (m : ℕ)
    (covers : ∀ L, Covers (ExchangeBox.cube 2 (side L m)) (inner L m) S) :
    ∀ L, u * (∫ x, number P S (inner L m) x ∂(μ : Measure State)) ≤
      budget J K β κ u (ExchangeBox.cube 2 (side L m)) :=
  fun L => gibbs temp p hq periodic cost lo hi (covers L) law

/-- A uniform upper density bound, without translation invariance. -/
theorem density (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (lo : 0 ≤ u) (hi : u ≤ κ) (law : IsGibbs (dipolar K) β μ)
    (b : ℝ) (lower : ∀ i, b ≤ ∫ x, failed P S i x ∂(μ : Measure State)) :
    u * b ≤ 4 * |K-J| + rate β (κ-u) := by
  obtain ⟨m,c⟩ := cover S
  have top : Tendsto (fun L => side L m) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_add_right L _) tendsto_id
  have a := (fraction m).const_mul (u*b)
  rw [mul_one] at a
  apply le_of_tendsto_of_tendsto' a ((limit J K β κ u).comp top)
  intro L
  have v : 0 ≤ volume (side L m) := by rw [vol]; positivity
  simp only [Function.comp_apply,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ v
  apply le_trans _ (bulk temp p hq periodic cost lo hi law m c L)
  rw [mul_assoc,← inner_size L m,mul_comm b]
  unfold number
  rw [integral_finsetSum]
  · apply mul_le_mul_of_nonneg_left _ lo
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := inner L m) (fun i _ => lower i)
  · exact fun i _ => (WindowTest.continuous P S i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end Thermal.BulkDensity
