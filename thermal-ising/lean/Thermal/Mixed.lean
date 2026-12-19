module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The two-column lower bound for a finite Ising excitation

A horizontal row of the vertical difference of a signed indicator takes
values 0, 1, -1. Two occupied sites force at least four units of horizontal
difference energy, with at most one exceptional displacement. Retaining
a suitable portion of the vertical three-spin terms then recovers a factor
of the vertical displacement in the total energy.

The final comparison assumes the analytic multiplier estimate and the
vertical three-spin bounds. Indices r and j start at zero. They stand for
physical distances r+1 and j+2 respectively.
-/

@[expose] public section

open Finset

namespace Thermal.Mixed

/-- A row of a vertical difference. -/
structure Row where
  value : ℤ → ℝ
  sites : Finset ℤ
  on_sites : ∀ x ∈ sites, value x ^ 2 = 1
  off_sites : ∀ x ∉ sites, value x = 0

namespace Row

variable (g : Row)

def move (i : ℤ) : Finset ℤ := g.sites.image (fun x => x+i)

def jump (i : ℤ) : ℝ :=
  ∑ x ∈ g.sites ∪ g.move i, (g.value x - g.value (x-i)) ^ 2

lemma moved (i x : ℤ) : x ∈ g.move i ↔ x-i ∈ g.sites := by
  rw [move, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa
  · intro hx
    exact ⟨x-i, hx, by omega⟩

lemma outside (i : ℤ) :
    (2:ℝ) * (g.sites \ g.move i).card ≤ g.jump i := by
  let L := g.sites \ g.move i
  let R := g.move i \ g.sites
  have same : L.card = R.card := by
    apply card_sdiff_comm
    symm
    exact card_image_of_injective _ (fun x y h => add_right_cancel h)
  have disj : Disjoint L R := by
    rw [disjoint_left]
    exact fun _ hl hr => (mem_sdiff.mp hr).2 (mem_sdiff.mp hl).1
  have sub : L ∪ R ⊆ g.sites ∪ g.move i := by
    intro x hx
    rcases mem_union.mp hx with l | r
    · exact mem_union_left _ (mem_sdiff.mp l).1
    · exact mem_union_right _ (mem_sdiff.mp r).1
  have one (x : ℤ) (hx : x ∈ L ∪ R) :
      (g.value x - g.value (x-i)) ^ 2 = 1 := by
    rcases mem_union.mp hx with l | r
    · obtain ⟨inL,outR⟩ := mem_sdiff.mp l
      rw [g.off_sites _ (mt (g.moved i x).mpr outR), sub_zero, g.on_sites _ inL]
    · obtain ⟨inR,outL⟩ := mem_sdiff.mp r
      rw [g.off_sites _ outL, zero_sub, neg_sq, g.on_sites _ ((g.moved i x).mp inR)]
  calc
    (2:ℝ) * (L.card:ℝ) = ∑ _x ∈ L ∪ R, (1:ℝ) := by
      rw [sum_const, card_union_of_disjoint disj, same]
      simp [two_mul]
    _ = ∑ x ∈ L ∪ R, (g.value x - g.value (x-i)) ^ 2 :=
      sum_congr rfl (fun x hx => (one x hx).symm)
    _ ≤ g.jump i := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

private lemma first (h : g.sites.Nonempty) {i : ℤ} (hi : 0 < i) :
    g.sites.min' h ∈ g.sites \ g.move i := by
  refine mem_sdiff.mpr ⟨min'_mem _ _, fun he => ?_⟩
  have bad := g.sites.min'_le _ ((g.moved _ _).mp he)
  omega

theorem pair (h : g.sites.Nonempty) {i : ℤ} (hi : 0 < i) :
    2 ≤ g.jump i := by
  have h1 : 1 ≤ (g.sites \ g.move i).card :=
    card_pos.mpr ⟨_,g.first h hi⟩
  have cast : (1:ℝ) ≤ ((g.sites \ g.move i).card:ℝ) := by exact_mod_cast h1
  linarith only [g.outside i, cast]

/-- Only the spacing of the two leftmost sites can be exceptional. -/
theorem second {a b : ℤ} (ha : a ∈ g.sites) (hb : b ∈ g.sites) (hab : a ≠ b) :
    ∃ k : ℤ, ∀ i : ℤ, 0 < i → i ≠ k → 4 ≤ g.jump i := by
  have h : g.sites.Nonempty := ⟨a,ha⟩
  let x := g.sites.min' h
  have htail : (g.sites.erase x).Nonempty := by
    by_cases hax : a = x
    · exact ⟨b, mem_erase.mpr ⟨by omega,hb⟩⟩
    · exact ⟨a, mem_erase.mpr ⟨hax,ha⟩⟩
  let y := (g.sites.erase x).min' htail
  obtain ⟨yx,hy⟩ := mem_erase.mp (min'_mem _ htail)
  refine ⟨y-x, fun i hi ine => ?_⟩
  have left : y ∈ g.sites \ g.move i := by
    refine mem_sdiff.mpr ⟨hy, fun he => ?_⟩
    have hz : y-i ∈ g.sites.erase x :=
      mem_erase.mpr ⟨by omega,(g.moved _ _).mp he⟩
    have bad : y ≤ y-i := min'_le _ _ hz
    omega
  have sub : {y,x} ⊆ g.sites \ g.move i :=
    insert_subset left (singleton_subset_iff.mpr (g.first h hi))
  have h2 := card_le_card sub
  rw [card_pair (show y ≠ x from yx)] at h2
  have cast : (2:ℝ) ≤ ((g.sites \ g.move i).card:ℝ) := by exact_mod_cast h2
  linarith only [g.outside i, cast]

/-- Combine the horizontal bounds before projecting onto two columns. -/
theorem weighted (a b : ℤ) (hab : a ≠ b)
    (I : Finset ℤ) (hi : ∀ i ∈ I, 0 < i)
    (c : ℤ → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i) (W : ℝ)
    (one : W ≤ 2 * ∑ i ∈ I, c i)
    (cap : ∀ i ∈ I, W ≤ 2 * (∑ j ∈ I, c j) - c i) :
    W * (g.value a ^ 2 + g.value b ^ 2) ≤ ∑ i ∈ I, c i * g.jump i := by
  have base (h : g.sites.Nonempty) : W ≤ ∑ i ∈ I, c i * g.jump i := by
    refine one.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i hmem => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (g.pair h (hi i hmem)) (hc i hmem)
  by_cases ha : a ∈ g.sites
  · rw [g.on_sites _ ha]
    by_cases hb : b ∈ g.sites
    · obtain ⟨k, hk⟩ := g.second ha hb hab
      have sub : W ≤ 2 * (∑ i ∈ I, c i) - (if k ∈ I then c k else 0) := by
        by_cases mem : k ∈ I
        · simpa only [ite_eq_left mem] using cap k mem
        · simpa only [ite_eq_right mem, sub_zero] using one
      rw [g.on_sites _ hb]
      calc
        W * (1+1) ≤ 4 * (∑ i ∈ I, c i) - 2 * (if k ∈ I then c k else 0) := by
          linarith only [sub]
        _ = ∑ i ∈ I, (4 * c i - 2 * (if i = k then c i else 0)) := by
          rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq']
        _ ≤ _ := by
          refine sum_le_sum fun i hmem => ?_
          by_cases he : i = k
          · rw [ite_eq_left he]
            have u := mul_le_mul_of_nonneg_left
              (g.pair ⟨a,ha⟩ (hi i hmem)) (hc i hmem)
            linarith only [u]
          · rw [ite_eq_right he, mul_zero, sub_zero, mul_comm]
            exact mul_le_mul_of_nonneg_left (hk i (hi i hmem) he) (hc i hmem)
    · rw [g.off_sites _ hb]
      simpa using base ⟨a,ha⟩
  · rw [g.off_sites _ ha]
    by_cases hb : b ∈ g.sites
    · rw [g.on_sites _ hb]
      simpa using base ⟨b,hb⟩
    · rw [g.off_sites _ hb]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
      exact sum_nonneg fun i hmem =>
        mul_nonneg (hc i hmem) (sum_nonneg fun _ _ => sq_nonneg _)

end Row

/-- Vertical three-spin count divided by two. -/
def defect (D : ℕ → ℝ) (j : ℕ) := D 0 + D j - D (j+1)

lemma telescope (D : ℕ → ℝ) (r : ℕ) :
    D r + (∑ j ∈ range r, defect D j) = (r+1:ℝ) * D 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, defect, Nat.cast_succ]
    linarith only [ih]

lemma redistribute (D W : ℕ → ℝ) (N : ℕ) :
    (∑ r ∈ range N, W r * D r)
    + (∑ j ∈ range N, (∑ r ∈ range N with j < r, W r) * defect D j) =
      (∑ r ∈ range N, (r+1:ℝ) * W r) * D 0 := by
  simp_rw [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have h : (range N).filter (fun j => j < r) = range r := by
    ext i
    simp only [mem_filter, mem_range] at *
    omega
  rw [← sum_filter, h, ← mul_sum, ← mul_add, telescope]
  ring

/-- The cancellation converts control at several displacements into
a bound times the number of unit steps. -/
theorem two_columns (D W v M : ℕ → ℝ) (N : ℕ)
    (d : 4 ≤ D 0)
    (dw : ∀ r ∈ range N, 0 ≤ W r)
    (mixed : ∀ r ∈ range N, W r * D r ≤ M r)
    (axial : ∀ j ∈ range N, 0 ≤ defect D j)
    (budget : ∀ j ∈ range N, (∑ r ∈ range N with j < r, W r) ≤ 2 * v j) :
    4 * (∑ r ∈ range N, (r+1:ℝ) * W r) ≤
      (∑ r ∈ range N, M r) + ∑ j ∈ range N, 2 * v j * defect D j := by
  have s : 0 ≤ ∑ r ∈ range N, (r+1:ℝ) * W r :=
    sum_nonneg fun r hr => mul_nonneg (add_nonneg (Nat.cast_nonneg r) zero_le_one) (dw r hr)
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left d s).trans ?_
  rw [← redistribute]
  exact add_le_add (sum_le_sum mixed) (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (budget j hj) (axial j hj))

/-- Sum the row estimates and apply the two-column lower bound.
For each vertical distance r+1, rows contains all nonzero difference rows.
The two chosen columns are a and b. -/
theorem finite_score (a b : ℤ) (hab : a ≠ b)
    (N : ℕ) (I : Finset ℤ) (hi : ∀ i ∈ I, 0 < i)
    (rows : ℕ → Finset ℤ) (g : ℕ → ℤ → Row)
    (c : ℕ → ℤ → ℝ) (W v D : ℕ → ℝ)
    (sites : ∀ r, D r = ∑ y ∈ rows r, ((g r y).value a ^ 2 + (g r y).value b ^ 2))
    (d : 4 ≤ D 0) (axial : ∀ j ∈ range N, 0 ≤ defect D j)
    (dw : ∀ r ∈ range N, 0 ≤ W r)
    (hc : ∀ r ∈ range N, ∀ i ∈ I, 0 ≤ c r i)
    (one : ∀ r ∈ range N, W r ≤ 2 * ∑ i ∈ I, c r i)
    (cap : ∀ r ∈ range N, ∀ i ∈ I, W r ≤ 2 * (∑ k ∈ I, c r k) - c r i)
    (budget : ∀ j ∈ range N, (∑ r ∈ range N with j < r, W r) ≤ 2 * v j) :
    4 * (∑ r ∈ range N, (r+1:ℝ) * W r) ≤
      (∑ r ∈ range N, ∑ y ∈ rows r, ∑ i ∈ I, c r i * (g r y).jump i) +
        ∑ j ∈ range N, 2 * v j * defect D j := by
  apply two_columns D W v
    (fun r => ∑ y ∈ rows r, ∑ i ∈ I, c r i * (g r y).jump i) N d dw _ axial budget
  intro r hr
  rw [sites, mul_sum]
  exact sum_le_sum fun y _ =>
    (g r y).weighted a b hab I hi _ (hc r hr) _ (one r hr) (cap r hr)

#print axioms finite_score

end Thermal.Mixed
