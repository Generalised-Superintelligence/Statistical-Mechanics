module

public import Std

/-!
# Finite and algebraic lemmas in the checkerboard staircase proof

This file uses Lean's standard library. The spectral and measure-theoretic
parts of the ground-state proof are outside the scope of this file.
-/

@[expose] public section
namespace StaircaseChecks

def count (b : Bool) : Nat := if b then 1 else 0

def spin (b : Bool) : Int := if b then 1 else -1

def cornerCount (a b c : Bool) : Nat := count ((a == b) && (a == c))

/-- Vertices are listed in row order. Each term counts like edges at one corner. -/
def plaquetteCount (a b c d : Bool) : Nat :=
  cornerCount a b c + cornerCount b a d +
  cornerCount c a d + cornerCount d b c

/-- Four times the count of corners with two like incident edges. -/
theorem plaquette_count (a b c d : Bool) :
    (spin a + spin b + spin c + spin d)^2 = 4 * (plaquetteCount a b c d : Int) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The overlap indicator at a site is covered by its four incident corners. -/
theorem active_overlap (s left right down up : Bool) :
    count (((s == left) || (s == right)) && ((s == down) || (s == up))) ≤
      cornerCount s left down + cornerCount s left up +
      cornerCount s right down + cornerCount s right up := by
  cases s <;> cases left <;> cases right <;> cases down <;> cases up <;> decide

def activeCount : List Bool → Nat
  | [] => 0
  | x :: xs => count x + activeCount xs

/-- Number of pairs of active axes. Axes are indexed by their list positions. -/
def activePairCount : List Bool → Nat
  | [] => 0
  | x :: xs => count x * activeCount xs + activePairCount xs

/-- Used to reduce the excess gain from many active axes to pair overlaps. -/
theorem active_count_le_one_add_pair_count (xs : List Bool) :
    activeCount xs ≤ 1 + activePairCount xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [activeCount, activePairCount, count] <;> omega

/-- The stronger count keeps the gain from windows where every axis is inactive. -/
theorem active_count_with_inactive (xs : List Bool) :
    activeCount xs + (if activeCount xs = 0 then 1 else 0) ≤
      1 + activePairCount xs := by
  have h := active_count_le_one_add_pair_count xs
  split <;> omega

def oddIndicator (n : Nat) : Int := if n % 2 = 1 then 1 else 0

/-- Sum of signs (-1)^j for 1 ≤ j ≤ n, using a recurrence to add the last term. -/
def separationSignSum : Nat → Int
  | 0 => 0
  | n + 1 => separationSignSum n + (if (n + 1) % 2 = 1 then -1 else 1)

/-- Sum of (-1)^(j-i) for 1 ≤ i < j ≤ n, adding all pairs incident to the last wall. -/
def wallPairSignSum : Nat → Int
  | 0 => 0
  | n + 1 => wallPairSignSum n + separationSignSum n

private theorem sign_sum (n : Nat) : separationSignSum n = -oddIndicator n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [separationSignSum, ih]
    unfold oddIndicator
    split <;> split <;> omega

/-- The constant plus pair expansion of the indicator of an odd wall count. -/
theorem wall_parity_count (n : Nat) :
    (n : Int) + 2 * wallPairSignSum n = oddIndicator n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [wallPairSignSum, sign_sum]
    unfold oddIndicator at *
    split at ih <;> split <;> omega

private theorem spin_injective (a b : Bool) : spin a = spin b → a = b := by
  cases a <;> cases b <;> decide

private theorem mixed_rectangle (a b c d : Bool) :
    spin d - spin b = spin c - spin a → b = a ∨ c = a := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem step_constant {A : Type} (f : Int → A)
    (h : ∀ n, f (n + 1) = f n) (n : Int) : f n = f 0 := by
  have hpos (a : Nat) : f (a : Int) = f 0 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have hs : ((a + 1 : Nat) : Int) = (a : Int) + 1 := by omega
      rw [hs, h, ih]
  have hneg (a : Nat) : f (-(a : Int)) = f 0 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have hs : -((a + 1 : Nat) : Int) + 1 = -(a : Int) := by omega
      exact (h (-((a + 1 : Nat) : Int))).symm.trans (hs ▸ ih)
  cases n with
  | ofNat a => exact hpos a
  | negSucc a =>
    have hs : Int.negSucc a = -((a + 1 : Nat) : Int) := by
      rw [Int.negSucc_eq]
      omega
    exact hs ▸ hneg (a + 1)

/-- All zero plaquette mixed differences force a staggered spin field to depend on at most one axis. -/
theorem zero_mixed_difference_rigidity
    (f : Int → Int → Bool)
    (plaquette : ∀ x y,
      spin (f (x + 1) (y + 1)) - spin (f x (y + 1)) =
        spin (f (x + 1) y) - spin (f x y)) :
    (∀ x y, f x y = f 0 y) ∨ (∀ x y, f x y = f x 0) := by
  have xStep (x y : Int) :
      spin (f (x + 1) y) - spin (f x y) =
        spin (f (x + 1) 0) - spin (f x 0) :=
    step_constant (fun y => spin (f (x + 1) y) - spin (f x y)) (plaquette x) y
  have rect (x y : Int) :
      spin (f x y) - spin (f x 0) = spin (f 0 y) - spin (f 0 0) := by
    apply step_constant (fun x => spin (f x y) - spin (f x 0)) _ x
    intro x
    have h := xStep x y
    omega
  by_cases varying : ∃ x, f x 0 ≠ f 0 0
  · obtain ⟨x, hx⟩ := varying
    right
    intro a y
    have hY : f 0 y = f 0 0 :=
      (mixed_rectangle (f 0 0) (f x 0) (f 0 y) (f x y) (rect x y)).resolve_left hx
    apply spin_injective
    have hr := rect a y
    rw [hY] at hr
    omega
  · left
    intro x y
    have hX : f x 0 = f 0 0 := by
      by_cases hx : f x 0 = f 0 0
      · exact hx
      · exact False.elim (varying ⟨x, hx⟩)
    apply spin_injective
    have hr := rect x y
    rw [hX] at hr
    omega

section HypercubicRigidity

/-- Sites of a d-dimensional hypercubic lattice. -/
abbrev Site (d : Nat) := Fin d → Int

def setCoordinate {d : Nat} (x : Site d) (i : Fin d) (n : Int) : Site d :=
  fun j => if j = i then n else x j

def step {d : Nat} (x : Site d) (i : Fin d) : Site d :=
  setCoordinate x i (x i + 1)

def spinStep {d : Nat} (f : Site d → Bool) (x : Site d) (i : Fin d) : Int :=
  spin (f (step x i)) - spin (f x)

private theorem update_to_current {d : Nat} (x : Site d) (i : Fin d) :
    setCoordinate x i (x i) = x := by
  funext j
  by_cases h : j = i <;> simp [setCoordinate, h]

private theorem step_after_update {d : Nat} (x : Site d) (i : Fin d) (n : Int) :
    step (setCoordinate x i n) i = setCoordinate x i (n + 1) := by
  funext j
  by_cases h : j = i <;> simp [step, setCoordinate, h]

private theorem constant_under_coordinate_list {d : Nat} {A : Type} (F : Site d → A)
    (l : List (Fin d))
    (hinv : ∀ i, i ∈ l → ∀ x n, F (setCoordinate x i n) = F x)
    (x y : Site d) (hsame : ∀ i, i ∉ l → x i = y i) : F x = F y := by
  induction l generalizing x with
  | nil =>
    have same : x = y := funext (fun i => hsame i List.not_mem_nil)
    rw [same]
  | cons i rest ih =>
    let z := setCoordinate x i (y i)
    have hCross : F z = F y := by
      apply ih (fun j hj => hinv j (List.mem_cons_of_mem i hj)) z
      intro j hj
      change (if j = i then y i else x j) = y j
      by_cases eq : j = i
      · simp [eq]
      · simp [eq, hsame j (by simp [List.mem_cons, eq, hj])]
    exact (hinv i List.mem_cons_self x (y i)).symm.trans hCross

private theorem depends_only_on_coordinate {d : Nat} {A : Type} (F : Site d → A)
    (i : Fin d)
    (hinv : ∀ j, j ≠ i → ∀ x n, F (setCoordinate x j n) = F x)
    (x y : Site d) (hsame : x i = y i) : F x = F y := by
  let axes := (List.finRange d).filter (fun j => decide (j ≠ i))
  refine constant_under_coordinate_list F axes ?_ x y ?_
  · intro j hj
    have hne := (List.mem_filter.mp hj).2
    exact hinv j (of_decide_eq_true hne)
  · intro j hj
    by_cases hji : j = i
    · simpa [hji] using hsame
    · exact False.elim (hj (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hji]⟩))

private theorem invariance_along_axis {d : Nat} {A : Type} (F : Site d → A)
    (i : Fin d) (hinv : ∀ x, F (step x i) = F x) (x : Site d) (n : Int) :
    F (setCoordinate x i n) = F x := by
  let line := fun a => F (setCoordinate x i a)
  have hline (a : Int) : line (a + 1) = line a := by
    have h := hinv (setCoordinate x i a)
    rw [step_after_update] at h
    exact h
  have hsame : line n = line (x i) :=
    (step_constant line hline n).trans (step_constant line hline (x i)).symm
  change F (setCoordinate x i n) = F (setCoordinate x i (x i)) at hsame
  simpa only [update_to_current] using hsame

/-- In arbitrary finite dimension, zero mixed differences imply a constant field or a one-axis field. -/
theorem zero_mixed_difference_rigidity_hypercubic {d : Nat} (f : Site d → Bool)
    (mixed : ∀ x i j, i ≠ j → spinStep f (step x j) i = spinStep f x i) :
    (∀ x y, f x = f y) ∨ (∃ i : Fin d, ∀ x y, x i = y i → f x = f y) := by
  have along_self (i : Fin d) (x y : Site d) (h : x i = y i) :
      spinStep f x i = spinStep f y i :=
    depends_only_on_coordinate (fun z => spinStep f z i) i
      (fun j hji => invariance_along_axis (fun z => spinStep f z i) j
        (fun z => mixed z i j (Ne.symm hji))) x y h
  have exclusive (i j : Fin d) (x y : Site d) (hi : spinStep f x i ≠ 0)
      (hj : spinStep f y j ≠ 0) : i = j := by
    by_cases same : i = j
    · exact same
    · let z := setCoordinate x j (y j)
      have hzI : spinStep f z i ≠ 0 := by
        have hEq := along_self i z x (by simp [z, setCoordinate, same])
        exact hEq.symm ▸ hi
      have hzJ : spinStep f z j ≠ 0 := by
        have hEq := along_self j z y (by simp [z, setCoordinate])
        exact hEq.symm ▸ hj
      have hRect := mixed z i j same
      unfold spinStep at hRect hzI hzJ
      have either := mixed_rectangle (f z) (f (step z j)) (f (step z i))
        (f (step (step z j) i)) hRect
      cases either with
      | inl eq => rw [eq] at hzJ; omega
      | inr eq => rw [eq] at hzI; omega
  by_cases hVary : ∃ (i : Fin d) (x : Site d), spinStep f x i ≠ 0
  · obtain ⟨i, x, hi⟩ := hVary
    right
    refine ⟨i, depends_only_on_coordinate f i ?_⟩
    intro j hji
    apply invariance_along_axis f j
    intro z
    apply spin_injective
    have zero : spinStep f z j = 0 := by
      by_cases hz : spinStep f z j = 0
      · exact hz
      · exact False.elim (hji (exclusive i j x z hi hz).symm)
    unfold spinStep at zero
    omega
  · left
    intro x y
    apply constant_under_coordinate_list f (List.finRange d) ?_ x y
      (fun i hi => False.elim (hi (List.mem_finRange i)))
    intro i _
    apply invariance_along_axis f i
    intro z
    apply spin_injective
    have zero : spinStep f z i = 0 := by
      by_cases hz : spinStep f z i = 0
      · exact hz
      · exact False.elim (hVary ⟨i, z, hz⟩)
    unfold spinStep at zero
    omega

end HypercubicRigidity

section Field

variable {R : Type} [Lean.Grind.Field R]

/-- A pointwise form of the stationary run identity. The last two terms telescope. -/
theorem wall_identity
    (a z₀ z₁ : R) (hrec : z₀ = 1 - a * z₁)
    (ha : 1 + a ≠ 0) (h2 : (2 : R) ≠ 0) :
    1 / (1 + a) - z₀ =
      (1 - a) * (z₁ - z₀)^2 / (2 * (1 + a)) +
      ((z₁ - z₁^2 / 2) - (z₀ - z₀^2 / 2)) := by
  grind

/-- Discrete convexity identity for the kernel summand in B_h. -/
theorem geometric_second_difference
    (q x : R) (h₀ : 1 + x ≠ 0) (h₁ : 1 + q * x ≠ 0)
    (h₂ : 1 + q^2 * x ≠ 0) :
    x / (1 + x) - 2 * (q * x / (1 + q * x)) + q^2 * x / (1 + q^2 * x) =
      x * (1 - q)^2 * (1 - q * x) / ((1 + x) * (1 + q * x) * (1 + q^2 * x)) := by
  simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
  grind

/-- Consecutive crossing differences are positive multiples of second differences. -/
theorem crossing_difference (j b₀ b₁ b₂ h : R) :
    (j - (h + 2) * b₁ + (h + 1) * b₂) - (j - (h + 1) * b₀ + h * b₁) =
      (h + 1) * (b₀ - 2 * b₁ + b₂) := by
  grind

/-- Sign comparison of the neighbouring width energies. -/
theorem adjacent_energy_difference
    (j jStar b₀ b₁ h : R) (hh : h ≠ 0) (hhNext : h + 1 ≠ 0) :
    (j - jStar + b₁) / (h + 1) - (j - jStar + b₀) / h =
      (jStar - (h + 1) * b₀ + h * b₁ - j) / (h * (h + 1)) := by
  simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
  grind

section OrderedField

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [Lean.Grind.OrderedRing R]

private theorem positive_inverse (b : R) (hb : 0 < b) : 0 < b⁻¹ := by
  have hb0 : b ≠ 0 := by grind
  have hOne := Lean.Grind.OrderedRing.zero_lt_one (R := R)
  by_cases h : 0 < b⁻¹
  · exact h
  · have hle : b⁻¹ ≤ 0 := by grind
    have hProd := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hle
      (show 0 ≤ b by grind)
    rw [Lean.Grind.Field.mul_inv_cancel hb0, Lean.Grind.Semiring.mul_zero] at hProd
    grind

private theorem positive_division (a b : R) (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.OrderedRing.mul_pos ha (positive_inverse b hb)

/-- The discrete convexity is strict for x,q in the interior needed by the kernel. -/
theorem geometric_second_difference_pos
    (q x : R) (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < x / (1 + x) - 2 * (q * x / (1 + q * x)) + q^2 * x / (1 + q^2 * x) := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R := R)
  have qx := Lean.Grind.OrderedRing.mul_pos hq hx
  have qq := Lean.Grind.OrderedRing.mul_pos hq hq
  have qqx : 0 < q^2 * x := by
    have h := Lean.Grind.OrderedRing.mul_pos qq hx
    grind
  have hl := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hx1
    (show 0 ≤ q by grind)
  have hqx1 : 0 < 1 - q * x := by
    rw [Lean.Grind.Semiring.mul_one] at hl
    grind
  have h₀ : 0 < 1 + x := by grind
  have h₁ : 0 < 1 + q * x := by grind
  have h₂ : 0 < 1 + q^2 * x := by grind
  have hqSub : 0 < 1 - q := by grind
  have hsq : 0 < (1 - q)^2 := by
    have h := Lean.Grind.OrderedRing.mul_pos hqSub hqSub
    grind
  rw [geometric_second_difference q x (by grind) (by grind) (by grind)]
  exact positive_division _ _
    (Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos hx hsq) hqx1)
    (Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos h₀ h₁) h₂)

/-- Combining spectral, line, and overlap lower bounds in any number of dimensions. -/
theorem energy_defect_lower_bound
    (e eN line g activity inactive overlap gamma plaquette : R)
    (g_nonnegative : 0 ≤ g)
    (spectral : eN + line + gamma * plaquette ≤ e)
    (line_bound : -g * activity ≤ line)
    (activity_bound : activity + inactive ≤ 1 + overlap)
    (overlap_bound : 4 * overlap ≤ plaquette) :
    eN - g + g * inactive + (gamma - g / 4) * plaquette ≤ e := by
  have hOne := Lean.Grind.OrderedRing.zero_lt_one (R := R)
  have hFour : 0 < (4 : R) := by grind
  have hFourNe : (4 : R) ≠ 0 := by grind
  have hDiv : 0 ≤ g / 4 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    exact Lean.Grind.OrderedRing.mul_nonneg g_nonnegative (by
      have hi := positive_inverse (4 : R) hFour
      grind)
  have hAct : 4 * activity + 4 * inactive - 4 ≤ plaquette := by grind
  have hMul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hAct hDiv
  have hExpand : g / 4 * (4 * activity + 4 * inactive - 4) =
      g * activity + g * inactive - g := by grind
  rw [hExpand] at hMul
  have hTarget : (gamma - g / 4) * plaquette =
      gamma * plaquette - g / 4 * plaquette := by grind
  rw [hTarget]
  grind

end OrderedField

end Field

end StaircaseChecks

#print axioms StaircaseChecks.plaquette_count
#print axioms StaircaseChecks.active_overlap
#print axioms StaircaseChecks.active_count_le_one_add_pair_count
#print axioms StaircaseChecks.active_count_with_inactive
#print axioms StaircaseChecks.wall_parity_count
#print axioms StaircaseChecks.zero_mixed_difference_rigidity
#print axioms StaircaseChecks.zero_mixed_difference_rigidity_hypercubic
#print axioms StaircaseChecks.wall_identity
#print axioms StaircaseChecks.geometric_second_difference
#print axioms StaircaseChecks.geometric_second_difference_pos
#print axioms StaircaseChecks.crossing_difference
#print axioms StaircaseChecks.adjacent_energy_difference
#print axioms StaircaseChecks.energy_defect_lower_bound
