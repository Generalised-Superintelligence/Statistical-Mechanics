import Std

/-!
# Finite checks for the coupled-triangle transport construction

All sums are finite. Field identities are generic. These checks do not invoke
floating point, interval libraries or external dependencies.
-/

namespace TransportChecks

structure Legs where
  a : Nat
  b : Nat

def Legs.n (l : Legs) : Nat := l.a + l.b

/-- The third side of ((0,0),(a_i,n_j),(n_i,a_j)) is (b_i,-b_j). -/
theorem coupled_side_displacement (x y : Legs) :
    ((x.n : Int) - (x.a : Int), (y.a : Int) - (y.n : Int)) = ((x.b : Int), -(y.b : Int)) := by
  congr 1 <;> simp [Legs.n] <;> omega

/-- Exact opposite quantiles, viewed as pairings of expanded integer histogram
tickets. Reversing the second list preserves its histogram. -/
theorem opposite_quantile_marginals {α : Type} [BEq α] (tickets : List α) (x : α) :
    ((tickets.zip tickets.reverse).map Prod.fst).count x = tickets.count x ∧
    ((tickets.zip tickets.reverse).map Prod.snd).count x = tickets.count x := by
  have first := List.map_fst_zip
    (l₁ := tickets) (l₂ := tickets.reverse) (by simp only [List.length_reverse]; exact Nat.le_refl _)
  have second := List.map_snd_zip
    (l₁ := tickets) (l₂ := tickets.reverse) (by simp only [List.length_reverse]; exact Nat.le_refl _)
  rw [first, second, List.count_reverse]
  exact ⟨rfl, rfl⟩

section Field

variable {R : Type} [Lean.Grind.Field R]

def sumOn {α : Type} (f : α → R) : List α → R
  | [] => 0
  | x :: xs => f x + sumOn f xs

theorem sum_congr_on {α : Type} (f g : α → R) (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : sumOn f xs = sumOn g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have current := same x List.mem_cons_self
    have later := ih (fun y hy => same y (List.mem_cons_of_mem x hy))
    simp only [sumOn, current, later]

theorem sum_add {α : Type} (f g : α → R) (xs : List α) :
    sumOn (fun x => f x + g x) xs = sumOn f xs + sumOn g xs := by
  induction xs with
  | nil => simp only [sumOn]; grind
  | cons x xs ih => simp only [sumOn, ih]; grind

theorem sum_sub {α : Type} (f g : α → R) (xs : List α) :
    sumOn (fun x => f x - g x) xs = sumOn f xs - sumOn g xs := by
  induction xs with
  | nil => simp only [sumOn]; grind
  | cons x xs ih => simp only [sumOn, ih]; grind

theorem sum_factor_left {α : Type} (c : R) (f : α → R) (xs : List α) :
    sumOn (fun x => c * f x) xs = c * sumOn f xs := by
  induction xs with
  | nil => simp only [sumOn]; grind
  | cons x xs ih => simp only [sumOn, ih]; grind

theorem sum_factor_right {α : Type} (c : R) (f : α → R) (xs : List α) :
    sumOn (fun x => f x * c) xs = sumOn f xs * c := by
  induction xs with
  | nil => simp only [sumOn]; grind
  | cons x xs ih => simp only [sumOn, ih]; grind

theorem sum_zero {α : Type} (xs : List α) : sumOn (fun _ => (0 : R)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumOn, ih]; grind

theorem sum_swap {α β : Type} (f : α → β → R) (xs : List α) (ys : List β) :
    sumOn (fun x => sumOn (f x) ys) xs =
      sumOn (fun y => sumOn (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons x xs ih =>
    change sumOn (f x) ys + sumOn (fun a => sumOn (f a) ys) xs =
      sumOn (fun y => f x y + sumOn (fun a => f a y) xs) ys
    rw [ih, sum_add]

def rows {α β : Type} (g : α → β → R) (ys : List β) (i : α) : R := sumOn (g i) ys

def cols {α β : Type} (g : α → β → R) (xs : List α) (j : β) : R :=
  sumOn (fun i => g i j) xs

def total {α β : Type} (g : α → β → R) (xs : List α) (ys : List β) : R :=
  sumOn (rows g ys) xs

theorem total_by_columns {α β : Type} (g : α → β → R) (xs : List α) (ys : List β) :
    total g xs ys = sumOn (cols g xs) ys := by
  exact sum_swap g xs ys

theorem total_add {α β : Type} (f g : α → β → R) (xs : List α) (ys : List β) :
    total (fun i j => f i j + g i j) xs ys = total f xs ys + total g xs ys := by
  change sumOn (fun i => sumOn (fun j => f i j + g i j) ys) xs = _
  have h := sum_congr_on
    (fun i => sumOn (fun j => f i j + g i j) ys)
    (fun i => sumOn (f i) ys + sumOn (g i) ys) xs
    (fun i _ => sum_add (f i) (g i) ys)
  rw [h, sum_add]
  rfl

def coupledTriangle (cx cy : Nat → R) (x y : Legs) : R :=
  1 + cx x.a * cy y.n + cx x.b * cy y.b + cx x.n * cy y.a

def axisTriangle (c : Nat → R) (l : Legs) : R := 1 + c l.a + c l.b + c l.n

/-- Setting the y-frequency to zero gives exactly the requested row-weighted projection. -/
theorem coupled_projection_x {α β : Type} (g : α → β → R)
    (xs : List α) (ys : List β) (lx : α → Legs) (ly : β → Legs)
    (cx : Nat → R) (w : α → R) (marginal : ∀ i ∈ xs, rows g ys i = w i) :
    total (fun i j => g i j * coupledTriangle cx (fun _ => 1) (lx i) (ly j)) xs ys =
      sumOn (fun i => w i * axisTriangle cx (lx i)) xs := by
  change sumOn (fun i => sumOn
    (fun j => g i j * coupledTriangle cx (fun _ => 1) (lx i) (ly j)) ys) xs = _
  apply sum_congr_on
  intro i hi
  have independent (j : β) : coupledTriangle cx (fun _ => 1) (lx i) (ly j) = axisTriangle cx (lx i) := by
    unfold coupledTriangle axisTriangle
    grind
  simp only [independent, sum_factor_right]
  change rows g ys i * _ = _
  rw [marginal i hi]

/-- Setting the x-frequency to zero gives exactly the requested column-weighted projection. -/
theorem coupled_projection_y {α β : Type} (g : α → β → R)
    (xs : List α) (ys : List β) (lx : α → Legs) (ly : β → Legs)
    (cy : Nat → R) (w : β → R) (marginal : ∀ j ∈ ys, cols g xs j = w j) :
    total (fun i j => g i j * coupledTriangle (fun _ => 1) cy (lx i) (ly j)) xs ys =
      sumOn (fun j => w j * axisTriangle cy (ly j)) ys := by
  rw [total_by_columns]
  apply sum_congr_on
  intro j hj
  have independent (i : α) : coupledTriangle (fun _ => 1) cy (lx i) (ly j) = axisTriangle cy (ly j) := by
    unfold coupledTriangle axisTriangle
    grind
  simp only [cols, independent, sum_factor_right]
  change cols g xs j * _ = _
  rw [marginal j hj]

/-- Taking the mixed difference of a coupled triangle produces the three
nonnegative one-axis losses used by the cost matrix. -/
theorem coupled_mixed_difference (x y : Legs) (cx cy : Nat → R) :
    coupledTriangle cx cy x y - axisTriangle cx x - axisTriangle cy y + 4 =
      (1-cx x.a)*(1-cy y.n) + (1-cx x.b)*(1-cy y.b) +
      (1-cx x.n)*(1-cy y.a) := by
  unfold coupledTriangle axisTriangle
  grind

end Field
section OrderedField

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

theorem sum_mono_on {α : Type} (f g : α → R) (xs : List α)
    (ordered : ∀ x ∈ xs, f x ≤ g x) : sumOn f xs ≤ sumOn g xs := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have current := ordered x List.mem_cons_self
    have later := ih (fun y hy => ordered y (List.mem_cons_of_mem x hy))
    simp only [sumOn]
    grind

theorem sum_nonnegative_on {α : Type} (f : α → R) (xs : List α)
    (nonnegative : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumOn f xs := by
  have h := sum_mono_on (fun _ => 0) f xs nonnegative
  rw [sum_zero] at h
  exact h

/-- A nonnegative finite family of total mass zero vanishes on its indexing list. -/
theorem sum_zero_entry {α : Type} (f : α → R) (xs : List α)
    (nonnegative : ∀ x ∈ xs, 0 ≤ f x) (zero : sumOn f xs = 0) (i : α) (inside : i ∈ xs) :
    f i = 0 := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil inside)
  | cons x xs ih =>
    have first := nonnegative x List.mem_cons_self
    have hTail : ∀ j ∈ xs, 0 ≤ f j := fun j hj => nonnegative j (List.mem_cons_of_mem x hj)
    have later := sum_nonnegative_on f xs hTail
    have equality : f x + sumOn f xs = 0 := zero
    have firstZero : f x = 0 := by grind
    have laterZero : sumOn f xs = 0 := by grind
    rcases List.mem_cons.mp inside with same | tail
    · simpa only [same] using firstZero
    · exact ih hTail laterZero tail

theorem total_mono_on {α β : Type} (f g : α → β → R) (xs : List α) (ys : List β)
    (ordered : ∀ x ∈ xs, ∀ y ∈ ys, f x y ≤ g x y) : total f xs ys ≤ total g xs ys :=
  sum_mono_on _ _ xs (fun x hx => sum_mono_on (f x) (g x) ys (ordered x hx))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem total_sub {α β : Type} (f g : α → β → R) (xs : List α) (ys : List β) :
    total (fun i j => f i j - g i j) xs ys = total f xs ys - total g xs ys := by
  change sumOn (fun i => sumOn (fun j => f i j - g i j) ys) xs = _
  have h := sum_congr_on
    (fun i => sumOn (fun j => f i j - g i j) ys)
    (fun i => sumOn (f i) ys - sumOn (g i) ys) xs
    (fun i _ => sum_sub (f i) (g i) ys)
  rw [h, sum_sub]
  rfl

/-- Independent thinning retains at least the sum of the two retention rates minus one. -/
theorem retention_product (r s : R) (rUpper : r ≤ 1) (sUpper : s ≤ 1) :
    r+s-1 ≤ r*s := by
  have surplus := Lean.Grind.OrderedRing.mul_nonneg
    (show 0 ≤ 1-r by grind) (show 0 ≤ 1-s by grind)
  grind

def thinned {α : Type} (g : α → α → R) (retention : α → R) (i j : α) : R :=
  (g i j * retention i) * retention j

theorem thinning_mass_lower {α : Type} (g : α → α → R) (xs : List α) (r w : α → R)
    (nonnegative : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ g i j) (upper : ∀ i ∈ xs, r i ≤ 1)
    (rowTarget : ∀ i ∈ xs, rows g xs i * r i = w i)
    (colTarget : ∀ j ∈ xs, cols g xs j * r j = w j) :
    2 * sumOn w xs - total g xs xs ≤ total (thinned g r) xs xs := by
  have compare := total_mono_on
    (fun i j => (g i j*r i + g i j*r j) - g i j) (thinned g r) xs xs
    (fun i hi j hj => by
      have one := retention_product (r i) (r j) (upper i hi) (upper j hj)
      have two := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left one (nonnegative i hi j hj)
      unfold thinned
      grind)
  have fromRows : total (fun i j => g i j*r i) xs xs = sumOn w xs := by
    change sumOn (fun i => sumOn (fun j => g i j*r i) xs) xs = sumOn w xs
    apply sum_congr_on
    intro i hi
    rw [sum_factor_right]
    exact rowTarget i hi
  have fromCols : total (fun i j => g i j*r j) xs xs = sumOn w xs := by
    rw [total_by_columns]
    apply sum_congr_on
    intro j hj
    unfold cols
    rw [sum_factor_right]
    exact colTarget j hj
  rw [total_sub, total_add, fromRows, fromCols] at compare
  grind

private theorem thin_nonnegative {α : Type} (g : α → α → R) (r : α → R) (i j : α)
    (hg : 0 ≤ g i j) (hi : 0 ≤ r i) (hj : 0 ≤ r j) :
    0 ≤ thinned g r i j :=
  Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg hg hi) hj

private theorem thin_le_original {α : Type} (g : α → α → R) (r : α → R) (i j : α)
    (hg : 0 ≤ g i j) (hi0 : 0 ≤ r i) (hi1 : r i ≤ 1) (hj1 : r j ≤ 1) :
    thinned g r i j ≤ g i j := by
  have hi := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hi1 hg
  have hj := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hj1
    (Lean.Grind.OrderedRing.mul_nonneg hg hi0)
  unfold thinned
  grind

private theorem thin_rows_le_target {α : Type} (g : α → α → R) (xs : List α) (r w : α → R)
    (nonnegative : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ g i j)
    (lower : ∀ i ∈ xs, 0 ≤ r i) (upper : ∀ i ∈ xs, r i ≤ 1)
    (rowTarget : ∀ i ∈ xs, rows g xs i * r i = w i) (i : α) (inside : i ∈ xs) :
    rows (thinned g r) xs i ≤ w i := by
  have comp := sum_mono_on (thinned g r i) (fun j => g i j * r i) xs
    (fun j hj => by
      have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (upper j hj)
        (Lean.Grind.OrderedRing.mul_nonneg (nonnegative i inside j hj) (lower i inside))
      unfold thinned
      grind)
  rw [sum_factor_right] at comp
  change rows (thinned g r) xs i ≤ rows g xs i * r i at comp
  rwa [rowTarget i inside] at comp

private theorem thin_cols_le_target {α : Type} (g : α → α → R) (xs : List α) (r w : α → R)
    (nonnegative : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ g i j)
    (lower : ∀ i ∈ xs, 0 ≤ r i) (upper : ∀ i ∈ xs, r i ≤ 1)
    (colTarget : ∀ j ∈ xs, cols g xs j * r j = w j) (j : α) (inside : j ∈ xs) :
    cols (thinned g r) xs j ≤ w j := by
  have comp := sum_mono_on (fun i => thinned g r i j) (fun i => g i j * r j) xs
    (fun i hi => by
      have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (upper i hi)
        (Lean.Grind.OrderedRing.mul_nonneg (nonnegative i hi j inside) (lower j inside))
      unfold thinned
      grind)
  rw [sum_factor_right] at comp
  change cols (thinned g r) xs j ≤ cols g xs j * r j at comp
  rwa [colTarget j inside] at comp

private theorem inverse_nonnegative (x : R) (hx : 0 ≤ x) : 0 ≤ x⁻¹ := by
  by_cases same : x = 0
  · rw [same, Lean.Grind.Field.inv_zero]
    exact Std.le_refl _
  · by_cases inv : 0 ≤ x⁻¹
    · exact inv
    · have neg : x⁻¹ ≤ 0 := by grind
      have hprod := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left neg hx
      rw [Lean.Grind.Field.mul_inv_cancel same, Lean.Grind.Semiring.mul_zero] at hprod
      have hOne := Lean.Grind.OrderedRing.zero_lt_one (R := R)
      grind

/-- Product restoration of two nonnegative deficits with equal total mass. -/
def repair {α β : Type} (x : α → R) (y : β → R) (mass : R) (i : α) (j : β) : R :=
  x i * y j * mass⁻¹

theorem repair_marginals {α β : Type} (xs : List α) (ys : List β)
    (x : α → R) (y : β → R) (mass : R)
    (hx : ∀ i ∈ xs, 0 ≤ x i) (hy : ∀ j ∈ ys, 0 ≤ y j)
    (mx : sumOn x xs = mass) (my : sumOn y ys = mass) :
    (∀ i ∈ xs, ∀ j ∈ ys, 0 ≤ repair x y mass i j) ∧
    (∀ i ∈ xs, rows (repair x y mass) ys i = x i) ∧
    (∀ j ∈ ys, cols (repair x y mass) xs j = y j) := by
  have nm := sum_nonnegative_on x xs hx
  rw [mx] at nm
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    exact Lean.Grind.OrderedRing.mul_nonneg
      (Lean.Grind.OrderedRing.mul_nonneg (hx i hi) (hy j hj)) (inverse_nonnegative mass nm)
  · intro i hi
    unfold rows repair
    rw [sum_factor_right, sum_factor_left, my]
    by_cases nonzero : mass ≠ 0
    · have cancel := Lean.Grind.Field.mul_inv_cancel nonzero
      grind
    · have z : x i = 0 := sum_zero_entry x xs hx (by grind) i hi
      grind
  · intro j hj
    unfold cols repair
    rw [sum_factor_right, sum_factor_right, mx]
    by_cases nonzero : mass ≠ 0
    · have cancel := Lean.Grind.Field.mul_inv_cancel nonzero
      grind
    · have z : y j = 0 := sum_zero_entry y ys hy (by grind) j hj
      grind

/-- Restoring the exact common marginals has cost at most the cost cap times
the excess mass, for any nonnegative cost bounded by that cap. -/
theorem complete_thinned_transport {α : Type} (g : α → α → R) (xs : List α) (r w : α → R)
    (nonnegative : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ g i j)
    (lower : ∀ i ∈ xs, 0 ≤ r i) (upper : ∀ i ∈ xs, r i ≤ 1)
    (rowTarget : ∀ i ∈ xs, rows g xs i * r i = w i)
    (colTarget : ∀ j ∈ xs, cols g xs j * r j = w j) :
    ∃ plan : α → α → R,
      (∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ plan i j) ∧
      (∀ i ∈ xs, rows plan xs i = w i) ∧
      (∀ j ∈ xs, cols plan xs j = w j) ∧
      (∀ K : α → α → R, ∀ cap : R, 0 ≤ cap →
        (∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ K i j ∧ K i j ≤ cap) →
          total (fun i j => plan i j * K i j) xs xs ≤
            total (fun i j => g i j * K i j) xs xs + cap * (total g xs xs - sumOn w xs)) := by
  let gThin := thinned g r
  let dx := fun i => w i - rows gThin xs i
  let dy := fun j => w j - cols gThin xs j
  let missing := sumOn w xs - total gThin xs xs
  let gRepair := repair dx dy missing
  have dx0 (i : α) (hi : i ∈ xs) : 0 ≤ dx i := by
    have hh := thin_rows_le_target g xs r w nonnegative lower upper rowTarget i hi
    change 0 ≤ w i - rows (thinned g r) xs i
    grind
  have dy0 (j : α) (hj : j ∈ xs) : 0 ≤ dy j := by
    have hh := thin_cols_le_target g xs r w nonnegative lower upper colTarget j hj
    change 0 ≤ w j - cols (thinned g r) xs j
    grind
  have dxMass : sumOn dx xs = missing := by
    dsimp only [dx, missing]
    rw [sum_sub]
    rfl
  have dyMass : sumOn dy xs = missing := by
    dsimp only [dy, missing]
    rw [sum_sub, total_by_columns]
  have ⟨rep0, repRow, repCol⟩ := repair_marginals xs xs dx dy missing dx0 dy0 dxMass dyMass
  have missingBound : missing ≤ total g xs xs - sumOn w xs := by
    have lowerMass := thinning_mass_lower g xs r w nonnegative upper rowTarget colTarget
    change sumOn w xs - total (thinned g r) xs xs ≤ _
    grind
  refine ⟨fun i j => gThin i j + gRepair i j, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have a := thin_nonnegative g r i j (nonnegative i hi j hj) (lower i hi) (lower j hj)
    have b := rep0 i hi j hj
    change 0 ≤ thinned g r i j + repair dx dy missing i j
    grind
  · intro i hi
    change sumOn (fun j => gThin i j + gRepair i j) xs = w i
    rw [sum_add]
    change rows gThin xs i + rows (repair dx dy missing) xs i = _
    rw [repRow i hi]
    dsimp only [dx]
    grind
  · intro j hj
    change sumOn (fun i => gThin i j + gRepair i j) xs = w j
    rw [sum_add]
    change cols gThin xs j + cols (repair dx dy missing) xs j = _
    rw [repCol j hj]
    dsimp only [dy]
    grind
  · intro K cap cap0 cost
    have thinCost := total_mono_on (fun i j => gThin i j * K i j)
      (fun i j => g i j * K i j) xs xs
      (fun i hi j hj => Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
        (thin_le_original g r i j (nonnegative i hi j hj) (lower i hi) (upper i hi) (upper j hj))
        (cost i hi j hj).1)
    have repairCost := total_mono_on (fun i j => gRepair i j * K i j)
      (fun i j => gRepair i j * cap) xs xs
      (fun i hi j hj => Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
        (cost i hi j hj).2 (rep0 i hi j hj))
    have repairTotal : total (fun i j => gRepair i j * cap) xs xs = missing * cap := by
      change sumOn (fun i => sumOn (fun j => gRepair i j * cap) xs) xs = _
      have hSum := sum_congr_on
        (fun i => sumOn (fun j => gRepair i j * cap) xs)
        (fun i => dx i * cap) xs
        (fun i hi => by rw [sum_factor_right]; exact congrArg (fun v => v*cap) (repRow i hi))
      rw [hSum, sum_factor_right, dxMass]
    rw [repairTotal] at repairCost
    have missingCost := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left missingBound cap0
    have costSplit :
        (fun i j => (gThin i j + gRepair i j) * K i j) =
        fun i j => gThin i j*K i j + gRepair i j*K i j := by
      funext i j
      grind
    rw [costSplit, total_add]
    grind

/-- The normalized three-term cost is at most six. The three right-hand
factors have respective bounds 2, 1/2, 1/2. This is the coefficient of excess. -/
theorem normalized_triangle_cost (a b c u v w : R)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2) (hc : 0 ≤ c ∧ c ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 2) (hv : 0 ≤ v ∧ 2*v ≤ 1) (hw : 0 ≤ w ∧ 2*w ≤ 1) :
    0 ≤ a*u+b*v+c*w ∧ a*u+b*v+c*w ≤ 6 := by
  have nu := Lean.Grind.OrderedRing.mul_nonneg ha.1 hu.1
  have nv := Lean.Grind.OrderedRing.mul_nonneg hb.1 hv.1
  have nw := Lean.Grind.OrderedRing.mul_nonneg hc.1 hw.1
  have au := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right ha.2 hu.1
  have bv := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hb.2 hv.1
  have cw := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hc.2 hw.1
  grind

private theorem retention_ratio (u w : R) (hw : 0 ≤ w) (hwu : w ≤ u) :
    0 ≤ w/u ∧ w/u ≤ 1 ∧ u*(w/u) = w := by
  have hu : 0 ≤ u := by grind
  have hn := inverse_nonnegative u hu
  rw [Lean.Grind.Field.div_eq_mul_inv]
  refine ⟨Lean.Grind.OrderedRing.mul_nonneg hw hn, ?_, ?_⟩
  · by_cases zero : u = 0
    · rw [zero, Lean.Grind.Field.inv_zero, Lean.Grind.Semiring.mul_zero]
      have hOne := Lean.Grind.OrderedRing.zero_lt_one (R := R)
      grind
    · have hmul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hwu hn
      rwa [Lean.Grind.Field.mul_inv_cancel zero] at hmul
  · by_cases zero : u = 0
    · grind
    · have cancel := Lean.Grind.Field.mul_inv_cancel zero
      grind

/-- The checker may use an upper histogram and pay six times the excess.
This statement chooses retentions by exact ratios, including zero bins. -/
theorem coupled_transport_fee_six {α : Type} (g : α → α → R) (xs : List α) (u w : α → R)
    (g0 : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ g i j)
    (targets : ∀ i ∈ xs, 0 ≤ w i ∧ w i ≤ u i)
    (rowUpper : ∀ i ∈ xs, rows g xs i = u i)
    (colUpper : ∀ j ∈ xs, cols g xs j = u j) :
    ∃ plan : α → α → R,
      (∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ plan i j) ∧
      (∀ i ∈ xs, rows plan xs i = w i) ∧
      (∀ j ∈ xs, cols plan xs j = w j) ∧
      (∀ K : α → α → R, (∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ K i j ∧ K i j ≤ 6) →
        total (fun i j => plan i j * K i j) xs xs ≤
          total (fun i j => g i j * K i j) xs xs + 6*(sumOn u xs - sumOn w xs)) := by
  let retention := fun i => w i / u i
  have ret (i : α) (hi : i ∈ xs) :=
    retention_ratio (u i) (w i) (targets i hi).1 (targets i hi).2
  have row (i : α) (hi : i ∈ xs) : rows g xs i * retention i = w i := by
    rw [rowUpper i hi]
    exact (ret i hi).2.2
  have col (j : α) (hj : j ∈ xs) : cols g xs j * retention j = w j := by
    rw [colUpper j hj]
    exact (ret j hj).2.2
  obtain ⟨plan, nonnegative, rowsOk, colsOk, bound⟩ := complete_thinned_transport g xs retention w g0
    (fun i hi => (ret i hi).1) (fun i hi => (ret i hi).2.1) row col
  have totalUpper : total g xs xs = sumOn u xs := sum_congr_on _ _ xs rowUpper
  refine ⟨plan, nonnegative, rowsOk, colsOk, ?_⟩
  intro K hK
  have hOne := Lean.Grind.OrderedRing.zero_lt_one (R := R)
  have cap0 : (0 : R) ≤ 6 := by grind
  have h := bound K 6 cap0 hK
  simpa only [totalUpper] using h

private theorem square_nonnegative (s : R) : 0 ≤ s^2 := by
  by_cases sg : 0 ≤ s
  · have h := Lean.Grind.OrderedRing.mul_nonneg sg sg
    grind
  · have sn : 0 ≤ -s := by grind
    have h := Lean.Grind.OrderedRing.mul_nonneg sn sn
    grind

/-- This is the algebraic part of the rational oscillatory bound. If t=u²
and d=1-cos u, the two hypotheses follow from the real cosine bounds. -/
theorem rational_cosine_cap (t d : R) (ht : 0 ≤ t) (two : d ≤ 2)
    (taylor : 720*d ≤ 360*t - 30*t^2 + t^3) :
    d*(12+t) ≤ 6*t := by
  by_cases long : 6 ≤ t
  · have hp : 0 ≤ 12+t := by grind
    have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right two hp
    grind
  · have hT : 0 ≤ 12+t := by grind
    have hPoly := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right taylor hT
    have square := square_nonnegative t
    have surplus := Lean.Grind.OrderedRing.mul_nonneg square (show 0 ≤ 18-t by grind)
    -- The dimensionless quadratic factor in the remainder is positive.
    have exactFactor :
      (360*t - 30*t^2 + t^3)*(12+t) = 4320*t - t^3*(18-t) := by
      grind
    have tSurplus := Lean.Grind.OrderedRing.mul_nonneg surplus ht
    grind

def rationalPsi (a b x : R) : R := x / (a+b*x)

/-- Exact Jensen deficit for the rational part of the oscillatory majorant. -/
theorem rational_psi_jensen_gap (a b x y k : R)
    (hx : a+b*x ≠ 0) (hy : a+b*y ≠ 0)
    (hm : a+b*(k*x+(1-k)*y) ≠ 0) :
    rationalPsi a b (k*x+(1-k)*y) -
      (k*rationalPsi a b x + (1-k)*rationalPsi a b y) =
      a*b*k*(1-k)*(x-y)^2 /
        ((a+b*(k*x+(1-k)*y))*(a+b*x)*(a+b*y)) := by
  simp only [rationalPsi, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
  grind

omit [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] in
private theorem positive_ne_zero (u : R) (positive : 0 < u) : u ≠ 0 := by
  intro eq
  have h : (0 : R) < 0 := eq ▸ positive
  exact Std.lt_irrefl h

/-- The rational part is concave in the squared leg length. -/
theorem rational_psi_jensen (a b x y k : R)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) :
    k*rationalPsi a b x + (1-k)*rationalPsi a b y ≤ rationalPsi a b (k*x+(1-k)*y) := by
  have h1 : 0 ≤ 1-k := by grind
  have hz : 0 ≤ k*x+(1-k)*y := by
    have hL := Lean.Grind.OrderedRing.mul_nonneg hk hx
    have hR := Lean.Grind.OrderedRing.mul_nonneg h1 hy
    grind
  have pos (z : R) (hz : 0 ≤ z) : 0 < a+b*z := by
    have h := Lean.Grind.OrderedRing.mul_nonneg hb hz
    grind
  have hDx := pos x hx
  have hDy := pos y hy
  have hDm := pos (k*x+(1-k)*y) hz
  have identity := rational_psi_jensen_gap a b x y k
    (positive_ne_zero _ hDx) (positive_ne_zero _ hDy) (positive_ne_zero _ hDm)
  have numerator : 0 ≤ a*b*k*(1-k)*(x-y)^2 :=
    Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg
      (Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg
      (by grind) hb) hk) h1) (square_nonnegative (x-y))
  have denominator : 0 ≤ (a+b*(k*x+(1-k)*y))*(a+b*x)*(a+b*y) :=
    Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg
      (by grind) (by grind)) (by grind)
  have gap : 0 ≤ a*b*k*(1-k)*(x-y)^2 /
        ((a+b*(k*x+(1-k)*y))*(a+b*x)*(a+b*y)) := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    exact Lean.Grind.OrderedRing.mul_nonneg numerator (inverse_nonnegative _ denominator)
  rw [← identity] at gap
  grind

/-- Clipping the concave majorant at a constant preserves the Jensen inequality.
A lower input to either branch remains below both bounds on the averaged output. -/
theorem clipped_psi_jensen (a b x y k cap lowX lowY : R)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (bx : lowX ≤ cap ∧ lowX ≤ rationalPsi a b x)
    (by' : lowY ≤ cap ∧ lowY ≤ rationalPsi a b y) :
    k*lowX+(1-k)*lowY ≤ cap ∧
      k*lowX+(1-k)*lowY ≤ rationalPsi a b (k*x+(1-k)*y) := by
  have h1 : 0 ≤ 1-k := by grind
  have hCapX := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left bx.1 hk
  have hCapY := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left by'.1 h1
  have hRatX := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left bx.2 hk
  have hRatY := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left by'.2 h1
  have hJ := rational_psi_jensen a b x y k ha hb hx hy hk hk1
  grind

end OrderedField
def chordFold (s : Int) : Int := (3*s+2)/10

/-- There are at most .3 times the length plus one endpoint jump. -/
theorem wide_fold_jump_count (s t : Int) :
    10*(chordFold (t+1)-chordFold s) ≤ 3*(t+1-s)+10 := by
  unfold chordFold
  omega

/-- Exactly one residue class produces the four-site run counted as exceptional. -/
theorem wide_long_start_residue (s : Int) :
    (chordFold (s-1) < chordFold s ∧ chordFold (s+3) = chordFold s) ↔ s%10 = 6 := by
  unfold chordFold
  omega

/-- Distinct exceptional starts are separated by at least ten sites. -/
theorem wide_long_start_spacing (s t : Int) (ordered : s < t)
    (hs : chordFold (s-1) < chordFold s ∧ chordFold (s+3) = chordFold s)
    (ht : chordFold (t-1) < chordFold t ∧ chordFold (t+3) = chordFold t) : 10 ≤ t-s := by
  have sResidue := (wide_long_start_residue s).mp hs
  have tResidue := (wide_long_start_residue t).mp ht
  omega

def widthB (h j : Nat) (wide : Bool) : Nat :=
  2*(h - if wide then (3*(j-1)+2)/10 else (j-1)/3)

def widthN (h j : Nat) : Nat := 2*(2*h+1)-2*j

def widthA (h j : Nat) (wide : Bool) : Nat := widthN h j - widthB h j wide

/-- Both finite-width split rules satisfy the geometric side bounds exactly. -/
theorem finite_split_geometry (h j : Nat) (wide : Bool) (positive : 1 ≤ j) (upper : j ≤ h) :
    0 < widthA h j wide ∧ 0 < widthB h j wide ∧
    widthA h j wide ≤ 2*h+1 ∧ widthB h j wide ≤ 2*h+1 ∧
    widthA h j wide + widthB h j wide = widthN h j ∧ widthN h j ≤ 2*(2*h+1) := by
  cases wide <;> simp only [widthA, widthB, widthN, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- The continuum midpoint geometry also has normalized sides at most one and two. -/
theorem panel_split_geometry (u i : Nat) (inside : i < u) :
    let d := 20*u
    let j := 2*i+1
    let a := d-7*j
    let b := d-3*j
    let n := 2*d-10*j
    0 < a ∧ 0 < b ∧ a ≤ d ∧ b ≤ d ∧ a+b=n ∧ n ≤ 2*d := by
  dsimp
  omega

private def momentNumerator (h l power : Nat) : Int :=
  let d : Int := 2*(h : Int)+1
  let x : Int := 2*(l : Int)
  let a : Int := 2*((min h ((3*l-1)/2) : Nat) : Int)+1
  let b : Int := 2*((min h (3*l) : Nat) : Int)+1
  (d+x)^power - d^power + 2*(x+1)^power + 2*(x-1)^power - 2 - a^power - b^power

private theorem finite_moment_certificate :
    (List.range 30).all (fun hIdx =>
      let h := hIdx + 2
      (List.range (h-1)).all (fun lIdx =>
        let l := lIdx + 1
        decide (momentNumerator h l 2 < 0 → 3 ≤ h ∧
          0 < 37*momentNumerator h l 2*(2*(h : Int)+1)^2 + 8*momentNumerator h l 4))) = true := by
  decide

/-- Rechecks the finite small-width moment signs with exact integer arithmetic.
Multiplying the rational comparison by 250*(2h+1)^4 gives the expression here. -/
theorem finite_small_width_moments (h l : Nat) (hMin : 2 ≤ h) (hMax : h < 32)
    (lMin : 1 ≤ l) (lMax : l < h) (negative : momentNumerator h l 2 < 0) :
    3 ≤ h ∧ 0 < 37*momentNumerator h l 2*(2*(h : Int)+1)^2 + 8*momentNumerator h l 4 := by
  have hCert := List.all_eq_true.mp finite_moment_certificate (h-2) (List.mem_range.mpr (by omega))
  have hEq : h-2+2=h := by omega
  simp only [hEq] at hCert
  have lCert := List.all_eq_true.mp hCert (l-1) (List.mem_range.mpr (by omega))
  have lEq : l-1+1=l := by omega
  simp only [lEq] at lCert
  exact of_decide_eq_true lCert negative

/-- Integer scales keep the nonnegative dot products in the exact binary64 range. -/
theorem exact_product_scales :
    (10 : Nat)*10^7=10^8 ∧ (100 : Nat)*10^6=10^8 ∧
    (8 : Nat)*10^7*10^8 < 2^53 ∧ (32 : Nat)*10^6*10^8 < 2^53 := by
  decide

end TransportChecks

#print axioms TransportChecks.coupled_side_displacement
#print axioms TransportChecks.opposite_quantile_marginals
#print axioms TransportChecks.sum_congr_on
#print axioms TransportChecks.sum_add
#print axioms TransportChecks.sum_sub
#print axioms TransportChecks.sum_factor_left
#print axioms TransportChecks.sum_factor_right
#print axioms TransportChecks.sum_zero
#print axioms TransportChecks.sum_swap
#print axioms TransportChecks.total_by_columns
#print axioms TransportChecks.total_add
#print axioms TransportChecks.coupled_projection_x
#print axioms TransportChecks.coupled_projection_y
#print axioms TransportChecks.coupled_mixed_difference
#print axioms TransportChecks.sum_mono_on
#print axioms TransportChecks.sum_nonnegative_on
#print axioms TransportChecks.sum_zero_entry
#print axioms TransportChecks.total_mono_on
#print axioms TransportChecks.total_sub
#print axioms TransportChecks.retention_product
#print axioms TransportChecks.thinning_mass_lower
#print axioms TransportChecks.repair_marginals
#print axioms TransportChecks.complete_thinned_transport
#print axioms TransportChecks.normalized_triangle_cost
#print axioms TransportChecks.coupled_transport_fee_six
#print axioms TransportChecks.rational_cosine_cap
#print axioms TransportChecks.rational_psi_jensen_gap
#print axioms TransportChecks.rational_psi_jensen
#print axioms TransportChecks.clipped_psi_jensen
#print axioms TransportChecks.wide_fold_jump_count
#print axioms TransportChecks.wide_long_start_residue
#print axioms TransportChecks.wide_long_start_spacing
#print axioms TransportChecks.finite_split_geometry
#print axioms TransportChecks.panel_split_geometry
#print axioms TransportChecks.finite_small_width_moments
#print axioms TransportChecks.exact_product_scales
