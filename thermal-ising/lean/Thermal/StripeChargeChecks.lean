import Std

namespace StripeChargeChecks

/-- The four adjacent spins of an oriented plaquette. The two flags select a corner. -/
abbrev oppCorner (f : Nat → Nat → Bool) (x y : Nat) (right top : Bool) : Prop :=
  let i := x + right.toNat
  let j := y + top.toNat
  f i j ≠ f (x + (!right).toNat) j ∧ f i j ≠ f i (y + (!top).toNat)

/-- Only three relative quadrants can receive a charge from the construction. -/
inductive Admissible (r s : Nat) : Nat → Nat → Bool → Bool → Prop
  | own (x y : Nat) (hx : x < r) (hy : y < s) : Admissible r s x y false false
  | horizontal (x y : Nat) (hx : x < r) (hy : y + 1 < s) : Admissible r s x y true false
  | vertical (x y : Nat) (hx : x + 1 < r) (hy : y < s) : Admissible r s x y false true

private theorem first_failure (P : Nat → Prop) [DecidablePred P] (h0 : P 0) (n : Nat) :
    (∀ k, k ≤ n → P k) ∨ (∃ k, k < n ∧ P k ∧ ¬ P (k + 1)) := by
  induction n with
  | zero =>
    left
    intro k hk
    have : k = 0 := by omega
    exact this ▸ h0
  | succ n ih =>
    rcases ih with good | ⟨k, hk, hgood, hbad⟩
    · by_cases final : P (n + 1)
      · left
        intro k hk
        by_cases hEq : k = n + 1
        · exact hEq ▸ final
        · exact good k (by omega)
      · exact Or.inr ⟨n, by omega, good n (by omega), final⟩
    · exact Or.inr ⟨k, by omega, hgood, hbad⟩

/-- A failed vertical trace supplies a bottom corner with two opposite neighbors. -/
private theorem column_trace_break
    (a b c d v : Bool) (ha : a = v) (hb : b ≠ v) (fail : ¬(c = v ∧ d ≠ v)) :
    (a ≠ b ∧ a ≠ c) ∨ (b ≠ a ∧ b ≠ d) := by
  revert ha hb fail
  cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> decide

/-- The same calculation for a failed horizontal trace. -/
private theorem row_trace_break
    (a b c d v : Bool) (ha : a = v) (hc : c ≠ v) (fail : ¬(b = v ∧ d ≠ v)) :
    (a ≠ b ∧ a ≠ c) ∨ (c ≠ d ∧ c ≠ a) := by
  revert ha hc fail
  cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> decide

/-- The first-break construction at oriented nonnegative coordinates.
The four edge hypotheses say the last adjacent pair on each initial ray changes sign. -/
theorem rectangle_charge (f : Nat → Nat → Bool) (r s a b : Nat)
    (ha : a < r) (hb : b < s)
    (xBefore : f a 0 = f 0 0) (xAfter : f (a + 1) 0 ≠ f 0 0)
    (yBefore : f 0 b = f 0 0) (yAfter : f 0 (b + 1) ≠ f 0 0) :
    ∃ x y right top, Admissible r s x y right top ∧ oppCorner f x y right top := by
  let vertical := fun t => f a t = f 0 0 ∧ f (a + 1) t ≠ f 0 0
  let horizontal := fun t => f t b = f 0 0 ∧ f t (b + 1) ≠ f 0 0
  have dV : DecidablePred vertical := fun _ => inferInstanceAs (Decidable (_ ∧ _))
  have dH : DecidablePred horizontal := fun _ => inferInstanceAs (Decidable (_ ∧ _))
  rcases first_failure vertical ⟨xBefore, xAfter⟩ b with vGood | ⟨k, hk, v, fail⟩
  · rcases first_failure horizontal ⟨yBefore, yAfter⟩ a with hGood | ⟨k, hk, h, fail⟩
    · have hv := vGood b (Nat.le_refl b)
      have hh := hGood a (Nat.le_refl a)
      exact ⟨a, b, false, false, Admissible.own a b ha hb, by
        simpa [oppCorner, hv.1] using And.intro (Ne.symm hv.2) (Ne.symm hh.2)⟩
    · have hCases := row_trace_break _ _ _ _ _ h.1 h.2 fail
      cases hCases with
      | inl z =>
        exact ⟨k, b, false, false, Admissible.own k b (by omega) hb, by
          simpa [oppCorner] using z⟩
      | inr z =>
        exact ⟨k, b, false, true, Admissible.vertical k b (by omega) hb, by
          simpa [oppCorner] using z⟩
  · have vCases := column_trace_break _ _ _ _ _ v.1 v.2 fail
    cases vCases with
    | inl z =>
      exact ⟨a, k, false, false, Admissible.own a k ha (by omega), by
        simpa [oppCorner] using z⟩
    | inr z =>
      exact ⟨a, k, true, false, Admissible.horizontal a k ha (by omega), by
        simpa [oppCorner] using z⟩

/-- Number of twice-opposite corners. This is the sign-staggered plaquette count. -/
def oppCount (f : Nat → Nat → Bool) (x y : Nat) : Nat :=
  (if oppCorner f x y false false then 1 else 0) +
  (if oppCorner f x y true false then 1 else 0) +
  (if oppCorner f x y false true then 1 else 0) +
  (if oppCorner f x y true true then 1 else 0)

abbrev oppCornerZ (f : Int → Int → Bool) (x y : Int) (right top : Bool) : Prop :=
  let i := x + (right.toNat : Int)
  let j := y + (top.toNat : Int)
  f i j ≠ f (x + ((!right).toNat : Int)) j ∧ f i j ≠ f i (y + ((!top).toNat : Int))

def ray (o : Int) (negative : Bool) (k : Nat) : Int :=
  if negative then o - (k : Int) else o + (k : Int)

def base (o : Int) (negative : Bool) (offset : Nat) : Int :=
  if negative then o - (offset : Int) - 1 else o + (offset : Int)

def physicalSide (negative far : Bool) : Bool :=
  if negative then !far else far

private theorem physical_side_neg (negative far : Bool) :
    physicalSide negative (!far) = !(physicalSide negative far) := by
  cases negative <;> cases far <;> decide

private theorem ray_eq_base_corner (o : Int) (negative far : Bool) (offset : Nat) :
    ray o negative (offset + far.toNat) =
      base o negative offset + ((physicalSide negative far).toNat : Int) := by
  cases negative <;> cases far <;> simp [ray, base, physicalSide, Bool.toNat] <;> omega

private theorem first_opposite (f : Nat → Bool) (r : Nat)
    (h : ∃ n, n < r ∧ f (n + 1) ≠ f 0) :
    ∃ a, a < r ∧ f a = f 0 ∧ f (a + 1) ≠ f 0 := by
  obtain ⟨n, hn, neq⟩ := h
  rcases first_failure (fun a => f a = f 0) rfl (n + 1) with good | ⟨k, hk, pre, post⟩
  · exact False.elim (neq (good (n + 1) (Nat.le_refl _)))
  · exact ⟨k, by omega, pre, post⟩

/-- The first-break charge works for each choice of positive or negative rays. -/
theorem four_direction_charge (f : Int → Int → Bool) (u v : Int)
    (negX negY : Bool) (r s : Nat)
    (hx : ∃ n, n < r ∧ f (ray u negX (n + 1)) (ray v negY 0) ≠ f (ray u negX 0) (ray v negY 0))
    (hy : ∃ n, n < s ∧ f (ray u negX 0) (ray v negY (n + 1)) ≠ f (ray u negX 0) (ray v negY 0)) :
    ∃ x y right top, Admissible r s x y right top ∧
      oppCornerZ f (base u negX x) (base v negY y) (physicalSide negX right) (physicalSide negY top) := by
  let oriented := fun a b => f (ray u negX a) (ray v negY b)
  obtain ⟨a, ha, xPre, xPost⟩ := first_opposite (fun a => oriented a 0) r hx
  obtain ⟨b, hb, yPre, yPost⟩ := first_opposite (fun b => oriented 0 b) s hy
  obtain ⟨x, y, right, top, admiss, h⟩ := rectangle_charge oriented r s a b ha hb xPre xPost yPre yPost
  refine ⟨x, y, right, top, admiss, ?_⟩
  simpa [oppCorner, oppCornerZ, oriented, ray_eq_base_corner, physical_side_neg] using h

/-- For a specified plaquette and physical corner, an offset and an own/adjacent flag fix the origin. -/
def recoverOrigin (plaquetteBase : Int) (physicalCorner adjacent : Bool) (offset : Nat) : Int :=
  if physicalSide physicalCorner adjacent then plaquetteBase + 1 + (offset : Int)
  else plaquetteBase - (offset : Int)

theorem recovered_origin (o : Int) (negative adjacent : Bool) (offset : Nat) :
    recoverOrigin (base o negative offset) (physicalSide negative adjacent) adjacent offset = o := by
  cases negative <;> cases adjacent <;> simp [recoverOrigin, base, physicalSide] <;> omega

/-- The two possible half-axes lie on opposite sides of the plaquette midpoint. -/
theorem recovered_origin_unique (b : Int) (c a₁ a₂ : Bool) (k₁ k₂ : Nat)
    (h : recoverOrigin b c a₁ k₁ = recoverOrigin b c a₂ k₂) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  cases c <;> cases a₁ <;> cases a₂ <;> simp [recoverOrigin, physicalSide] at h ⊢ <;> omega

theorem recovered_plaquette_unique (b₁ b₂ : Int) (c a : Bool) (k : Nat)
    (h : recoverOrigin b₁ c a k = recoverOrigin b₂ c a k) : b₁ = b₂ := by
  cases c <;> cases a <;> simp [recoverOrigin, physicalSide] at h <;> omega

private def offsetRectangle (r s : Nat) (right top : Bool) : List (Nat × Nat × Bool × Bool) :=
  (List.range r).flatMap (fun x => (List.range s).map (fun y => (x, y, right, top)))

def allowedOffsets (r s : Nat) : List (Nat × Nat × Bool × Bool) :=
  offsetRectangle r s false false ++ offsetRectangle r (s - 1) true false ++
    offsetRectangle (r - 1) s false true

private theorem all_rectangle_offsets (r s x y : Nat) (right top : Bool) (hx : x < r) (hy : y < s) :
    (x, y, right, top) ∈ offsetRectangle r s right top :=
  List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩⟩

theorem all_admissible_offsets (r s x y : Nat) (right top : Bool)
    (h : Admissible r s x y right top) : (x, y, right, top) ∈ allowedOffsets r s := by
  cases h with
  | own hx hy =>
    simp [allowedOffsets, all_rectangle_offsets _ _ _ _ _ _ hx hy]
  | horizontal hx hy =>
    have hY : y < s - 1 := by omega
    simp [allowedOffsets, all_rectangle_offsets _ _ _ _ _ _ hx hY]
  | vertical hx hy =>
    have hX : x < r - 1 := by omega
    simp [allowedOffsets, all_rectangle_offsets _ _ _ _ _ _ hX hy]

private theorem length_rectangle_offsets (r s : Nat) (right top : Bool) :
    (offsetRectangle r s right top).length = r * s := by
  unfold offsetRectangle
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  have countConstant (l : List Nat) : (l.map (fun _ => s)).sum = l.length * s := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega
  rw [countConstant, List.length_range]

/-- The capacity of one specified charged corner, valid for all four orientations. -/
theorem allowed_offset_count (r s : Nat) :
    (allowedOffsets r s).length = r*s + r*(s - 1) + (r - 1)*s := by
  simp [allowedOffsets, length_rectangle_offsets, Nat.add_assoc]

private def spin (b : Bool) : Int := if b then 1 else -1

/-- Q²/4 counts the corners with two opposite neighbors on one plaquette. -/
theorem opposite_corner_count (f : Nat → Nat → Bool) (x y : Nat) :
    (spin (f x y) - spin (f (x + 1) y) - spin (f x (y + 1)) + spin (f (x + 1) (y + 1)))^2 =
      4 * (oppCount f x y : Int) := by
  cases fa : f x y <;> cases fb : f (x + 1) y <;> cases fc : f x (y + 1) <;>
    cases fd : f (x + 1) (y + 1) <;> simp [spin, oppCount, oppCorner, fa, fb, fc, fd]

inductive Proximity
  | none | withinTwo | withinOne
  deriving DecidableEq

def runProximity (len i : Nat) : Proximity :=
  let distance := min (i + 1) (len - i)
  if distance = 1 then .withinOne else if distance = 2 then .withinTwo else .none

def oneIndicator {R : Type} [Lean.Grind.Field R] (q : Proximity) : R :=
  if q = .withinOne then 1 else 0

def twoIndicator {R : Type} [Lean.Grind.Field R] (q : Proximity) : R :=
  if q ≠ .none then 1 else 0

def siteWeight {R : Type} [Lean.Grind.Field R] (eta : R) (q : Proximity) : R :=
  match q with
  | .none => 0
  | .withinTwo => eta
  | .withinOne => 1

section OrderedField

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- The nine h=1 overlap cases, with the two flags for each axis represented by one enum. -/
theorem weighted_overlap (eta : R) (etaHalf : eta + eta ≤ 1)
    (x y : Proximity) :
    siteWeight eta x + siteWeight eta y - 1 ≤
      (1 - 2 * eta) * (oneIndicator x * oneIndicator y) +
      eta * (oneIndicator x * twoIndicator y + twoIndicator x * oneIndicator y) := by
  cases x <;> cases y <;> simp [siteWeight, oneIndicator, twoIndicator] <;> grind

end OrderedField

/-- The two end sites, two immediately interior sites, and any farther sites of a long run. -/
theorem long_run_proximity (len i : Nat) (long : 4 ≤ len) (hi : i < len) :
    runProximity len i =
      if i = 0 ∨ i + 1 = len then .withinOne
      else if i = 1 ∨ i + 2 = len then .withinTwo
      else .none := by
  by_cases endpoint : i = 0 ∨ i + 1 = len
  · have distanceOne : min (i + 1) (len - i) = 1 := by omega
    simp [runProximity, endpoint, distanceOne]
  · have notOne : min (i + 1) (len - i) ≠ 1 := by omega
    by_cases nearEnd : i = 1 ∨ i + 2 = len
    · have distanceTwo : min (i + 1) (len - i) = 2 := by omega
      simp [runProximity, endpoint, distanceTwo, nearEnd]
    · have notTwo : min (i + 1) (len - i) ≠ 2 := by omega
      simp [runProximity, endpoint, notOne, notTwo, nearEnd]

/-- An h=1 run has these two end sites and two sites adjacent to the ends once its length reaches four. -/
theorem long_run_class_list (len : Nat) (long : 4 ≤ len) :
    (List.range len).map (runProximity len) =
      [.withinOne, .withinTwo] ++ (List.replicate (len - 4) .none ++ [.withinTwo, .withinOne]) := by
  apply List.ext_getElem
  · simp
    omega
  · intro i hi₁ hi₂
    rw [List.getElem_map, List.getElem_range]
    have hi : i < len := by simpa using hi₁
    rw [long_run_proximity len i long hi]
    by_cases left : i < 2
    · rw [List.getElem_append_left (by simpa using left)]
      have edge : i = 0 ∨ i = 1 := by omega
      rcases edge with zero | one
      · simp [zero]
      · simp [one]
        omega
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt left)]
      have hn : 2 ≤ i := by omega
      by_cases middle : i - 2 < len - 4
      · rw [List.getElem_append_left (by simpa using middle)]
        simp
        split <;> (try split) <;> first | rfl | omega
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt middle)]
        have hLast : i = len - 2 ∨ i = len - 1 := by omega
        rcases hLast with near | last
        · have hIndex : i - 2 - (len - 4) = 0 := by omega
          have notEnd : ¬ (i = 0 ∨ i + 1 = len) := by omega
          have nearEnd : i = 1 ∨ i + 2 = len := by omega
          simp [hIndex, notEnd, nearEnd]
        · have hIndex : i - 2 - (len - 4) = 1 := by omega
          have ending : i = 0 ∨ i + 1 = len := by omega
          simp [hIndex, ending]

/-- Runs of lengths one and two have only endpoints, and length three has one interior site. -/
theorem short_run_class_lists :
    (List.range 1).map (runProximity 1) = [.withinOne] ∧
    (List.range 2).map (runProximity 2) = [.withinOne, .withinOne] ∧
    (List.range 3).map (runProximity 3) = [.withinOne, .withinTwo, .withinOne] := by
  decide

/-- The h=1 weighted run bound has exactly two contributions of each positive type in a long run. -/
theorem long_run_total_weight {R : Type} [Lean.Grind.Field R]
    (eta : R) (len : Nat) (long : 4 ≤ len) :
    ((List.range len).map (fun i => siteWeight eta (runProximity len i))).sum = 2 + 2 * eta := by
  change ((List.range len).map (siteWeight eta ∘ runProximity len)).sum = _
  rw [← List.map_map, long_run_class_list len long]
  have zeroMiddle (k : Nat) : ((List.replicate k Proximity.none).map (siteWeight eta)).sum = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]
      change (0 : R) + 0 = 0
      grind
  letI : Std.Associative (fun a b : R => a + b) :=
    ⟨Lean.Grind.Semiring.add_assoc⟩
  letI : Std.LeftIdentity (fun a b : R => a + b) 0 := ⟨⟩
  letI : Std.LawfulLeftIdentity (fun a b : R => a + b) 0 :=
    ⟨fun a => by grind⟩
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, zeroMiddle]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, siteWeight]
  grind

/-- The charge capacities at radii 1 and 2 produce the h=1 overlap coefficient. -/
theorem weighted_charge_coefficient {R : Type} [Lean.Grind.Field R]
    (eta : R) (hFour : (4 : R) ≠ 0) :
    (1 - 2 * eta) / 4 + eta * (3 / 4 + 3 / 4) = 1 / 4 + eta := by
  grind

/-- The six rational comparisons used for the p=6 normalized margins. -/
theorem normalized_margin_constants :
    (1 / 24 : Rat) < 891 / 20000 ∧
    (5427 / 3125 : Rat) < 2 ∧
    (7678241498887 / 3255144954750 : Rat) < 236 / 100 ∧
    (1593 / 400 : Rat) < 4 ∧
    (2435107 / 1555200 : Rat) < 157 / 100 ∧
    (28969 / 12150 : Rat) < 239 / 100 := by
  grind

end StripeChargeChecks

#print axioms StripeChargeChecks.rectangle_charge
#print axioms StripeChargeChecks.four_direction_charge
#print axioms StripeChargeChecks.recovered_origin
#print axioms StripeChargeChecks.recovered_origin_unique
#print axioms StripeChargeChecks.recovered_plaquette_unique
#print axioms StripeChargeChecks.all_admissible_offsets
#print axioms StripeChargeChecks.allowed_offset_count
#print axioms StripeChargeChecks.opposite_corner_count
#print axioms StripeChargeChecks.weighted_overlap
#print axioms StripeChargeChecks.long_run_proximity
#print axioms StripeChargeChecks.long_run_class_list
#print axioms StripeChargeChecks.short_run_class_lists
#print axioms StripeChargeChecks.long_run_total_weight
#print axioms StripeChargeChecks.weighted_charge_coefficient
#print axioms StripeChargeChecks.normalized_margin_constants
