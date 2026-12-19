import Std

/-!
Finite and algebraic components of the Hermite triangle certificate.
The analytic spectral inequality and its real interval evaluation are outside
the scope of this file.
-/

namespace HermiteTriangleChecks

def spin (s : Bool) : Int := if s then 1 else -1

/-- The three-spin triangle inequality at one configuration. -/
theorem planar_triangle (a b c : Bool) :
    0 ≤ 1 + spin a * spin b + spin a * spin c + spin b * spin c := by
  cases a <;> cases b <;> cases c <;> decide

/-- The two-bond axial inequality at one configuration. -/
theorem axial_triangle (a b c : Bool) :
    0 ≤ 1 - spin a * spin b - spin b * spin c + spin a * spin c := by
  cases a <;> cases b <;> cases c <;> decide

theorem axial_factor (a b c : Bool) :
    1 - spin a * spin b - spin b * spin c + spin a * spin c =
      (1 - spin a * spin b) * (1 - spin b * spin c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Each of the original and reflected planar triangles is nonnegative. -/
theorem reflected_triangle_sum (a b c b' c' : Bool) :
    0 ≤
      2 + (spin a * spin b + spin a * spin b') +
      (spin a * spin c + spin a * spin c') +
      (spin b * spin c + spin b' * spin c') := by
  have h := planar_triangle a b c
  have h' := planar_triangle a b' c'
  omega

def splitB (h n : Nat) : Nat := h - (2 * h - n) / 4

def splitA (h n : Nat) : Nat := n - splitB h n

/-- The sides selected by the script have the prescribed sum and stay inside the width. -/
theorem balanced_split (h n : Nat) (lower : h < n) (upper : n ≤ 2*h) :
    1 ≤ splitA h n ∧ splitA h n ≤ splitB h n ∧ splitB h n ≤ h ∧
      splitA h n + splitB h n = n := by
  unfold splitA splitB
  omega

/-- With k=2h-n, the two high-mode side assignments occupy exact initial intervals in k. -/
theorem side_assignment_ranges (h j k : Nat) (kInside : k < h) (jInside : j ≤ h) :
    (j ≤ splitA h (2*h-k) ↔ k < (4*(h+1-j)-1)/3) ∧
    (j ≤ splitB h (2*h-k) ↔ k < 4*(h+1-j)) := by
  unfold splitA splitB
  omega

private theorem prefix_count (cap h : Nat) :
    ((List.range h).filter (fun k => decide (k < cap))).length = min h cap := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hSmall : h < cap
    · have hSmall' : h + 1 ≤ cap := by omega
      simp [hSmall, Nat.min_eq_left (Nat.le_of_lt hSmall), Nat.min_eq_left hSmall']
    · have hBig' : cap ≤ h + 1 := by omega
      simp [hSmall, Nat.min_eq_right (Nat.le_of_not_gt hSmall), Nat.min_eq_right hBig']

/-- Cardinalities of the two capped assignment ranges in the coefficient balance. -/
theorem side_assignment_counts (h j : Nat) (hInside : j ≤ h) :
    ((List.range h).filter (fun k => decide (j ≤ splitA h (2*h-k)))).length =
      min h ((4*(h+1-j)-1)/3) ∧
    ((List.range h).filter (fun k => decide (j ≤ splitB h (2*h-k)))).length =
      min h (4*(h+1-j)) := by
  constructor
  · have filt : (List.range h).filter (fun k => decide (j ≤ splitA h (2*h-k))) =
        (List.range h).filter (fun k => decide (k < (4*(h+1-j)-1)/3)) := by
      apply List.filter_congr
      intro k member
      simp only [(side_assignment_ranges h j k (List.mem_range.mp member) hInside).1]
    rw [filt, prefix_count]
  · have filt : (List.range h).filter (fun k => decide (j ≤ splitB h (2*h-k))) =
        (List.range h).filter (fun k => decide (k < 4*(h+1-j))) := by
      apply List.filter_congr
      intro k member
      simp only [(side_assignment_ranges h j k (List.mem_range.mp member) hInside).2]
    rw [filt, prefix_count]

def distanceToPeriod (m n : Nat) : Nat :=
  let r := n % (2*m)
  min r (2*m-r)

theorem distance_below_width (m n : Nat) (positive : 0 < m) (small : n ≤ m) :
    distanceToPeriod m n = n := by
  have hlt : n < 2*m := by omega
  unfold distanceToPeriod
  rw [Nat.mod_eq_of_lt hlt]
  exact Nat.min_eq_left (by omega)

theorem distance_above_width (m n : Nat) (_positive : 0 < m)
    (lower : m ≤ n) (upper : n ≤ 2*m) :
    distanceToPeriod m n = 2*m-n := by
  by_cases endpoint : n = 2*m
  · subst n
    simp [distanceToPeriod]
  · have hlt : n < 2*m := by omega
    unfold distanceToPeriod
    rw [Nat.mod_eq_of_lt hlt]
    exact Nat.min_eq_right (by omega)

/-- The side distances in a projected triangle add to one full wavelength. -/
theorem triangle_distance_total (h n m : Nat) (low : h < n) (high : n ≤ 2*h)
    (width : m = h ∨ m = h + 1) :
    distanceToPeriod m (splitA h n) + distanceToPeriod m (splitB h n) +
      distanceToPeriod m n = 2*m := by
  have ⟨ha, hab, hb, hsum⟩ := balanced_split h n low high
  have ⟨hm, hmH, hmN⟩ : 0 < m ∧ h ≤ m ∧ m ≤ n := by rcases width with hw | hw <;> omega
  rw [distance_below_width m _ hm (by omega), distance_below_width m _ hm (by omega),
    distance_above_width m n hm hmN (by omega), hsum]
  omega

theorem axial_distance_total (m j : Nat) (lower : 2 ≤ j) (upper : j ≤ m) :
    distanceToPeriod m 1 + distanceToPeriod m (j-1) = distanceToPeriod m j := by
  rw [distance_below_width m 1 (by omega) (by omega),
    distance_below_width m (j-1) (by omega) (by omega),
    distance_below_width m j (by omega) upper]
  omega

/-- The odd numerator frequencies of consecutive widths cannot coincide in [0,π]. -/
theorem consecutive_nodes_disjoint (h k l : Nat) (positive : 0 < h)
    (hk : k ≤ h) (kOdd : k % 2 = 1) (lOdd : l % 2 = 1) :
    (h+1)*k ≠ h*l := by
  intro equal
  have expanded : h*k+k = h*l := by simpa only [Nat.add_mul, Nat.one_mul] using equal
  have modEqual := congrArg (fun x => x % h) expanded
  have zeroMod : k % h = 0 := by
    simpa only [Nat.add_mod (h*k) k h, Nat.mul_mod_right, Nat.mul_mod_left, Nat.zero_add,
      Nat.mod_mod] using modEqual
  have kIsH : k = h := by
    by_cases lt : k < h
    · rw [Nat.mod_eq_of_lt lt] at zeroMod
      omega
    · omega
  have lIsNext : l = h + 1 := by
    subst k
    rw [Nat.mul_comm (h+1) h] at equal
    exact Nat.eq_of_mul_eq_mul_left positive equal.symm
  omega

/-- Exactly one of the two widths contributes the endpoint π, so the total Hermite multiplicity is 2h+1. -/
theorem consecutive_node_multiplicity (h : Nat) :
    2 * ((h+1)/2 + (h+2)/2) - (h % 2 + (h+1) % 2) = 2*h+1 ∧
    h % 2 + (h+1) % 2 = 1 := by
  omega

section Projection

variable {R : Type} [Lean.Grind.Field R]

/-- A projected planar triangle has three Fourier frequencies a, b, and a+b. -/
structure ProjectedTriangle (R : Type) where
  a : Nat
  b : Nat
  weight : R

private def atFrequency (k target : Nat) (w : R) : R :=
  if k = target then w else 0

private def fromFrequency (k target : Nat) (w : R) : R :=
  if target ≤ k then w else 0

private theorem difference_at_frequency (k j : Nat) (w : R) :
    fromFrequency k j w - fromFrequency k (j + 1) w = atFrequency k j w := by
  unfold fromFrequency atFrequency
  split <;> split <;> split <;> first | grind | omega

/-- Mass contributed by triangle sides at this coefficient, with multiplicity. -/
def sideMass (j : Nat) : List (ProjectedTriangle R) → R
  | [] => 0
  | t :: ts => atFrequency t.a j t.weight + atFrequency t.b j t.weight + sideMass j ts

/-- Mass of triangle sides at or above this coefficient, with multiplicity. -/
def sideTail (j : Nat) : List (ProjectedTriangle R) → R
  | [] => 0
  | t :: ts => fromFrequency t.a j t.weight + fromFrequency t.b j t.weight + sideTail j ts

theorem side_tail_difference (j : Nat) (triangles : List (ProjectedTriangle R)) :
    sideTail j triangles - sideTail (j + 1) triangles = sideMass j triangles := by
  induction triangles with
  | nil => simp only [sideTail, sideMass]; grind
  | cons t ts ih =>
    simp only [sideTail, sideMass]
    have ha := difference_at_frequency t.a j t.weight
    have hb := difference_at_frequency t.b j t.weight
    grind

def consecutiveMass (mass : Nat → R) (start : Nat) : Nat → R
  | 0 => 0
  | count + 1 => mass start + consecutiveMass mass (start + 1) count

/-- The weight of the axial inequality at lag j. -/
def axialWeight (mass : Nat → R) (h j : Nat) (triangles : List (ProjectedTriangle R)) : R :=
  consecutiveMass mass j (h + 1 - j) - sideTail j triangles

/-- The exact finite telescoping that matches every projected low Fourier coefficient. -/
theorem low_frequency_match (mass : Nat → R) (h j : Nat)
    (triangles : List (ProjectedTriangle R)) (inside : j ≤ h) :
    sideMass j triangles + (axialWeight mass h j triangles - axialWeight mass h (j + 1) triangles)
      = mass j := by
  have counts : h + 1 - j = (h + 1 - (j + 1)) + 1 := by omega
  have difference := side_tail_difference j triangles
  unfold axialWeight
  rw [counts, consecutiveMass]
  grind

/-- At the next coefficient the axial telescoping stops, provided both triangle sides are bounded. -/
theorem axial_end_zero (mass : Nat → R) (h : Nat) (triangles : List (ProjectedTriangle R))
    (sides : ∀ t ∈ triangles, t.a ≤ h ∧ t.b ≤ h) :
    axialWeight mass h (h + 1) triangles = 0 := by
  have noneAbove : sideTail (h + 1) triangles = 0 := by
    induction triangles with
    | nil => rfl
    | cons t ts ih =>
      have hSides := sides t List.mem_cons_self
      have ha : ¬ (h + 1 ≤ t.a) := by omega
      have hb : ¬ (h + 1 ≤ t.b) := by omega
      have hr := ih (fun t ht => sides t (List.mem_cons_of_mem _ ht))
      simp only [sideTail, fromFrequency, ite_eq_right ha, ite_eq_right hb, hr]
      grind
  simp only [axialWeight, Nat.sub_self, consecutiveMass, noneAbove]
  grind

def hypotenuseMass (j : Nat) : List (ProjectedTriangle R) → R
  | [] => 0
  | t :: ts => atFrequency (t.a + t.b) j t.weight + hypotenuseMass j ts

def allTriangles (mass : Nat → R) (h first : Nat) : Nat → List (ProjectedTriangle R)
  | 0 => []
  | count + 1 =>
      ⟨splitA h first, splitB h first, mass first⟩ :: allTriangles mass h (first + 1) count

theorem large_coefficient_on_interval (mass : Nat → R) (h first count j : Nat)
    (start : h < first) (finish : first + count ≤ 2*h + 1) :
    hypotenuseMass j (allTriangles mass h first count) =
      if first ≤ j ∧ j < first + count then mass j else 0 := by
  induction count generalizing first with
  | zero => simp [hypotenuseMass, allTriangles]; omega
  | succ count ih =>
    have firstSmall : first ≤ 2*h := by omega
    have sides := (balanced_split h first start firstSmall).2.2.2
    have rest := ih (first + 1) (by omega) (by omega)
    simp only [allTriangles, hypotenuseMass, sides, rest, atFrequency]
    split <;> split <;> split <;> first | grind | omega

theorem no_side_above_width (mass : Nat → R) (h first count j : Nat)
    (start : h < first) (finish : first + count ≤ 2*h + 1) (jLarge : h < j) :
    sideMass j (allTriangles mass h first count) = 0 := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have firstSmall : first ≤ 2*h := by omega
    have ⟨_, ab, hb, _⟩ := balanced_split h first start firstSmall
    have ha' : splitA h first ≠ j := by omega
    have hb' : splitB h first ≠ j := by omega
    have hr := ih (first + 1) (by omega) (by omega)
    simp only [allTriangles, sideMass, atFrequency, ite_eq_right ha', ite_eq_right hb', hr]
    grind

/-- A high-frequency projection receives all its mass from the corresponding hypotenuse. -/
theorem high_frequency_match (mass : Nat → R) (h j : Nat) (large : h < j) (top : j ≤ 2*h) :
    sideMass j (allTriangles mass h (h + 1) h) +
      hypotenuseMass j (allTriangles mass h (h + 1) h) = mass j := by
  have hZero := no_side_above_width mass h (h+1) h j (by omega) (by omega) large
  have hHigh := large_coefficient_on_interval mass h (h+1) h j (by omega) (by omega)
  have positive : h + 1 ≤ j ∧ j < h + 1 + h := by omega
  rw [hZero, hHigh, ite_eq_left positive]
  grind

/-- The remaining constant and first harmonic vanish when integrated against the two distinct moments. -/
theorem affine_projection_zero (c₀ c₁ u v : R) (distinct : u ≠ v)
    (atU : c₀ + c₁ * u = 0) (atV : c₀ + c₁ * v = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have hProd : c₁ * (u-v) = 0 := by grind
  have hNonzero : u-v ≠ 0 := by grind
  have hInv : (u-v) * (u-v)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hNonzero
  have hOne : c₁ = 0 := by
    have hh := congrArg (fun x : R => x * (u-v)⁻¹) hProd
    grind
  exact ⟨by grind, hOne⟩

theorem consecutive_first_moments (m : R) (h : m ≠ 0) (hNext : m + 1 ≠ 0)
    (two : (2 : R) ≠ 0) : 1 - 2/m ≠ 1 - 2/(m+1) := by
  intro wrong
  have mul := congrArg (fun x : R => x * (m*(m+1))) wrong
  grind

/-- A projected triangle has value zero on either stripe law. -/
theorem triangular_moment_zero (a b c m : R) (positive : m ≠ 0) (distances : a+b+c = 2*m) :
    1 + (1 - 2*a/m) + (1 - 2*b/m) + (1 - 2*c/m) = 0 := by
  grind

/-- An axial triangle has value zero on either stripe law. -/
theorem axial_moment_zero (a b c m : R) (_positive : m ≠ 0) (distances : a+b = c) :
    1 - (1 - 2*a/m) - (1 - 2*b/m) + (1 - 2*c/m) = 0 := by
  grind

end Projection

section HermiteAlgebra

variable {R : Type} [Lean.Grind.Field R]

/-- A mixed difference removes the two axial projections and leaves a product. -/
theorem mixed_difference_product (u v : R) : u*v - u - v + 1 = (1-u)*(1-v) := by
  grind

/-- Subtracting the two axis projections exactly leaves the mixed rectangle difference. -/
theorem projected_mixed_remainder (fxy fx fy f0 qxy qx qy q0 : R) :
    fxy-qxy = (fx-qx)+(fy-qy)-(f0-q0) +
      ((fxy-fx-fy+f0)-(qxy-qx-qy+q0)) := by
  grind

/-- Removing the radial square root from a difference introduces the coded nonzero denominator. -/
theorem rationalized_radial (x y radius : R) (relation : radius^2 = x^2 + y^2)
    (nonzero : x+radius ≠ 0) :
    x+y-radius = y - y^2/(x+radius) := by
  grind

/-- This identity is the rational-function part of the Hermite remainder formula. -/
theorem hermite_remainder (z u wz wu divDiff scale : R)
    (notPole : z-u ≠ 0) (noNodeAtZ : wz ≠ 0)
    (division : wz-wu = (z-u)*divDiff) :
    scale/(z-u) - scale*divDiff/wz = scale*wu/(wz*(z-u)) := by
  simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
  grind

def chebT (x : R) : Nat → R
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*chebT x (n+1) - chebT x n

def chebU (x : R) : Nat → R
  | 0 => 1
  | 1 => 2*x
  | n+2 => 2*x*chebU x (n+1) - chebU x n

def chebDivided (z u : R) : Nat → R
  | 0 => 0
  | 1 => 1
  | n+2 => 2*z*chebDivided z u (n+1) - chebDivided z u n + 2*chebT u (n+1)

/-- The polynomial recurrence gives the exact Chebyshev factorization, including coincident z,u. -/
theorem chebyshev_difference (z u : R) (n : Nat) :
    chebT z n - chebT u n = (z-u) * chebDivided z u n := by
  match n with
  | 0 => simp only [chebT, chebDivided]; grind
  | 1 => simp only [chebT, chebDivided]; grind
  | n+2 =>
    have h1 := chebyshev_difference z u (n+1)
    have h0 := chebyshev_difference z u n
    simp only [chebT, chebDivided]
    grind

/-- For m=0 the convolution is empty. Its term at lag off+r is U_(m-1-r) T_(off+r). -/
def chebConvolution (z u : R) (off : Nat) : Nat → R
  | 0 => 0
  | m+1 => chebU z m * chebT u off + chebConvolution z u (off+1) m

private theorem convolution_recursion (z u : R) (off m : Nat) :
    chebConvolution z u off (m+2) =
      2*z*chebConvolution z u off (m+1) - chebConvolution z u off m + chebT u (off+m+1) := by
  induction m generalizing off with
  | zero =>
    simp only [Nat.add_zero, chebConvolution, chebU]
    grind
  | succ m ih =>
    have next := ih (off+1)
    have offset : off+1+m+1 = off+(m+1)+1 := by omega
    rw [offset] at next
    change chebU z (m+2) * chebT u off + chebConvolution z u (off+1) (m+2) =
      2*z*(chebU z (m+1) * chebT u off + chebConvolution z u (off+1) (m+1)) -
      (chebU z m * chebT u off + chebConvolution z u (off+1) m) +
      chebT u (off+(m+1)+1)
    rw [next, chebU]
    grind

/-- The divided difference equals U_(k-1) plus twice the convolution with the lower T_n. -/
theorem chebyshev_divided_expansion (z u : R) (m : Nat) :
    chebDivided z u (m+1) = chebU z m + 2*chebConvolution z u 1 m := by
  match m with
  | 0 => simp only [chebDivided, chebU, chebConvolution]; grind
  | 1 => simp only [chebDivided, chebU, chebConvolution]; grind
  | m+2 =>
    have h0 := chebyshev_divided_expansion z u m
    have h1 := chebyshev_divided_expansion z u (m+1)
    have hC := convolution_recursion z u 1 m
    have offset : 1+m+1 = m+2 := by omega
    rw [offset] at hC
    have hh : m + 2 + 1 = (m+1)+2 := by omega
    rw [hh, chebDivided, chebU]
    grind

private def indexField : Nat → R
  | 0 => 0
  | n+1 => indexField n + 1

def alternatingLinearSum (x : R) : Nat → R
  | 0 => 0
  | n+1 => alternatingLinearSum x n + (-x)^n * (indexField n + 1)

/-- Exact numerator for the finite alternating expansion of (1+x)^(-2). -/
theorem alternating_series_numerator (x : R) (n : Nat) :
    (1+x)^2 * alternatingLinearSum x n =
      1 - (-x)^n * ((indexField n+1) + indexField n*x) := by
  induction n with
  | zero => simp only [alternatingLinearSum, indexField]; grind
  | succ n ih =>
    rw [alternatingLinearSum, Lean.Grind.Semiring.pow_succ, indexField]
    grind

private theorem cheb_step_multiply (x : R) (n : Nat) :
    2*x * chebT x (n+1) = chebT x (n+2) + chebT x n := by
  have h : chebT x (n+2) = 2*x*chebT x (n+1) - chebT x n := rfl
  rw [h]
  grind

/-- Product-to-sum for the Chebyshev basis, twice the product to avoid denominators. -/
theorem chebyshev_product_twice (x : R) (a b : Nat) (ordered : b ≤ a) :
    2 * chebT x a * chebT x b = chebT x (a+b) + chebT x (a-b) := by
  match b with
  | 0 => simp only [Nat.add_zero, Nat.sub_zero, chebT]; grind
  | 1 =>
    have pos : a = (a-1)+1 := by omega
    have step := cheb_step_multiply x (a-1)
    have hs : a - 1 + 2 = a + 1 := by omega
    rw [← pos, hs] at step
    have hOne : chebT x 1 = x := rfl
    rw [hOne]
    grind
  | n+2 =>
    have h0 := chebyshev_product_twice x a n (by omega)
    have h1 := chebyshev_product_twice x a (n+1) (by omega)
    have addSide := cheb_step_multiply x (a+n)
    have diffSide := cheb_step_multiply x (a-(n+2))
    have idxA : a + n + 1 = a + (n + 1) := by omega
    have idxB : a + n + 2 = a + (n + 2) := by omega
    have idxC : a - (n+2) + 1 = a - (n+1) := by omega
    have idxD : a - (n+2) + 2 = a - n := by omega
    rw [idxA, idxB] at addSide
    rw [idxC, idxD] at diffSide
    have step : chebT x (n+2) = 2*x*chebT x (n+1) - chebT x n := rfl
    rw [step]
    grind

/-- Expansion of the polynomial whose zeros are the two nodal frequency sets. -/
theorem hermite_node_polynomial (x : R) (h : Nat) :
    2 * ((1+chebT x h)*(1+chebT x (h+1))) =
      2 + chebT x 1 + 2*chebT x h + 2*chebT x (h+1) + chebT x (2*h+1) := by
  have couple := chebyshev_product_twice x (h+1) h (by omega)
  have add : (h+1)+h = 2*h+1 := by omega
  have sub : (h+1)-h = 1 := by omega
  rw [add, sub] at couple
  grind

end HermiteAlgebra

section OrderedAlgebra

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- Weighting an axial or planar inequality by a nonnegative number preserves its sign. -/
theorem weighted_nonnegative (weight value : R) (hw : 0 ≤ weight) (hv : 0 ≤ value) :
    0 ≤ weight * value := Lean.Grind.OrderedRing.mul_nonneg hw hv

private theorem interp_lower (t a b lower : R) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (aGood : lower ≤ a) (bGood : lower ≤ b) :
    lower ≤ (1-t)*a + t*b := by
  have hA := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left aGood (show 0 ≤ 1-t by grind)
  have hB := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left bGood t0
  grind

/-- A bilinear interpolant cannot fall below a common lower bound at its four corners. -/
theorem bilinear_lower (u v a₀₀ a₁₀ a₀₁ a₁₁ lower : R) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (a00 : lower ≤ a₀₀) (a10 : lower ≤ a₁₀) (a01 : lower ≤ a₀₁) (a11 : lower ≤ a₁₁) :
    lower ≤ (1-u)*(1-v)*a₀₀ + u*(1-v)*a₁₀ + (1-u)*v*a₀₁ + u*v*a₁₁ := by
  have row0 := interp_lower u a₀₀ a₁₀ lower u0 u1 a00 a10
  have row1 := interp_lower u a₀₁ a₁₁ lower u0 u1 a01 a11
  have both := interp_lower v ((1-u)*a₀₀+u*a₁₀) ((1-u)*a₀₁+u*a₁₁) lower v0 v1 row0 row1
  grind

/-- Conditional algebra behind the two grid branches, for a strictly off-axis point.
The analytic Hermite remainder supplies D≥0 and the verified interpolation bounds
supply the corner-based lower numbers. -/
theorem cell_branch (d b dLow bLow ySquared maxYSquared : R)
    (dNonnegative : 0 ≤ d) (dBound : dLow ≤ d) (bBound : bLow ≤ b)
    (wet : 0 < ySquared) (yBound : ySquared ≤ maxYSquared)
    (passed : 0 < bLow ∨ 0 < dLow + maxYSquared*bLow) :
    0 < d + ySquared*b := by
  have y0 : 0 ≤ ySquared := by grind
  have bFloor := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left bBound y0
  by_cases positive : 0 < bLow
  · have gain := Lean.Grind.OrderedRing.mul_pos wet positive
    grind
  · have negative : 0 ≤ -bLow := by grind
    have worst := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left yBound negative
    have worst' : maxYSquared*bLow ≤ ySquared*bLow := by
      have h1 : -bLow * ySquared = -(ySquared*bLow) := by grind
      have h2 : -bLow * maxYSquared = -(maxYSquared*bLow) := by grind
      rw [h1, h2] at worst
      grind
    have gain := passed.resolve_left positive
    grind

private theorem nonnegative_index (n : Nat) : (0 : R) ≤ indexField n := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R := R)
  induction n with
  | zero => simp [indexField]
  | succ n ih => simp only [indexField]; grind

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

/-- The interpolation remainder is nonnegative when the nodal factor has the analytic signs. -/
theorem hermite_remainder_nonnegative (z u wz wu divDiff scale : R)
    (notPole : 0 < z-u) (noNodeAtZ : 0 < wz) (nodes : 0 ≤ wu) (multiplier : 0 ≤ scale)
    (division : wz-wu = (z-u)*divDiff) :
    0 ≤ scale/(z-u) - scale*divDiff/wz := by
  have hz : z-u ≠ 0 := by
    intro eq
    have impossible : (0 : R) < 0 := eq ▸ notPole
    exact Std.lt_irrefl impossible
  have hw : wz ≠ 0 := by grind
  rw [hermite_remainder z u wz wu divDiff scale hz hw division, Lean.Grind.Field.div_eq_mul_inv]
  have den := Lean.Grind.OrderedRing.mul_pos noNodeAtZ notPole
  have reciprocal := positive_inverse _ den
  exact Lean.Grind.OrderedRing.mul_nonneg
    (Lean.Grind.OrderedRing.mul_nonneg multiplier nodes) (by grind)

private theorem nonnegative_powers (x : R) (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero =>
    rw [Lean.Grind.Semiring.pow_zero]
    have one := Lean.Grind.OrderedRing.zero_lt_one (R := R)
    grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    exact Lean.Grind.OrderedRing.mul_nonneg ih hx

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem negative_power_sign (x : R) (n : Nat) :
    (-x)^n = x^n ∨ (-x)^n = -(x^n) := by
  induction n with
  | zero => exact Or.inl (by simp only [Lean.Grind.Semiring.pow_zero])
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
    rcases ih with plus | minus
    · right
      rw [plus]
      grind
    · left
      rw [minus]
      grind

private theorem nonnegative_square (x : R) : 0 ≤ x^2 := by
  by_cases positive : 0 ≤ x
  · have h := Lean.Grind.OrderedRing.mul_nonneg positive positive
    grind
  · have negative : 0 ≤ -x := by grind
    have h := Lean.Grind.OrderedRing.mul_nonneg negative negative
    grind

/-- Squaring the sum of three unit vectors gives the sharp outer-region triangle bound.
Here cy is the dot product of the two nonconstant unit vectors. -/
theorem cosine_triangle_bound (cx sx cz sz cy : R)
    (unit₁ : cx^2 + sx^2 = 1) (unit₂ : cz^2 + sz^2 = 1)
    (dot : cx*cz + sx*sz = cy) :
    2 * (3-cx-cy-cz) ≤ 9 := by
  have horizontal := nonnegative_square (1+cx+cz)
  have vertical := nonnegative_square (sx+sz)
  have expanded : (1+cx+cz)^2 + (sx+sz)^2 = 3 + 2*(cx+cy+cz) := by grind
  grind

/-- The alternating Taylor remainder has magnitude at most (n+1)*x^n for nonnegative x. -/
theorem alternating_tail_bound (x : R) (hx : 0 ≤ x) (n : Nat) :
    -(indexField n + 1)*x^n ≤ 1/(1+x)^2 - alternatingLinearSum x n ∧
      1/(1+x)^2 - alternatingLinearSum x n ≤ (indexField n+1)*x^n := by
  let k : R := indexField n
  let denom : R := (1+x)^2
  have one := Lean.Grind.OrderedRing.zero_lt_one (R := R)
  have hk : 0 ≤ k := nonnegative_index n
  have hPlus : 0 < 1+x := by grind
  have hDenom : 0 < denom := by
    have hSquare := Lean.Grind.OrderedRing.mul_pos hPlus hPlus
    dsimp [denom]
    grind
  have hDenom0 : denom ≠ 0 := by
    intro eq
    have impossible : (0 : R) < 0 := eq ▸ hDenom
    exact Std.lt_irrefl impossible
  have hInv := positive_inverse denom hDenom
  have hNum : 0 ≤ k+1+k*x := by
    have hh := Lean.Grind.OrderedRing.mul_nonneg hk hx
    grind
  have hFactorBound : k+1+k*x ≤ (k+1)*denom := by
    have hK2 : 0 ≤ k+2 := by grind
    have hK1 : 0 ≤ k+1 := by grind
    have h1 := Lean.Grind.OrderedRing.mul_nonneg hK2 hx
    have h2 := Lean.Grind.OrderedRing.mul_nonneg hK1 (nonnegative_powers x hx 2)
    dsimp [denom]
    grind
  have nonnegative : 0 ≤ (k+1+k*x)*denom⁻¹ :=
    Lean.Grind.OrderedRing.mul_nonneg hNum (by grind)
  have factorUpper : (k+1+k*x)*denom⁻¹ ≤ k+1 := by
    have hI := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hFactorBound
      (show 0 ≤ denom⁻¹ by grind)
    have hR : denom⁻¹ * ((k+1)*denom) = k+1 := by grind
    have hL : denom⁻¹ * (k+1+k*x) = (k+1+k*x)*denom⁻¹ := by grind
    rw [hL, hR] at hI
    exact hI
  have main := alternating_series_numerator x n
  change denom * alternatingLinearSum x n = 1 - (-x)^n * (k+1+k*x) at main
  have remainder : 1/denom - alternatingLinearSum x n = (-x)^n * ((k+1+k*x)*denom⁻¹) := by
    grind
  change -(k+1) * x^n ≤ 1/denom - alternatingLinearSum x n ∧
    1/denom - alternatingLinearSum x n ≤ (k+1)*x^n
  rw [remainder]
  have power := nonnegative_powers x hx n
  have minPos := Lean.Grind.OrderedRing.mul_nonneg power nonnegative
  have minOne := Lean.Grind.OrderedRing.mul_nonneg power (show 0 ≤ k+1 by grind)
  have top := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left factorUpper power
  rcases negative_power_sign x n with same | flip
  · rw [same]
    grind
  · rw [flip]
    grind

end OrderedAlgebra

/-- Integer bounds used in the grid arithmetic and its one-sided table errors. -/
theorem exact_grid_scales :
    (10 : Nat)*(10^8)^2 < 2^62 ∧
    (16 : Nat)*2048*10^5 < 2^62 ∧
    (8 : Nat)*2048^2*3 > 10^8 ∧
    (9 : Nat)*(10^8)^2 + 10^8 < 10*(10^8)^2 := by
  decide

/-- Rational margin after the small-angle and large-angle region estimates are inserted. -/
theorem rational_outer_margins :
    (26/10 : Rat) - (31416/10000)*(7072/10000)
      - ((335/1000)*(9/4) + (22/1000)/(5/2)^3)/16 > 33/100 ∧
    (7/2 : Rat)*(314159/100000)*(2-141422/100000)
      - (22/1000)*(7/2)^4/(5/2)^3 - 268/100 - 9*(335/1000) > 1/2 := by
  grind

end HermiteTriangleChecks

#print axioms HermiteTriangleChecks.planar_triangle
#print axioms HermiteTriangleChecks.axial_triangle
#print axioms HermiteTriangleChecks.axial_factor
#print axioms HermiteTriangleChecks.reflected_triangle_sum
#print axioms HermiteTriangleChecks.balanced_split
#print axioms HermiteTriangleChecks.side_assignment_ranges
#print axioms HermiteTriangleChecks.side_assignment_counts
#print axioms HermiteTriangleChecks.distance_below_width
#print axioms HermiteTriangleChecks.distance_above_width
#print axioms HermiteTriangleChecks.triangle_distance_total
#print axioms HermiteTriangleChecks.axial_distance_total
#print axioms HermiteTriangleChecks.consecutive_nodes_disjoint
#print axioms HermiteTriangleChecks.consecutive_node_multiplicity
#print axioms HermiteTriangleChecks.side_tail_difference
#print axioms HermiteTriangleChecks.low_frequency_match
#print axioms HermiteTriangleChecks.axial_end_zero
#print axioms HermiteTriangleChecks.large_coefficient_on_interval
#print axioms HermiteTriangleChecks.no_side_above_width
#print axioms HermiteTriangleChecks.high_frequency_match
#print axioms HermiteTriangleChecks.affine_projection_zero
#print axioms HermiteTriangleChecks.consecutive_first_moments
#print axioms HermiteTriangleChecks.triangular_moment_zero
#print axioms HermiteTriangleChecks.axial_moment_zero
#print axioms HermiteTriangleChecks.mixed_difference_product
#print axioms HermiteTriangleChecks.projected_mixed_remainder
#print axioms HermiteTriangleChecks.rationalized_radial
#print axioms HermiteTriangleChecks.hermite_remainder
#print axioms HermiteTriangleChecks.chebyshev_difference
#print axioms HermiteTriangleChecks.chebyshev_divided_expansion
#print axioms HermiteTriangleChecks.alternating_series_numerator
#print axioms HermiteTriangleChecks.chebyshev_product_twice
#print axioms HermiteTriangleChecks.hermite_node_polynomial
#print axioms HermiteTriangleChecks.weighted_nonnegative
#print axioms HermiteTriangleChecks.bilinear_lower
#print axioms HermiteTriangleChecks.cell_branch
#print axioms HermiteTriangleChecks.hermite_remainder_nonnegative
#print axioms HermiteTriangleChecks.alternating_tail_bound
#print axioms HermiteTriangleChecks.cosine_triangle_bound
#print axioms HermiteTriangleChecks.rational_outer_margins
#print axioms HermiteTriangleChecks.exact_grid_scales
