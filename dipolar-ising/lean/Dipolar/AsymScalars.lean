import Std

/-!
Exact finite arithmetic for the scalar and density estimates accompanying
the wide-stripe Bernstein certificate. No floating-point operations or
external data are needed.
-/

namespace AsymScalars

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def choose (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k*factorial (n-k)) else 0

def interval (a n : Nat) : List Nat := (List.range n).map (a + ·)

def densityTable : List Nat := [42995,66435,82172,91152,95795,98055,99115,99601,99821,99920]

def densityLcm : Nat := 2329089562800

def densityScale : Nat := 3^32*densityLcm^21

theorem density_lcm_exact : (interval 2 28).foldl Nat.lcm 1 = densityLcm := by
  decide

theorem density_base_divisions_exact :
    (List.range 28).all (fun j => decide ((2+j)*(densityLcm/(2+j))=densityLcm)) = true := by
  decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem all_scalar_binomial_divisions_exact :
    (List.range 32).all (fun n => (List.range (n+1)).all (fun j =>
      decide (choose n j * factorial j * factorial (n-j) = factorial n))) = true := by
  decide

/-- Every denominator from the finite density series fits the common integer scale. -/
theorem density_power_cross_multiplication (n j : Nat) (width : n ≤ 10) (term : j < 28) :
    (2+j)^(2*n+1) * ((densityLcm/(2+j))^(2*n+1) * densityLcm^(21-(2*n+1))) = densityLcm^21 := by
  have checked := List.all_eq_true.mp density_base_divisions_exact j (List.mem_range.mpr term)
  have exactDivision : (2+j)*(densityLcm/(2+j))=densityLcm := of_decide_eq_true checked
  have reorder :
      (2+j)^(2*n+1) * ((densityLcm/(2+j))^(2*n+1) * densityLcm^(21-(2*n+1))) =
        ((2+j)*(densityLcm/(2+j)))^(2*n+1) * densityLcm^(21-(2*n+1)) := by
    rw [Nat.mul_pow, Nat.mul_assoc]
  rw [reorder, exactDivision, ← Nat.pow_add]
  have sum : (2*n+1)+(21-(2*n+1))=21 := by omega
  rw [sum]

/-- The factor 3 in the compressed numerator fills the final power in the common denominator. -/
theorem density_three_cross_multiplication (k : Nat) (term : k ≤ 27) :
    3^(4+k) * (3^(27-k)*3) = 3^32 := by
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  have sum : 4+k+(27-k)=31 := by omega
  rw [sum]

/-- Compress the k-sum first. The omitted k<j terms vanish by the binomial definition. -/
def compressedWeight (j : Nat) : Nat :=
  ((interval j (28-j)).map fun k => choose (k+3) 3 * choose k j * 3^(27-k)).sum

def compressedWeights : List Nat := (List.range 28).map compressedWeight

def densityNumerator (n : Nat) : Int :=
  let p := 2*n+1
  let sum := ((List.range 28).zip compressedWeights).map fun (j,w) =>
    (-2 : Int)^j * w * (densityLcm/(2+j))^p
  (48*2^p*densityLcm^(21-p) : Nat) * sum.sum

/-- The uncompressed, directly nested sum in the source checker, at the same scale. -/
def expandedDensityNumerator (n : Nat) : Int :=
  let p := 2*n+1
  ((List.range 28).map fun k => ((List.range (k+1)).map fun j =>
    (16*3^(28-k)*choose (k+3) 3 * choose k j * 2^p *
      (densityLcm/(2+j))^p * densityLcm^(21-p) : Nat) * (-2 : Int)^j).sum).sum

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
theorem compression_matches_all_ten :
    (interval 1 10).all (fun n => decide (densityNumerator n=expandedDensityNumerator n)) = true := by
  decide

/-- Twice the first omitted binomial majorant, scaled by densityScale. -/
def densityTail : Nat := 32*choose 31 3*densityLcm^21

def densityIsEnclosed (n expected : Nat) : Bool :=
  let value := densityNumerator n
  let tail : Int := densityTail
  let scale : Int := densityScale
  decide ((expected : Int)*scale < 100000*(value-tail) ∧
    100000*(value+tail) < ((expected : Int)+1)*scale)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
theorem all_ten_density_enclosures :
    ((interval 1 10).zip densityTable).all (fun (n,a) => densityIsEnclosed n a) = true := by
  decide

theorem density_tail_strict : 0 < densityTail := by
  decide

/-- Extract the exact inequalities for any of the ten successive density entries. -/
theorem density_entry_bound (n a : Nat) (entry : (n,a) ∈ (interval 1 10).zip densityTable) :
    (a : Int)*densityScale < 100000*(densityNumerator n-densityTail) ∧
    100000*(densityNumerator n+densityTail) < ((a : Int)+1)*densityScale := by
  have one := List.all_eq_true.mp all_ten_density_enclosures (n,a) entry
  exact of_decide_eq_true one

/-- The ratio of consecutive absolute binomial majorants is at most 1/2
beyond the last term; this is the integer form after clearing denominators. -/
theorem density_tail_ratio (k : Nat) (last : 27 ≤ k) :
    2*(k+4) ≤ 3*(k+1) := by
  omega

def expPartialDenominator (b : Nat) : Nat := b^31*factorial 31

def expPartialNumerator (a b : Nat) : Nat :=
  ((List.range 32).map fun k => a^k * b^(31-k) * (factorial 31/factorial k)).sum

theorem exp_factorial_divisions_exact :
    (List.range 32).all (fun k => decide (factorial k*(factorial 31/factorial k)=factorial 31)) = true := by
  decide

/-- Cross-multiplication confirms the scale of each exponential Taylor term. -/
theorem exp_term_cross_multiplication (b k : Nat) (term : k < 32) :
    b^k*factorial k * (b^(31-k)*(factorial 31/factorial k)) = expPartialDenominator b := by
  have checked := List.all_eq_true.mp exp_factorial_divisions_exact k (List.mem_range.mpr term)
  have exactDivision : factorial k*(factorial 31/factorial k)=factorial 31 := of_decide_eq_true checked
  have rearranged :
      b^k*factorial k * (b^(31-k)*(factorial 31/factorial k)) =
        (b^k*b^(31-k))*(factorial k*(factorial 31/factorial k)) := by ac_rfl
  have sum : k+(31-k)=31 := by omega
  rw [rearranged, exactDivision, ← Nat.pow_add, sum]
  rfl

theorem truncated_exp_lower_bounds :
    500*expPartialDenominator 100 < expPartialNumerator 628 100 ∧
    500*expPartialDenominator 1000 < expPartialNumerator 6215 1000 := by
  decide

def logLcm : Nat := 166966608033225

def logPartialDenominator : Nat := logLcm*3^39

def logPartialNumerator : Nat :=
  ((List.range 20).map fun j => 2*(logLcm/(2*j+1))*3^(38-2*j)).sum

theorem log_odd_divisions_exact :
    (List.range 20).all (fun j => decide ((2*j+1)*(logLcm/(2*j+1))=logLcm)) = true := by
  decide

theorem log_lcm_exact :
    ((List.range 20).map (fun j => 2*j+1)).foldl Nat.lcm 1 = logLcm := by
  decide

/-- Cross-multiplication confirms the scale of each odd log-series term. -/
theorem log_term_cross_multiplication (j : Nat) (term : j < 20) :
    ((2*j+1)*3^(2*j+1)) * ((logLcm/(2*j+1))*3^(38-2*j)) = logPartialDenominator := by
  have checked := List.all_eq_true.mp log_odd_divisions_exact j (List.mem_range.mpr term)
  have exactDivision : (2*j+1)*(logLcm/(2*j+1))=logLcm := of_decide_eq_true checked
  have rearranged :
      ((2*j+1)*3^(2*j+1)) * ((logLcm/(2*j+1))*3^(38-2*j)) =
        ((2*j+1)*(logLcm/(2*j+1)))*(3^(2*j+1)*3^(38-2*j)) := by ac_rfl
  have sum : (2*j+1)+(38-2*j)=39 := by omega
  rw [rearranged, exactDivision, ← Nat.pow_add, sum]
  rfl

theorem truncated_log_two_lower :
    69314718055*logPartialDenominator < (10^11)*logPartialNumerator := by
  decide

/-- The analytic large-n density estimate uses this elementary tangent
for the reciprocal fourth power. The displayed form clears its denominator. -/
theorem reciprocal_fourth_tangent (q : Rat) (nonnegative : 0 ≤ q) :
    (1-4*q)*(1+q)^4 ≤ 1 := by
  have square : 0 ≤ q^2 := by
    have hh := Rat.mul_nonneg nonnegative nonnegative
    grind
  have cube : 0 ≤ q^3 := by
    have hh := Rat.mul_nonneg square nonnegative
    grind
  have poly : 0 ≤ 10+20*q+15*q^2+4*q^3 := by grind
  have residual := Rat.mul_nonneg square poly
  have id : 1-(1-4*q)*(1+q)^4 = q^2*(10+20*q+15*q^2+4*q^3) := by grind
  grind

theorem remaining_scalar_comparisons :
    (40 : Rat)*(500/499^2)<81/1000 ∧
    ((22/7 : Rat)^2/4+1243/100+81/1000-500*(2/501-2/500^3))<13 ∧
    (4 : Rat)*(2/3)^23<1/2500 := by
  grind

theorem finite_width_charges :
    (650/24 + 162/24 + 26/(8*500) + 1/100 : Rat) < 35 ∧
    ((3+39*(9/4)^2+(9/4)^4/500)/500^2 : Rat) < 43/10000 ∧
    ((37+6^2/500)/500^2 : Rat) < (436/10000)/6^3 ∧
    ((436/10000)/6^3 : Rat) < 129/10000 ∧
    (3*(13/4)*(2-17/12)-8/3-3 : Rat) >
      (3+(13/4)^4/500+9/100)/500^2 := by
  grind

end AsymScalars

#print axioms AsymScalars.density_lcm_exact
#print axioms AsymScalars.density_base_divisions_exact
#print axioms AsymScalars.all_scalar_binomial_divisions_exact
#print axioms AsymScalars.density_power_cross_multiplication
#print axioms AsymScalars.density_three_cross_multiplication
#print axioms AsymScalars.compression_matches_all_ten
#print axioms AsymScalars.all_ten_density_enclosures
#print axioms AsymScalars.density_tail_strict
#print axioms AsymScalars.density_entry_bound
#print axioms AsymScalars.density_tail_ratio
#print axioms AsymScalars.exp_factorial_divisions_exact
#print axioms AsymScalars.exp_term_cross_multiplication
#print axioms AsymScalars.truncated_exp_lower_bounds
#print axioms AsymScalars.log_odd_divisions_exact
#print axioms AsymScalars.log_lcm_exact
#print axioms AsymScalars.log_term_cross_multiplication
#print axioms AsymScalars.truncated_log_two_lower
#print axioms AsymScalars.reciprocal_fourth_tangent
#print axioms AsymScalars.remaining_scalar_comparisons
#print axioms AsymScalars.finite_width_charges
