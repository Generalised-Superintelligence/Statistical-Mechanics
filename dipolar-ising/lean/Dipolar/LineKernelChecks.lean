import Std

/-!
Exact finite covariance comparison underlying the monotone tilt bound for K(n+1)/K(n).
The improper integral and the Poisson identity for the base kernel are analytic steps.
-/

namespace LineKernelChecks

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- A sample of the increasing and decreasing factors, with its nonnegative mass. -/
structure Atom (R : Type) where
  weight : R
  inc : R
  dec : R

private def weightedSum (f : Atom R → R) : List (Atom R) → R
  | [] => 0
  | x :: xs => x.weight * f x + weightedSum f xs

private def crossSum (x : Atom R) (xs : List (Atom R)) :=
  weightedSum (fun y => (x.inc - y.inc) * (x.dec - y.dec)) xs

private def mass (xs : List (Atom R)) := weightedSum (fun _ => 1) xs
private def inc (xs : List (Atom R)) := weightedSum Atom.inc xs
private def dec (xs : List (Atom R)) := weightedSum Atom.dec xs
private def incDec (xs : List (Atom R)) := weightedSum (fun x => x.inc * x.dec) xs

private theorem crossSum_expand (x : Atom R) (xs : List (Atom R)) :
    crossSum x xs =
      x.inc * x.dec * mass xs - x.inc * dec xs - x.dec * inc xs + incDec xs := by
  induction xs with
  | nil => simp [crossSum, mass, inc, dec, incDec, weightedSum]; grind
  | cons y ys ih =>
    unfold crossSum mass inc dec incDec at *
    simp only [weightedSum]
    grind

private theorem crossSum_nonpositive (x : Atom R) (xs : List (Atom R))
    (weights : ∀ y ∈ xs, 0 ≤ y.weight)
    (oppositely_ordered :
      ∀ y ∈ xs, (x.inc - y.inc) * (x.dec - y.dec) ≤ 0) : crossSum x xs ≤ 0 := by
  induction xs with
  | nil => exact Std.le_refl 0
  | cons y ys ih =>
    have hl := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
      (oppositely_ordered y List.mem_cons_self) (weights y List.mem_cons_self)
    rw [Lean.Grind.Semiring.mul_zero] at hl
    have hr := ih
      (fun z hz => weights z (List.mem_cons_of_mem _ hz))
      (fun z hz => oppositely_ordered z (List.mem_cons_of_mem _ hz))
    change y.weight * ((x.inc - y.inc) * (x.dec - y.dec)) + crossSum x ys ≤ 0
    grind

/-- Multiplying denominators in the monotone-tilt bound gives this covariance inequality. -/
theorem finite_monotone_tilt (xs : List (Atom R))
    (weights : ∀ x ∈ xs, 0 ≤ x.weight)
    (oppositely_ordered :
      ∀ x ∈ xs, ∀ y ∈ xs, (x.inc - y.inc) * (x.dec - y.dec) ≤ 0) :
    mass xs * incDec xs ≤ inc xs * dec xs := by
  induction xs with
  | nil => simp [mass, inc, dec, incDec, weightedSum]
  | cons x xs ih =>
    have hWeights (y) (hy : y ∈ xs) := weights y (List.mem_cons_of_mem _ hy)
    have hPrevious := ih hWeights
      (fun y hy z hz => oppositely_ordered y
        (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
    have hCross : crossSum x xs ≤ 0 :=
      crossSum_nonpositive x xs hWeights
        (fun y hy => oppositely_ordered x List.mem_cons_self y (List.mem_cons_of_mem _ hy))
    have hNew := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
      hCross (weights x List.mem_cons_self)
    rw [Lean.Grind.Semiring.mul_zero] at hNew
    have hExpand := crossSum_expand x xs
    have hEquality : mass (x :: xs) * incDec (x :: xs) - inc (x :: xs) * dec (x :: xs) =
        mass xs * incDec xs - inc xs * dec xs + x.weight * crossSum x xs := by
      unfold mass incDec inc dec at *
      simp only [weightedSum]
      grind
    grind

/-- A rational check of the tail budget in the rapid-decay line comparison. -/
theorem rational_line_tail_budget :
    (0 : Rat) < 1 / 2 - 44 / 1000 - 2 * (44 / 1000) / ((1 - (44 / 1000)^2)^2) := by
  grind

/-- A rational check of the all-p comparison between the K(2) and plaquette costs. -/
theorem rational_plaquette_budget :
    (4 * (302 / 1000) * (1 + 44 / 1000) / (1 - (44 / 1000)^2)^2 : Rat) < 127 / 100 := by
  grind

end LineKernelChecks

#print axioms LineKernelChecks.finite_monotone_tilt
#print axioms LineKernelChecks.rational_line_tail_budget
#print axioms LineKernelChecks.rational_plaquette_budget
