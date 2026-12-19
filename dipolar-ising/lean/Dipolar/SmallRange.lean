module

public import Dipolar.SmallCases563
public import Dipolar.SmallCases564
public import Dipolar.SmallCases565

/-!
# Exhaustion for every allowed height triple, width and starting residue
-/

@[expose] public section
open Dipolar.SecondLevels (Span)
open Dipolar.SmallScan (check fit)
namespace Dipolar.SmallRange

theorem verified {h w : ℕ} {n : Span} (a : 3 ≤ h) (b : h ≤ 5)
    (k : w = h ∨ w = h+1) (p : SecondLevels.positive n) (q : fit h n) :
    ∀ v < w, check n h w v = true := by
  interval_cases h <;> rcases k with rfl|rfl <;> intro v i <;> interval_cases v
  · exact SmallCases330.verified p q
  · exact SmallCases331.verified p q
  · exact SmallCases332.verified p q
  · exact SmallCases340.verified p q
  · exact SmallCases341.verified p q
  · exact SmallCases342.verified p q
  · exact SmallCases343.verified p q
  · exact SmallCases440.verified p q
  · exact SmallCases441.verified p q
  · exact SmallCases442.verified p q
  · exact SmallCases443.verified p q
  · exact SmallCases450.verified p q
  · exact SmallCases451.verified p q
  · exact SmallCases452.verified p q
  · exact SmallCases453.verified p q
  · exact SmallCases454.verified p q
  · exact SmallCases550.verified p q
  · exact SmallCases551.verified p q
  · exact SmallCases552.verified p q
  · exact SmallCases553.verified p q
  · exact SmallCases554.verified p q
  · exact SmallCases560.verified p q
  · exact SmallCases561.verified p q
  · exact SmallCases562.verified p q
  · exact SmallCases563.verified p q
  · exact SmallCases564.verified p q
  · exact SmallCases565.verified p q

end Dipolar.SmallRange
