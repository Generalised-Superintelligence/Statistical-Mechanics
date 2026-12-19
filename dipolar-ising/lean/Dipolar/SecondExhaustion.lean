module

public import Dipolar.SecondCases20
public import Dipolar.SecondCases21
public import Dipolar.SecondCases30
public import Dipolar.SecondCases31
public import Dipolar.SecondCases32
public import Dipolar.SecondSearch

/-!
# A complete check for all five starting positions
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan
namespace Dipolar.SecondExhaustion

variable {n : Span} {w v z : ℕ} {t : List ℕ}

theorem checks (k : w = 2 ∨ w = 3) (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (v : ℕ) (b : v < w) : check n w v = true := by
  rcases k with rfl|rfl
  · interval_cases v
    · exact SecondCases20.verified p q
    · exact SecondCases21.verified p q
  · interval_cases v
    · exact SecondCases30.verified p q
    · exact SecondCases31.verified p q
    · exact SecondCases32.verified p q

theorem classify (k : w = 2 ∨ w = 3) (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (b : v < w) (h : z ≠ 0) (e : SecondSearch.ends 0 (z::t))
    (s : bill n w (start v) (z::t) ≤ limit w) : allowed n w v (z::t) = true :=
  SecondSearch.classify p q (checks k p q) b h e s

end Dipolar.SecondExhaustion
