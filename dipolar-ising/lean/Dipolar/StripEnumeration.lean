module

public import Dipolar.StripDistance

/-!
# Certificate of the compressed words

Prune a branch only if every completion must exceed the budget.
At a possible endpoint, check the actual costs with each fixed
choice of the two repetition flags. The depth of the tree is part
of the certificate. A surviving branch at depth zero rejects it.
-/

@[expose] public section
open Dipolar.StripeStencil
open Dipolar.StripWord Dipolar.StripDistance
namespace Dipolar.StripEnumeration

/-- The argument is the phase of the first occupied column. -/
def catalog (u : ℕ) : List (List ℕ) :=
  if u == 0 then [[1],[1,2],[1,6],[2,1],[3],[3,4],[4,3],[6,1]]
  else if u == 1 then [[1],[1,1],[1,1,2],[2,2,1],[3]]
  else [[1],[1,2],[1,2,2],[1,6],[2,1],[2,1,1],[3],[3,4],[4,3],[6,1],[6,9,9,6]]

def check (u : ℕ) (w : List ℕ) :=
  !w.any (fun c => bit c 0) ||
  ((decide (1920 < run false false u w) || (catalog (StripeStencil.next u)).contains w) &&
    (!w.any (fun c => bit c 3) ||
    (decide (1920 < run true false u w) && decide (1920 < run false true u w) &&
      decide (1920 < run true true u w))))

def visit (u : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, v, a, b, z => decide (1920 < z + distance v a b)
  | n+1, w, v, a, b, z =>
    decide (1920 < z + distance v a b) ||
    ((b == 0 || check u w) && all16 fun c =>
      visit u n (w ++ [c]) (StripeStencil.next v) b c (z + least v a b c))

def test (u : ℕ) :=
  all16 fun c => c == 0 || visit u 8 [c] (StripeStencil.next u) 0 c (least u 0 0 c)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem pass (u : ℕ) (h : u < 3) : test u = true := by
  interval_cases u <;> decide +kernel

end Dipolar.StripEnumeration
