module

public import Dipolar.ReferenceCode

/-!
# Exact coefficient tests on the three frequency rectangles

The last rectangle uses a constant charge and is independent of
the splitting offset. Its two tests therefore coincide.
-/

@[expose] public section
open Dipolar.ReferenceCode Dipolar.WindowProfile

namespace Dipolar.ReferenceSigns

set_option maxRecDepth 100000
set_option maxHeartbeats 500000000

theorem vertex : check .high 0 = true := by decide +kernel

theorem face_left : check .side 0 = true := by decide +kernel

theorem face_right : check .side 1 = true := by decide +kernel

theorem interior_left : check .near 0 = true := by decide +kernel

theorem interior_right : check .near 1 = true := by decide +kernel

theorem all (q : Zone) (r : ℕ) (e : r ≤ 1) : check q r = true := by
  cases q with
  | high => exact vertex
  | side => interval_cases r
            · exact face_left
            · exact face_right
  | near => interval_cases r
            · exact interior_left
            · exact interior_right

end Dipolar.ReferenceSigns
