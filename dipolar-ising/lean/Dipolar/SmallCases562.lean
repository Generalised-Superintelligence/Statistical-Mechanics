module

public import Dipolar.SmallCases554

/-!
# Crossing 5, width 6 and initial residue 2
-/

@[expose] public section
open Dipolar.SecondLevels (Span)
open Dipolar.SmallScan (check fit)
namespace Dipolar.SmallCases562

set_option maxRecDepth 30000
set_option maxHeartbeats 180000000

private theorem cell1 : check ⟨1,1,1⟩ 5 6 2 = true := by decide +kernel
private theorem cell2 : check ⟨2,1,1⟩ 5 6 2 = true := by decide +kernel
private theorem cell3 : check ⟨3,1,1⟩ 5 6 2 = true := by decide +kernel
private theorem cell4 : check ⟨4,1,1⟩ 5 6 2 = true := by decide +kernel

theorem verified {n : Span} (p : SecondLevels.positive n) (q : fit 5 n) :
    check n 5 6 2 = true := by
  have g : (SecondReserve.all4 fun a => check ⟨a,1,1⟩ 5 6 2) = true := by
    simp only [SecondReserve.all4,Bool.and_eq_true]
    exact ⟨⟨cell1,cell2⟩,⟨cell3,cell4⟩⟩
  have b := q.2.2.2 rfl
  rw [show n = ⟨n.a,1,1⟩ from congrArg₂ (Span.mk n.a) b.1 b.2]
  exact SecondReserve.four (f := fun a => check ⟨a,1,1⟩ 5 6 2) g p.1 q.1

end Dipolar.SmallCases562
