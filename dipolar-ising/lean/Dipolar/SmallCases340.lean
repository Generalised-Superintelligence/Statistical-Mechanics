module

public import Dipolar.SmallCases330

/-!
# Crossing 3, width 4 and initial residue 0
-/

@[expose] public section
open Dipolar.SecondLevels (Span)
open Dipolar.SmallScan (check fit)
namespace Dipolar.SmallCases340

def row (a b : ℕ) := SecondReserve.all4 fun c => check ⟨a,b,c⟩ 3 4 0

set_option maxRecDepth 30000
set_option maxHeartbeats 180000000

private theorem cell11 : row 1 1 = true := by decide +kernel
private theorem cell12 : row 1 2 = true := by decide +kernel
private theorem cell13 : row 1 3 = true := by decide +kernel
private theorem cell14 : row 1 4 = true := by decide +kernel
private theorem cell21 : row 2 1 = true := by decide +kernel
private theorem cell22 : row 2 2 = true := by decide +kernel
private theorem cell23 : row 2 3 = true := by decide +kernel
private theorem cell24 : row 2 4 = true := by decide +kernel
private theorem cell31 : row 3 1 = true := by decide +kernel
private theorem cell32 : row 3 2 = true := by decide +kernel
private theorem cell33 : row 3 3 = true := by decide +kernel
private theorem cell34 : row 3 4 = true := by decide +kernel
private theorem cell41 : row 4 1 = true := by decide +kernel
private theorem cell42 : row 4 2 = true := by decide +kernel
private theorem cell43 : row 4 3 = true := by decide +kernel
private theorem cell44 : row 4 4 = true := by decide +kernel

theorem verified {n : Span} (p : SecondLevels.positive n) (q : fit 3 n) :
    check n 3 4 0 = true := by
  have j : (SecondReserve.all4 fun a => SecondReserve.all4 fun b => row a b) = true := by
    simp only [SecondReserve.all4,Bool.and_eq_true]
    exact ⟨⟨⟨⟨cell11,cell12⟩,⟨cell13,cell14⟩⟩,⟨⟨cell21,cell22⟩,⟨cell23,cell24⟩⟩⟩,
      ⟨⟨⟨cell31,cell32⟩,⟨cell33,cell34⟩⟩,⟨⟨cell41,cell42⟩,⟨cell43,cell44⟩⟩⟩⟩
  have g := SecondReserve.four (SecondReserve.four j p.1 q.1) p.2.1 q.2.1
  exact SecondReserve.four (f := fun c => check ⟨n.a,n.b,c⟩ 3 4 0) g p.2.2 q.2.2.1

end Dipolar.SmallCases340
