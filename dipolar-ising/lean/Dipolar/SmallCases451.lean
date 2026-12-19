module

public import Dipolar.SmallCases442

/-!
# Crossing 4, width 5 and initial residue 1
-/

@[expose] public section
open Dipolar.SecondLevels (Span)
open Dipolar.SmallScan (check fit)
namespace Dipolar.SmallCases451

def row (a b : ℕ) := SmallReserve.all5 fun c => check ⟨a,b,c⟩ 4 5 1

set_option maxRecDepth 30000
set_option maxHeartbeats 180000000

private theorem cell11 : row 1 1 = true := by decide +kernel
private theorem cell12 : row 1 2 = true := by decide +kernel
private theorem cell13 : row 1 3 = true := by decide +kernel
private theorem cell14 : row 1 4 = true := by decide +kernel
private theorem cell15 : row 1 5 = true := by decide +kernel
private theorem cell21 : row 2 1 = true := by decide +kernel
private theorem cell22 : row 2 2 = true := by decide +kernel
private theorem cell23 : row 2 3 = true := by decide +kernel
private theorem cell24 : row 2 4 = true := by decide +kernel
private theorem cell25 : row 2 5 = true := by decide +kernel
private theorem cell31 : row 3 1 = true := by decide +kernel
private theorem cell32 : row 3 2 = true := by decide +kernel
private theorem cell33 : row 3 3 = true := by decide +kernel
private theorem cell34 : row 3 4 = true := by decide +kernel
private theorem cell35 : row 3 5 = true := by decide +kernel
private theorem cell41 : row 4 1 = true := by decide +kernel
private theorem cell42 : row 4 2 = true := by decide +kernel
private theorem cell43 : row 4 3 = true := by decide +kernel
private theorem cell44 : row 4 4 = true := by decide +kernel
private theorem cell45 : row 4 5 = true := by decide +kernel
private theorem cell51 : row 5 1 = true := by decide +kernel
private theorem cell52 : row 5 2 = true := by decide +kernel
private theorem cell53 : row 5 3 = true := by decide +kernel
private theorem cell54 : row 5 4 = true := by decide +kernel
private theorem cell55 : row 5 5 = true := by decide +kernel

theorem verified {n : Span} (p : SecondLevels.positive n) (q : fit 4 n) :
    check n 4 5 1 = true := by
  have j : (SmallReserve.all5 fun a => SmallReserve.all5 fun b => row a b) = true := by
    simp only [SmallReserve.all5,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨cell11,cell12⟩,⟨cell13,cell14⟩⟩,cell15⟩,⟨⟨⟨cell21,cell22⟩,⟨cell23,cell24⟩⟩,cell25⟩⟩,⟨⟨⟨⟨cell31,cell32⟩,⟨cell33,cell34⟩⟩,cell35⟩,⟨⟨⟨cell41,cell42⟩,⟨cell43,cell44⟩⟩,cell45⟩⟩⟩,
      ⟨⟨⟨cell51,cell52⟩,⟨cell53,cell54⟩⟩,cell55⟩⟩
  have g := SmallReserve.five (SmallReserve.five j p.1 q.1) p.2.1 q.2.1
  exact SmallReserve.five (f := fun c => check ⟨n.a,n.b,c⟩ 4 5 1) g p.2.2 q.2.2.1

end Dipolar.SmallCases451
