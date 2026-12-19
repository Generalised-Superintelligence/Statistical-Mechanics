module

public import Dipolar.SecondReserve

/-!
# Exhaustion at width 2 with initial residue 0
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan
namespace Dipolar.SecondCases20

def row (a b : ℕ) :=
  (check ⟨a,b,1⟩ 2 0 && check ⟨a,b,2⟩ 2 0) &&
  (check ⟨a,b,3⟩ 2 0 && check ⟨a,b,4⟩ 2 0)

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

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

theorem verified {n : Span} (p : SecondLevels.positive n) (q : SecondLevels.short n) :
    check n 2 0 = true := by
  have h : (SecondReserve.all4 fun a => SecondReserve.all4 fun b => row a b) = true := by
    simp only [SecondReserve.all4,Bool.and_eq_true]
    exact ⟨⟨⟨⟨cell11,cell12⟩,⟨cell13,cell14⟩⟩,⟨⟨cell21,cell22⟩,⟨cell23,cell24⟩⟩⟩,
      ⟨⟨⟨cell31,cell32⟩,⟨cell33,cell34⟩⟩,⟨⟨cell41,cell42⟩,⟨cell43,cell44⟩⟩⟩⟩
  have g := SecondReserve.four (SecondReserve.four h p.1 q.1) p.2.1 q.2.1
  exact SecondReserve.four (f := fun c => check ⟨n.a,n.b,c⟩ 2 0) g p.2.2 q.2.2

end Dipolar.SecondCases20
