module

public import Dipolar.AngularTable

/-!
# The 719 cells of the angular lower sum

Small groups keep the working set of each kernel reduction bounded.
All endpoints are integer multiples of 1/800.
-/

@[expose] public section
open Dipolar.AngularTable
namespace Dipolar.AngularCells

theorem add_assoc (x y z : Jet) : add (add x y) z = add x (add y z) := by
  simp [add,Nat.add_assoc]

theorem join (i n m : ℕ) :
    block i (n+m) = add (block i n) (block (i+n) m) := by
  induction m with
  | zero =>
    simp [block,add,zero]
  | succ m ih =>
    rw [← Nat.add_assoc,block,ih,block,add_assoc,Nat.add_assoc]

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem cell0 : block 1 19 = ⟨97267,0,0,0,0⟩ := by decide +kernel
private theorem cell1 : block 20 20 = ⟨309055,28,0,0,0⟩ := by decide +kernel
private theorem cell2 : block 40 20 = ⟨505144,249,0,0,0⟩ := by decide +kernel
private theorem cell3 : block 60 20 = ⟨684248,940,0,0,0⟩ := by decide +kernel
private theorem cell4 : block 80 20 = ⟨846550,2485,0,0,0⟩ := by decide +kernel
private theorem cell5 : block 100 20 = ⟨992357,5387,0,0,0⟩ := by decide +kernel
private theorem cell6 : block 120 20 = ⟨1122071,10222,0,0,0⟩ := by decide +kernel
private theorem cell7 : block 140 20 = ⟨1236163,17665,0,0,0⟩ := by decide +kernel
private theorem cell8 : block 160 20 = ⟨1335167,28468,14,0,0⟩ := by decide +kernel
private theorem cell9 : block 180 20 = ⟨1419672,43447,59,0,0⟩ := by decide +kernel
private theorem cell10 : block 200 20 = ⟨1490315,63511,152,0,0⟩ := by decide +kernel
private theorem cell11 : block 220 20 = ⟨1547762,89619,353,0,0⟩ := by decide +kernel
private theorem cell12 : block 240 20 = ⟨1592699,122776,751,0,0⟩ := by decide +kernel
private theorem cell13 : block 260 20 = ⟨1625830,163991,1499,0,0⟩ := by decide +kernel
private theorem cell14 : block 280 20 = ⟨1647848,214269,2846,0,0⟩ := by decide +kernel
private theorem cell15 : block 300 20 = ⟨1659398,274523,5176,2,0⟩ := by decide +kernel
private theorem cell16 : block 320 20 = ⟨1661094,345540,9074,28,0⟩ := by decide +kernel
private theorem cell17 : block 340 20 = ⟨1653437,427900,15395,90,0⟩ := by decide +kernel
private theorem cell18 : block 360 20 = ⟨1636845,521882,25367,231,0⟩ := by decide +kernel
private theorem cell19 : block 380 20 = ⟨1611570,627376,40677,556,0⟩ := by decide +kernel
private theorem cell20 : block 400 20 = ⟨1577710,743762,63615,1264,0⟩ := by decide +kernel
private theorem cell21 : block 420 20 = ⟨1535151,869788,97144,2748,10⟩ := by decide +kernel
private theorem cell22 : block 440 20 = ⟨1483573,1003410,145000,5751,61⟩ := by decide +kernel
private theorem cell23 : block 460 20 = ⟨1422422,1141612,211656,11631,198⟩ := by decide +kernel
private theorem cell24 : block 480 20 = ⟨1350938,1280170,302179,22761,593⟩ := by decide +kernel
private theorem cell25 : block 500 20 = ⟨1268206,1413347,421813,43142,1652⟩ := by decide +kernel
private theorem cell26 : block 520 20 = ⟨1173248,1533537,575154,79199,4390⟩ := by decide +kernel
private theorem cell27 : block 540 20 = ⟨1065229,1630823,764701,140707,11154⟩ := by decide +kernel
private theorem cell28 : block 560 20 = ⟨943722,1692653,988442,241447,27096⟩ := by decide +kernel
private theorem cell29 : block 580 20 = ⟨809182,1703729,1236131,398675,62851⟩ := by decide +kernel
private theorem cell30 : block 600 20 = ⟨663576,1646759,1483879,629420,138470⟩ := by decide +kernel
private theorem cell31 : block 620 20 = ⟨511235,1504944,1687577,939591,286996⟩ := by decide +kernel
private theorem cell32 : block 640 20 = ⟨359770,1267803,1777861,1300029,549546⟩ := by decide +kernel
private theorem cell33 : block 660 20 = ⟨220638,942281,1666044,1605711,938467⟩ := by decide +kernel
private theorem cell34 : block 680 20 = ⟨108332,569500,1284205,1641934,1328357⟩ := by decide +kernel
private theorem cell35 : block 700 20 = ⟨36016,237279,691461,1181687,1324908⟩ := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem sum : block 1 719 = ⟨39203440,22141675,13498225,8246604,4674749⟩ := by
  rw [join 1 699 20,cell35]
  rw [join 1 679 20,cell34]
  rw [join 1 659 20,cell33]
  rw [join 1 639 20,cell32]
  rw [join 1 619 20,cell31]
  rw [join 1 599 20,cell30]
  rw [join 1 579 20,cell29]
  rw [join 1 559 20,cell28]
  rw [join 1 539 20,cell27]
  rw [join 1 519 20,cell26]
  rw [join 1 499 20,cell25]
  rw [join 1 479 20,cell24]
  rw [join 1 459 20,cell23]
  rw [join 1 439 20,cell22]
  rw [join 1 419 20,cell21]
  rw [join 1 399 20,cell20]
  rw [join 1 379 20,cell19]
  rw [join 1 359 20,cell18]
  rw [join 1 339 20,cell17]
  rw [join 1 319 20,cell16]
  rw [join 1 299 20,cell15]
  rw [join 1 279 20,cell14]
  rw [join 1 259 20,cell13]
  rw [join 1 239 20,cell12]
  rw [join 1 219 20,cell11]
  rw [join 1 199 20,cell10]
  rw [join 1 179 20,cell9]
  rw [join 1 159 20,cell8]
  rw [join 1 139 20,cell7]
  rw [join 1 119 20,cell6]
  rw [join 1 99 20,cell5]
  rw [join 1 79 20,cell4]
  rw [join 1 59 20,cell3]
  rw [join 1 39 20,cell2]
  rw [join 1 19 20,cell1]
  rw [cell0]
  rfl

end Dipolar.AngularCells
