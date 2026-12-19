module

public import Dipolar.FourierCover
public import Dipolar.FiniteWeights

/-!
# Full square tests at individual crossings

At h = 3 and 4 keep more of the axial remainder near the origin.
Elsewhere four closed regions suffice. A tile is specified by the
bit width, h, the two endpoints and their common denominator, the
radial and field constants, the coefficient table and the side.
-/

@[expose] public section
open Dipolar.CornerCore Dipolar.CornerChart Dipolar.FourierCover Dipolar.FiniteWeights

namespace Dipolar.FiniteCorners

set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

theorem square3 : Complete 3 132 := by
  have s1 := certified data3
    (show tile 200 3 0 1 5 3000 132 weights3 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := certified data3
    (show tile 200 3 1 5 5 528 132 weights3 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := certified data3
    (show tile 200 3 1 2 1 528 132 weights3 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s4 := certified data3
    (show tile 200 3 0 1 1 0 132 weights3 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s5 := certified data3
    (show tile 200 3 1 2 1 0 132 weights3 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at s1 s2 s3 s4 s5
  exact assemble data3 (((s1.join s2).join s3)) (s4.join s5)

theorem check3 : StripeBands.FieldTest 3 :=
  tests (by decide) square3 (by norm_num [EdgeIntervals.unit,Diagonal.slope,Diagonal.mid])

theorem square4 : Complete 4 110 := by
  have s1 := certified data4
    (show tile 200 4 0 1 8 1100 110 weights4 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := certified data4
    (show tile 200 4 1 8 8 440 110 weights4 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := certified data4
    (show tile 200 4 1 2 1 440 110 weights4 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s4 := certified data4
    (show tile 200 4 0 1 1 0 110 weights4 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s5 := certified data4
    (show tile 200 4 1 2 1 0 110 weights4 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at s1 s2 s3 s4 s5
  exact assemble data4 (((s1.join s2).join s3)) (s4.join s5)

theorem check4 : StripeBands.FieldTest 4 :=
  tests (by decide) square4 (by norm_num [EdgeIntervals.unit,Diagonal.slope,Diagonal.mid])

theorem square5 : Complete 5 94 := by
  have s1 := certified data5
    (show tile 270 5 0 1 1 376 94 weights5 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := certified data5
    (show tile 270 5 1 2 1 376 94 weights5 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := certified data5
    (show tile 270 5 0 1 1 0 94 weights5 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s4 := certified data5
    (show tile 270 5 1 2 1 0 94 weights5 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at s1 s2 s3 s4
  exact assemble data5 ((s1.join s2)) (s3.join s4)

theorem check5 : StripeBands.FieldTest 5 :=
  tests (by decide) square5 (by norm_num [EdgeIntervals.unit,Diagonal.slope,Diagonal.mid])

theorem square6 : Complete 6 82 := by
  have s1 := certified data6
    (show tile 270 6 0 1 1 328 82 weights6 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := certified data6
    (show tile 270 6 1 2 1 328 82 weights6 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := certified data6
    (show tile 270 6 0 1 1 0 82 weights6 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s4 := certified data6
    (show tile 270 6 1 2 1 0 82 weights6 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at s1 s2 s3 s4
  exact assemble data6 ((s1.join s2)) (s3.join s4)

theorem check6 : StripeBands.FieldTest 6 :=
  tests (by decide) square6 (by norm_num [EdgeIntervals.unit,Diagonal.slope,Diagonal.mid])

theorem square7 : Complete 7 73 := by
  have s1 := certified data7
    (show tile 270 7 0 1 1 292 73 weights7 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := certified data7
    (show tile 270 7 1 2 1 292 73 weights7 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := certified data7
    (show tile 270 7 0 1 1 0 73 weights7 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s4 := certified data7
    (show tile 270 7 1 2 1 0 73 weights7 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at s1 s2 s3 s4
  exact assemble data7 ((s1.join s2)) (s3.join s4)

theorem check7 : StripeBands.FieldTest 7 :=
  tests (by decide) square7 (by norm_num [EdgeIntervals.unit,Diagonal.slope,Diagonal.mid])

theorem square8 : Complete 8 66 := by
  have s1 := certified data8
    (show tile 270 8 0 1 1 264 66 weights8 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := certified data8
    (show tile 270 8 1 2 1 264 66 weights8 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := certified data8
    (show tile 270 8 0 1 1 0 66 weights8 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s4 := certified data8
    (show tile 270 8 1 2 1 0 66 weights8 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at s1 s2 s3 s4
  exact assemble data8 ((s1.join s2)) (s3.join s4)

theorem check8 : StripeBands.FieldTest 8 :=
  tests (by decide) square8 (by norm_num [EdgeIntervals.unit,Diagonal.slope,Diagonal.mid])

theorem square9 : Complete 9 60 := by
  have s1 := certified data9
    (show tile 270 9 0 1 1 240 60 weights9 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := certified data9
    (show tile 270 9 1 2 1 240 60 weights9 false = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s3 := certified data9
    (show tile 270 9 0 1 1 0 60 weights9 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  have s4 := certified data9
    (show tile 270 9 1 2 1 0 60 weights9 true = true by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at s1 s2 s3 s4
  exact assemble data9 ((s1.join s2)) (s3.join s4)

theorem check9 : StripeBands.FieldTest 9 :=
  tests (by decide) square9 (by norm_num [EdgeIntervals.unit,Diagonal.slope,Diagonal.mid])

end Dipolar.FiniteCorners
