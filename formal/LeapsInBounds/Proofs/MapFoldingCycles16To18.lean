module

public import LeapsInBounds.Proofs.FoldingCycles
public import LeapsInBounds.Proofs.Staircase.Width16
public import LeapsInBounds.Proofs.Staircase.Width17
public import LeapsInBounds.Proofs.Staircase.Width18
public import LeapsInBounds.Proofs.StampFoldingSixteen
public import LeapsInBounds.Proofs.MapFoldingStripStep

/-!
Use stack reversal and the reflection fixing a middle row or column to
round each upper bound before the next application of the reserve argument.
For a strip, use the previous formal counts through width 16.
-/
namespace LeapsInBounds.Proofs.MapFoldingCycles16To18

open Folding

set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000

public theorem upper_2_16 : UpperBound 2 16 50482233752512 := by
  have base : UpperBound 2 16 50482233752544 :=
    TwinRows.upper_2_16
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 15) (by decide))
    (by decide) base (by decide)

public theorem upper_3_16 : UpperBound 3 16 1419087803524354065622080 := by
  have base : UpperBound 3 16 1419087803524354065622176 :=
    Gaps.Dual.Reserve.certificate (n := 15) upper_2_16
      StampFoldingSixteen.upper_sixteen (by decide +kernel)
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 3) (n := 16) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_4_16 : UpperBound 4 16 11842103988136698008382060542976 := by
  exact TwinRows.upper_4_16

public theorem upper_5_16 : UpperBound 5 16 31781432434267232716553562545742945248920320 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 15) (by decide)
      upper_4_16 upper_3_16 (by decide +kernel)

public theorem upper_6_16 : UpperBound 6 16 7184898358161680891473936857096864096021949165440 := by
  have base : UpperBound 6 16 7184898358161680891473936857096864096021949165568 :=
    TwinRows.upper_6_16
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 5 15) (by decide))
    (by decide) base (by decide)

public theorem upper_7_16 : UpperBound 7 16 1280472011637684993226387345099728478968317144607499879310612160 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 15) (by decide)
      upper_6_16 upper_5_16 (by decide +kernel)

private theorem stamp_17 : StampUpperBound 17 161242722 := by
  exact MapFoldingStripStep.extend_strip (m := 15) StampFoldingSixteen.upper_sixteen (by decide)

public theorem upper_2_17 : UpperBound 2 17 693061115096000 := by
  exact TwinRows.upper_2_17

public theorem upper_3_17 : UpperBound 3 17 136107010758445239164278032 := by
  have base : UpperBound 3 17 136107010758445239164278134 :=
    Gaps.Dual.Reserve.certificate (n := 16) upper_2_17
      stamp_17 (by decide +kernel)
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 3) (n := 17) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_4_17 : UpperBound 4 17 9106157090850400028540865627176896 := by
  have base : UpperBound 4 17 9106157090850400028540865627177024 :=
    TwinRows.upper_4_17
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 4) (n := 17) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_5_17 : UpperBound 5 17 219523058907880980182239037301809013394403619840 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 16) (by decide)
      upper_4_17 upper_3_17 (by decide +kernel)

public theorem upper_6_17 : UpperBound 6 17 348027400466710079246095744579196734678955240145750768 := by
  have base : UpperBound 6 17 348027400466710079246095744579196734678955240145751040 :=
    TwinRows.upper_6_17
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 6) (n := 17) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_7_17 : UpperBound 7 17 399136627717012013929603609488711168569486928857247971495485340883984 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 16) (by decide)
      upper_6_17 upper_5_17 (by decide +kernel)

private theorem stamp_18 : StampUpperBound 18 1536548292 := by
  exact MapFoldingStripStep.extend_strip (m := 16) stamp_17 (by decide)

public theorem upper_2_18 : UpperBound 2 18 4123901392652376 := by
  have base : UpperBound 2 18 4123901392652384 :=
    TwinRows.upper_2_18
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 17) (by decide))
    (by decide) base (by decide)

public theorem upper_3_18 : UpperBound 3 18 4605829820418829157607617568 := by
  exact Gaps.Dual.Reserve.certificate (n := 17) upper_2_18
      stamp_18 (by decide +kernel)

public theorem upper_4_18 : UpperBound 4 18 114984110771804386740725731033470864 := by
  have base : UpperBound 4 18 114984110771804386740725731033470976 :=
    TwinRows.upper_4_18
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 3 17) (by decide))
    (by decide) base (by decide)

public theorem upper_5_18 : UpperBound 5 18 20644419127248747135540976307644723469288395092120 := by
  have base : UpperBound 5 18 20644419127248747135540976307644723469288395092300 :=
    Gaps.Dual.Reserve.packed_price (m := 2) (n := 17) (by decide)
      upper_4_18 upper_3_18 (by decide +kernel)
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 5) (n := 18) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_6_18 : UpperBound 6 18 8352419252136619750728507299471487658970131868148678456 := by
  have base : UpperBound 6 18 8352419252136619750728507299471487658970131868148678656 :=
    TwinRows.upper_6_18
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 5 17) (by decide))
    (by decide) base (by decide)

public theorem upper_7_18 : UpperBound 7 18 148370341172083953110522266819772286903427144231198521824560885322193048 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 17) (by decide)
      upper_6_18 upper_5_18 (by decide +kernel)

end LeapsInBounds.Proofs.MapFoldingCycles16To18
