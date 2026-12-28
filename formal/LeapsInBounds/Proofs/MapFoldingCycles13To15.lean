module

public import LeapsInBounds.Proofs.FoldingCycles
public import LeapsInBounds.Proofs.Staircase.Width13
public import LeapsInBounds.Proofs.Staircase.Width14
public import LeapsInBounds.Proofs.Staircase.Width15
public import LeapsInBounds.Proofs.StampFoldingThirteen
public import LeapsInBounds.Proofs.StampFoldingFourteen
public import LeapsInBounds.Proofs.StampFoldingFifteen

/-!
Use stack reversal and the reflection fixing a middle row or column to
round each upper bound before the next application of the reserve argument.
For a strip, use the previous formal counts through width 16.
-/
namespace LeapsInBounds.Proofs.MapFoldingCycles13To15

open Folding

set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000

public theorem upper_2_13 : UpperBound 2 13 106350321376 := by
  have base : UpperBound 2 13 106350321408 :=
    TwinRows.upper_2_13
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 12) (by decide))
    (by decide) base (by decide)

public theorem upper_3_13 : UpperBound 3 13 16429642475840390940 := by
  exact Gaps.Dual.Reserve.certificate (n := 12) upper_2_13
      StampFoldingThirteen.upper_thirteen (by decide +kernel)

public theorem upper_4_13 : UpperBound 4 13 93672167877901995850915200 := by
  exact TwinRows.upper_4_13

public theorem upper_5_13 : UpperBound 5 13 618970047275614583940996823633459200 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 12) (by decide)
      upper_4_13 upper_3_13 (by decide +kernel)

public theorem upper_6_13 : UpperBound 6 13 236238471056004538428697048980945584972544 := by
  have base : UpperBound 6 13 236238471056004538428697048980945584972800 :=
    TwinRows.upper_6_13
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 6) (n := 13) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_7_13 : UpperBound 7 13 34514708626109498672359620107607889545229905617028480 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 12) (by decide)
      upper_6_13 upper_5_13 (by decide +kernel)

public theorem upper_2_14 : UpperBound 2 14 626817805152 := by
  exact TwinRows.upper_2_14

public theorem upper_3_14 : UpperBound 3 14 489630110303400385872 := by
  exact Gaps.Dual.Reserve.certificate (n := 13) upper_2_14
      StampFoldingFourteen.upper_fourteen (by decide +kernel)

public theorem upper_4_14 : UpperBound 4 14 1190237714272103615831798736 := by
  have base : UpperBound 4 14 1190237714272103615831798784 :=
    TwinRows.upper_4_14
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 3 13) (by decide))
    (by decide) base (by decide)

public theorem upper_5_14 : UpperBound 5 14 52406308337517609436583195157400586560 := by
  have base : UpperBound 5 14 52406308337517609436583195157400586700 :=
    Gaps.Dual.Reserve.packed_price (m := 2) (n := 13) (by decide)
      upper_4_14 upper_3_14 (by decide +kernel)
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 5) (n := 14) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_6_14 : UpperBound 6 14 5789160490628501862791399501150086089093048 := by
  have base : UpperBound 6 14 5789160490628501862791399501150086089093120 :=
    TwinRows.upper_6_14
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 5 13) (by decide))
    (by decide) base (by decide)

public theorem upper_7_14 : UpperBound 7 14 11626033276484861283711261839166083074735662211462442808 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 13) (by decide)
      upper_6_14 upper_5_14 (by decide +kernel)

public theorem upper_2_15 : UpperBound 2 15 8518349273520 := by
  have base : UpperBound 2 15 8518349273556 :=
    TwinRows.upper_2_15
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 14) (by decide))
    (by decide) base (by decide)

public theorem upper_3_15 : UpperBound 3 15 44503521269139997613820 := by
  exact Gaps.Dual.Reserve.certificate (n := 14) upper_2_15
      StampFoldingFifteen.upper_fifteen (by decide +kernel)

public theorem upper_4_15 : UpperBound 4 15 935197121243444709106962923520 := by
  have base : UpperBound 4 15 935197121243444709106962923712 :=
    TwinRows.upper_4_15
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 4) (n := 15) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_5_15 : UpperBound 5 15 355269451888343856107735700834457854038400 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 14) (by decide)
      upper_4_15 upper_3_15 (by decide +kernel)

public theorem upper_6_15 : UpperBound 6 15 296657154680422111062410401865947999752114133440 := by
  have base : UpperBound 6 15 296657154680422111062410401865947999752114133504 :=
    TwinRows.upper_6_15
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 6) (n := 15) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_7_15 : UpperBound 7 15 3649224671619831522976447168753604304128558716739646774723840 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 14) (by decide)
      upper_6_15 upper_5_15 (by decide +kernel)

end LeapsInBounds.Proofs.MapFoldingCycles13To15
