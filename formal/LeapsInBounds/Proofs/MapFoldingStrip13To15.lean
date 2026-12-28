module

public import LeapsInBounds.Proofs.Staircase.Width13
public import LeapsInBounds.Proofs.Staircase.Width14
public import LeapsInBounds.Proofs.Staircase.Width15
public import LeapsInBounds.Proofs.StampFoldingThirteen
public import LeapsInBounds.Proofs.StampFoldingFourteen
public import LeapsInBounds.Proofs.StampFoldingFifteen

/-!
Use a smaller bound for the one-row strip in Ada Folio's reserve
inequalities. The two-, four- and six-row bounds stay unchanged.
-/
namespace LeapsInBounds.Proofs.MapFoldingStrip13To15

open Folding

set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000

public theorem upper_3_13 : UpperBound 3 13 16429642479855421245 := by
  exact Gaps.Dual.Reserve.certificate (n := 12) TwinRows.upper_2_13
    StampFoldingThirteen.upper_thirteen (by decide +kernel)

public theorem upper_5_13 : UpperBound 5 13 618970047275960585952289495959450600 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 12) (by decide)
    TwinRows.upper_4_13 upper_3_13 (by decide +kernel)

public theorem upper_7_13 : UpperBound 7 13 34514708626112857451673849962505460546749828157485885 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 12) (by decide)
    TwinRows.upper_6_13 upper_5_13 (by decide +kernel)

public theorem upper_3_14 : UpperBound 3 14 489630110303400385872 := by
  exact Gaps.Dual.Reserve.certificate (n := 13) TwinRows.upper_2_14
    StampFoldingFourteen.upper_fourteen (by decide +kernel)

public theorem upper_5_14 : UpperBound 5 14 52406308337517609436583195157400586700 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 13) (by decide)
    TwinRows.upper_4_14 upper_3_14 (by decide +kernel)

public theorem upper_7_14 : UpperBound 7 14 11626033276484861283711261839166083090778003174298065208 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 13) (by decide)
    TwinRows.upper_6_14 upper_5_14 (by decide +kernel)

public theorem upper_3_15 : UpperBound 3 15 44503521269296718383650 := by
  exact Gaps.Dual.Reserve.certificate (n := 14) TwinRows.upper_2_15
    StampFoldingFifteen.upper_fifteen (by decide +kernel)

public theorem upper_5_15 : UpperBound 5 15 355269451888345300193226281064748584644625 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 14) (by decide)
    TwinRows.upper_4_15 upper_3_15 (by decide +kernel)

public theorem upper_7_15 : UpperBound 7 15 3649224671619833993808544963259247157002026954351630045943840 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 14) (by decide)
    TwinRows.upper_6_15 upper_5_15 (by decide +kernel)

end LeapsInBounds.Proofs.MapFoldingStrip13To15
