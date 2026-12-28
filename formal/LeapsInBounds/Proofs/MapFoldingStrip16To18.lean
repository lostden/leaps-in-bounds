module

public import LeapsInBounds.Proofs.Staircase.Width16
public import LeapsInBounds.Proofs.Staircase.Width17
public import LeapsInBounds.Proofs.Staircase.Width18
public import LeapsInBounds.Proofs.StampFoldingSixteen
public import LeapsInBounds.Proofs.MapFoldingStripStep

/-!
Use a smaller bound for the one-row strip in Ada Folio's reserve
inequalities. The two-, four- and six-row bounds stay unchanged.
-/
namespace LeapsInBounds.Proofs.MapFoldingStrip16To18

open Folding

set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000

public theorem upper_3_16 : UpperBound 3 16 1419087803525253559662672 := by
  exact Gaps.Dual.Reserve.certificate (n := 15) TwinRows.upper_2_16
    StampFoldingSixteen.upper_sixteen (by decide +kernel)

public theorem upper_5_16 : UpperBound 5 16 31781432434267311035293210075583833769153280 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 15) (by decide)
    TwinRows.upper_4_16 upper_3_16 (by decide +kernel)

public theorem upper_7_16 : UpperBound 7 16 1280472011637686599089827424183725549604093085633170000418463664 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 15) (by decide)
    TwinRows.upper_6_16 upper_5_16 (by decide +kernel)

private theorem stamp_17 : StampUpperBound 17 161242722 := by
  exact MapFoldingStripStep.extend_strip (m := 15) StampFoldingSixteen.upper_sixteen (by decide)

public theorem upper_3_17 : UpperBound 3 17 136107010758445239164278134 := by
  exact Gaps.Dual.Reserve.certificate (n := 16) TwinRows.upper_2_17
    stamp_17 (by decide +kernel)

public theorem upper_5_17 : UpperBound 5 17 219523058907880980182239037405214419088107333925 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 16) (by decide)
    TwinRows.upper_4_17 upper_3_17 (by decide +kernel)

public theorem upper_7_17 : UpperBound 7 17 399136627717012013929603609520170221637660873085728976415861095356956 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 16) (by decide)
    TwinRows.upper_6_17 upper_5_17 (by decide +kernel)

private theorem stamp_18 : StampUpperBound 18 1536548292 := by
  exact MapFoldingStripStep.extend_strip (m := 16) stamp_17 (by decide)

public theorem upper_3_18 : UpperBound 3 18 4605829820418829157607617568 := by
  exact Gaps.Dual.Reserve.certificate (n := 17) TwinRows.upper_2_18
    stamp_18 (by decide +kernel)

public theorem upper_5_18 : UpperBound 5 18 20644419127248747135540976307644736367941772853650 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 17) (by decide)
    TwinRows.upper_4_18 upper_3_18 (by decide +kernel)

public theorem upper_7_18 : UpperBound 7 18 148370341172083953110522266819772334776991671174851735783426963215771012 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 17) (by decide)
    TwinRows.upper_6_18 upper_5_18 (by decide +kernel)

end LeapsInBounds.Proofs.MapFoldingStrip16To18
