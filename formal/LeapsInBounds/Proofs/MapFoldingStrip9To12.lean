module

public import LeapsInBounds.Proofs.Staircase.Width9
public import LeapsInBounds.Proofs.Staircase.Width10
public import LeapsInBounds.Proofs.Staircase.Width11
public import LeapsInBounds.Proofs.Staircase.Width12
public import LeapsInBounds.Proofs.StampFoldingNine
public import LeapsInBounds.Proofs.StampFoldingTen
public import LeapsInBounds.Proofs.StampFoldingEleven
public import LeapsInBounds.Proofs.StampFoldingTwelve

/-!
Use a smaller bound for the one-row strip in Ada Folio's reserve
inequalities. The two-, four- and six-row bounds stay unchanged.
-/
namespace LeapsInBounds.Proofs.MapFoldingStrip9To12

open Folding

set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000

public theorem upper_3_9 : UpperBound 3 9 3500535469032 := by
  exact Gaps.Dual.Reserve.certificate (n := 8) TwinRows.upper_2_9
    StampFoldingNine.upper_nine (by decide +kernel)

public theorem upper_5_9 : UpperBound 5 9 2354184313230169471061520 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 8) (by decide)
    TwinRows.upper_4_9 upper_3_9 (by decide +kernel)

public theorem upper_7_9 : UpperBound 7 9 3166160060345192657146823705818517142 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 8) (by decide)
    TwinRows.upper_6_9 upper_5_9 (by decide +kernel)

public theorem upper_3_10 : UpperBound 3 10 87618269284800 := by
  exact Gaps.Dual.Reserve.certificate (n := 9) TwinRows.upper_2_10
    StampFoldingTen.upper_ten (by decide +kernel)

public theorem upper_5_10 : UpperBound 5 10 176100607841848980105390300 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 9) (by decide)
    TwinRows.upper_4_10 upper_3_10 (by decide +kernel)

public theorem upper_7_10 : UpperBound 7 10 1046712208127673745087290816258973717740 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 9) (by decide)
    TwinRows.upper_6_10 upper_5_10 (by decide +kernel)

public theorem upper_3_11 : UpperBound 3 11 6975655961606310 := by
  exact Gaps.Dual.Reserve.certificate (n := 10) TwinRows.upper_2_11
    StampFoldingEleven.upper_eleven (by decide +kernel)

public theorem upper_5_11 : UpperBound 5 11 1162784678859401741573521095180 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 10) (by decide)
    TwinRows.upper_4_11 upper_3_11 (by decide +kernel)

public theorem upper_7_11 : UpperBound 7 11 332383775263675971430239704811938696179349680 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 10) (by decide)
    TwinRows.upper_6_11 upper_5_11 (by decide +kernel)

public theorem upper_3_12 : UpperBound 3 12 192116903005817064 := by
  exact Gaps.Dual.Reserve.certificate (n := 11) TwinRows.upper_2_12
    StampFoldingTwelve.upper_twelve (by decide +kernel)

public theorem upper_5_12 : UpperBound 5 12 92727442182878569457174024798040 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 11) (by decide)
    TwinRows.upper_4_12 upper_3_12 (by decide +kernel)

public theorem upper_7_12 : UpperBound 7 12 109582925468372224019751141931151276994534352704 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 11) (by decide)
    TwinRows.upper_6_12 upper_5_12 (by decide +kernel)

end LeapsInBounds.Proofs.MapFoldingStrip9To12
