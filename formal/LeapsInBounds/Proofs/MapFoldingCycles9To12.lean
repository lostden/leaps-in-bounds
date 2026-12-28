module

public import LeapsInBounds.Proofs.FoldingCycles
public import LeapsInBounds.Proofs.Staircase.Width9
public import LeapsInBounds.Proofs.Staircase.Width10
public import LeapsInBounds.Proofs.Staircase.Width11
public import LeapsInBounds.Proofs.Staircase.Width12
public import LeapsInBounds.Proofs.StampFoldingNine
public import LeapsInBounds.Proofs.StampFoldingTen
public import LeapsInBounds.Proofs.StampFoldingEleven
public import LeapsInBounds.Proofs.StampFoldingTwelve
public import LeapsInBounds.Proofs.Staircase.Edge

/-!
Use stack reversal and the reflection fixing a middle row or column to
round each upper bound before the next application of the reserve argument.
For a strip, use the previous formal counts through width 16.
-/
namespace LeapsInBounds.Proofs.MapFoldingCycles9To12

open Folding

set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000

public theorem upper_7_8 : UpperBound 7 8 62126788358689957268782327685312 := by
  have base : UpperBound 7 8 62126788358689957268782327685440 :=
    TwinRows.upper_7_8
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 7) (n := 8) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_2_9 : UpperBound 2 9 17732772 := by
  have base : UpperBound 2 9 17732792 :=
    TwinRows.upper_2_9
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 8) (by decide))
    (by decide) base (by decide)

public theorem upper_3_9 : UpperBound 3 9 3500531947584 := by
  exact Gaps.Dual.Reserve.certificate (n := 8) upper_2_9
      StampFoldingNine.upper_nine (by decide +kernel)

public theorem upper_4_9 : UpperBound 4 9 829831192057747152 := by
  have base : UpperBound 4 9 829831192057747200 :=
    TwinRows.upper_4_9
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 4) (n := 9) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_5_9 : UpperBound 5 9 2354184285971289669082080 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 8) (by decide)
      upper_4_9 upper_3_9 (by decide +kernel)

public theorem upper_6_9 : UpperBound 6 9 107663598345598002445833514944 := by
  have base : UpperBound 6 9 107663598345598002445833515008 :=
    TwinRows.upper_6_9
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 6) (n := 9) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_7_9 : UpperBound 7 9 3166160052310390282906106896214995776 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 8) (by decide)
      upper_6_9 upper_5_9 (by decide +kernel)

public theorem upper_2_10 : UpperBound 2 10 102513280 := by
  have base : UpperBound 2 10 102513296 :=
    TwinRows.upper_2_10
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 9) (by decide))
    (by decide) base (by decide)

public theorem upper_3_10 : UpperBound 3 10 87618269284800 := by
  exact Gaps.Dual.Reserve.certificate (n := 9) upper_2_10
      StampFoldingTen.upper_ten (by decide +kernel)

public theorem upper_4_10 : UpperBound 4 10 10652535763062952640 := by
  have base : UpperBound 4 10 10652535763062952704 :=
    TwinRows.upper_4_10
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 3 9) (by decide))
    (by decide) base (by decide)

public theorem upper_5_10 : UpperBound 5 10 176100607841848979466874400 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 9) (by decide)
      upper_4_10 upper_3_10 (by decide +kernel)

public theorem upper_6_10 : UpperBound 6 10 2740696459007561386114247176080 := by
  have base : UpperBound 6 10 2740696459007561386114247176192 :=
    TwinRows.upper_6_10
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 5 9) (by decide))
    (by decide) base (by decide)

public theorem upper_7_10 : UpperBound 7 10 1046712208127673742875473281814640491280 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 9) (by decide)
      upper_6_10 upper_5_10 (by decide +kernel)

public theorem upper_2_11 : UpperBound 2 11 1354929400 := by
  have base : UpperBound 2 11 1354929420 :=
    TwinRows.upper_2_11
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 10) (by decide))
    (by decide) base (by decide)

public theorem upper_3_11 : UpperBound 3 11 6975655961606244 := by
  have base : UpperBound 3 11 6975655961606310 :=
    Gaps.Dual.Reserve.certificate (n := 10) upper_2_11
      StampFoldingEleven.upper_eleven (by decide +kernel)
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 3) (n := 11) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_4_11 : UpperBound 4 11 9056580606201208220624 := by
  have base : UpperBound 4 11 9056580606201208220736 :=
    TwinRows.upper_4_11
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 4) (n := 11) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_5_11 : UpperBound 5 11 1162784678859401687541240698360 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 10) (by decide)
      upper_4_11 upper_3_11 (by decide +kernel)

public theorem upper_6_11 : UpperBound 6 11 171129690271556044077367240376069616 := by
  have base : UpperBound 6 11 171129690271556044077367240376069632 :=
    TwinRows.upper_6_11
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 6) (n := 11) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_7_11 : UpperBound 7 11 332383775263675968482578652894836737006655720 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 10) (by decide)
      upper_6_11 upper_5_11 (by decide +kernel)

public theorem upper_2_12 : UpperBound 2 12 7924563600 := by
  have base : UpperBound 2 12 7924563616 :=
    TwinRows.upper_2_12
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 1 11) (by decide))
    (by decide) base (by decide)

public theorem upper_3_12 : UpperBound 3 12 192116903005816992 := by
  have base : UpperBound 3 12 192116903005817064 :=
    Gaps.Dual.Reserve.certificate (n := 11) upper_2_12
      StampFoldingTwelve.upper_twelve (by decide +kernel)
  exact FoldingCycles.tighten
    (FoldingCycles.fourEither (m := 3) (n := 12) (by decide) (by decide) (by decide))
    (by decide) base (by decide)

public theorem upper_4_12 : UpperBound 4 12 115580867625070345139136 := by
  have base : UpperBound 4 12 115580867625070345139200 :=
    TwinRows.upper_4_12
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 3 11) (by decide))
    (by decide) base (by decide)

public theorem upper_5_12 : UpperBound 5 12 92727442182878568924036164239200 := by
  exact Gaps.Dual.Reserve.packed_price (m := 2) (n := 11) (by decide)
      upper_4_12 upper_3_12 (by decide +kernel)

public theorem upper_6_12 : UpperBound 6 12 4260105152687555698740744277086740352 := by
  have base : UpperBound 6 12 4260105152687555698740744277086740480 :=
    TwinRows.upper_6_12
  exact FoldingCycles.tighten
    (FoldingCycles.multiple (Gaps.Dual.corner 5 11) (by decide))
    (by decide) base (by decide)

public theorem upper_7_12 : UpperBound 7 12 109582925468372223679257027382839238337274504192 := by
  exact Gaps.Dual.Reserve.packed_price (m := 4) (n := 11) (by decide)
      upper_6_12 upper_5_12 (by decide +kernel)

end LeapsInBounds.Proofs.MapFoldingCycles9To12
