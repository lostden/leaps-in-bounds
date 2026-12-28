module
public import LeapsInBounds.Proofs.Staircase.Reserve
public import LeapsInBounds.Proofs.MapFoldingTranspose

/-!
A one-column specialization of the row insertion bound.

Fix the level of the last stamp of the old strip. After transposition a new
stamp is a row of length one. There are no horizontal steps in that row,
so each rooted extension bound in Reserve.casesOn reduces to the initial
number of slots. This gives a multiplier of floor(n/2) + 1 for the rooted
count on passing from n stamps to n+1.
-/
namespace LeapsInBounds.Proofs.MapFoldingStripStep

open Folding Gaps Gaps.Returns Gaps.Dual Gaps.Dual.Separation
open Gaps.Dual.Reserve MapFoldingTranspose

private theorem one_column (m : ℕ) :
    Nat.card (Root m 0) ≤ Nat.card (Pointed (corner m 0)) * reps m := by
  have slots (q : Pointed (corner m 0)) :
      Nat.card {s : Root m 0 // rootedBase s = q} ≤ reps m := by
    have h := (Reserve.casesOn q).2
    simpa only [rate, fees, init, Nat.zero_add, Nat.mul_one] using h
  have h := weighted (@rootedBase m 0) (fun _ => False) (reps m) (reps m)
    (fun q _ => slots q) slots
  simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using h

public theorem extend_strip {m a b : ℕ} (h : StampUpperBound (m+1) a)
    (cost : (m+2) * (a / (m+1) * ((m+1)/2+1)) ≤ b) :
    StampUpperBound (m+2) b := by
  unfold StampUpperBound UpperBound at h ⊢
  rw [count_transpose, rooted_count (corner m 0), Nat.mul_one] at h
  rw [count_transpose, rooted_count (incl (corner m 0)), Nat.mul_one]
  have t : Nat.card (Pointed (corner m 0)) ≤ a / (m+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm]
    exact h
  refine le_trans (Nat.mul_le_mul_left _ ((one_column m).trans ?_)) cost
  exact Nat.mul_le_mul_right _ t

end LeapsInBounds.Proofs.MapFoldingStripStep
