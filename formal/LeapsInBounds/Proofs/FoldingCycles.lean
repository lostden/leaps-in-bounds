module
public import LeapsInBounds.Proofs.Staircase.Deletion
public import LeapsInBounds.Proofs.MapFoldingTranspose

/-!
Reversing all nonzero levels is a fixed-point-free involution on stacks
rooted at a prescribed cell, as soon as there are at least three cells.
Combine this with Gaps.Dual.rooted_count to round bounds in both directions.
-/

namespace LeapsInBounds.Proofs.FoldingCycles
open Folding Gaps Gaps.Returns Gaps.Dual

private theorem pairs {α : Type} [Finite α] (f : α → α)
    (inv : Function.Involutive f) (free : ∀ x, f x ≠ x) :
    2 ∣ Nat.card α := by
  classical
  let g := Finite.equivFin α
  let p (x : α) := g x < g (f x)
  have turn (x : α) : p (f x) ↔ ¬ p x := by
    have h : g (f x) ≠ g x := fun e => free x (g.injective e)
    unfold p
    rw [inv x, not_lt]
    exact lt_iff_le_and_ne.trans ⟨And.left, fun a => ⟨a,h⟩⟩
  let e : {x // p x} ≃ {x // ¬ p x} :=
    ⟨fun a => ⟨f a.val, fun h => (turn a.val).mp h a.property⟩,
      fun a => ⟨f a.val, (turn a.val).mpr a.property⟩,
      fun a => Subtype.ext (inv a.val), fun a => Subtype.ext (inv a.val)⟩
  have card := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, Nat.card_congr e] at card
  exact ⟨Nat.card {x // ¬ p x}, by simpa only [two_mul] using card.symm⟩

private def back {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.val = 0 then i else ⟨k-i.val,by omega⟩

private lemma level {k : ℕ} (i : Fin k) :
    (back i).val = if i.val=0 then 0 else k-i.val := by
  unfold back
  split_ifs <;> simp_all

private lemma twice {k : ℕ} (i : Fin k) : back (back i) = i := by
  apply Fin.ext
  rw [level,level]
  split_ifs <;> omega

private def reflect (k : ℕ) : Fin k ≃ Fin k :=
  ⟨back, back, twice, twice⟩

private lemma cross {k : ℕ} (a b c d : Fin k)
    (h : Cross (back a).val (back b).val (back c).val (back d).val) :
    Cross a.val b.val c.val d.val := by
  rw [level,level,level,level] at h
  unfold Cross at *
  split_ifs at h <;> omega

variable {m n : ℕ}
private def reverse (s : Grid m n) : Grid m n :=
  ⟨s.val.trans (reflect (m*n)), by
    constructor
    · intro a b c d e f g h j z
      exact s.property.1 a b c d e f g h j (cross _ _ _ _ z)
    · intro a b c d e f g h j z
      exact s.property.2 a b c d e f g h j (cross _ _ _ _ z)⟩

private def reversePointed {q : Fin m × Fin n} (s : Pointed q) : Pointed q :=
  ⟨reverse s.val, by
    change (back (s.val.val q)).val = 0
    rw [level, s.property]
    rfl⟩

public theorem multiple (q : Fin m × Fin n) (size : 3 ≤ m*n) :
    (m*n)*2 ∣ count m n := by
  have invol : Function.Involutive (reversePointed (q:=q)) := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact twice (s.val.val x)
  have free (s : Pointed q) : reversePointed s ≠ s := by
    intro h
    let i : Fin (m*n) := ⟨1,by omega⟩
    obtain ⟨x,hx⟩ := s.val.val.surjective i
    have e : back (s.val.val x) = s.val.val x :=
      congrArg (fun u : Pointed q => u.val.val x) h
    rw [hx] at e
    have lev := congrArg Fin.val e
    rw [level] at lev
    change m*n-1 = 1 at lev
    omega
  rw [rooted_count q]
  exact Nat.mul_dvd_mul_left _ (pairs reversePointed invol free)

public theorem round_upper {A B : ℕ} (q : Fin m × Fin n) (size : 3 ≤ m*n)
    (h : UpperBound m n A) (bound : A / (m*n*2) * (m*n*2) ≤ B) :
    UpperBound m n B := by
  unfold UpperBound at *
  obtain ⟨t,ht⟩ := multiple q size
  rw [ht, Nat.mul_comm] at h ⊢
  exact (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by omega)).mpr h)).trans bound

private def flipCell (m n : ℕ) : Fin m × Fin n ≃ Fin m × Fin n :=
  ⟨fun v => (v.1.rev,v.2),fun v => (v.1.rev,v.2),
    fun x => by simp, fun x => by simp⟩

private lemma flip_cell (v : Fin m × Fin n) :
    flipCell m n v = (v.1.rev,v.2) := rfl

private def flipRows (s : Grid m n) : Grid m n :=
  ⟨(flipCell m n).trans s.val, by
    constructor
    · intro a b c d e f g h j z
      apply s.property.1 (flipCell m n b) (flipCell m n a) (flipCell m n d) (flipCell m n c)
      · simp only [flip_cell,Fin.val_rev]; omega
      · exact f.symm
      · simp only [flip_cell,Fin.val_rev]; omega
      · exact h.symm
      · simp only [flip_cell,Fin.val_rev]; omega
      · simp only [Equiv.trans_apply,Cross] at z
        simpa only [Cross, Nat.min_comm (s.val (flipCell m n b)).val,
          Nat.max_comm (s.val (flipCell m n b)).val,
          Nat.min_comm (s.val (flipCell m n d)).val,
          Nat.max_comm (s.val (flipCell m n d)).val] using z
    · intro a b c d e f g h j z
      exact s.property.2 (flipCell m n a) (flipCell m n b) (flipCell m n c) (flipCell m n d)
        e (congrArg Fin.rev f) g (congrArg Fin.rev h) j z⟩

private lemma middle_fixed (r : Fin m) (hr : m=2*r.val+1) (v : Fin n) :
    flipCell m n (r,v) = (r,v) := by
  have e : r.rev = r := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [flip_cell]
  simp [e]

private theorem splitCard {α : Type} [Finite α] (p : α → Prop) (f : α → α)
    (inv : Function.Involutive f) (turn : ∀ x, p (f x) ↔ ¬ p x) :
    Nat.card α = 2 * Nat.card {x // p x} := by
  classical
  let e : {x // p x} ≃ {x // ¬ p x} :=
    ⟨fun a => ⟨f a.val, fun h => (turn a.val).mp h a.property⟩,
      fun a => ⟨f a.val, (turn a.val).mpr a.property⟩,
      fun a => Subtype.ext (inv a.val), fun a => Subtype.ext (inv a.val)⟩
  have card := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, ←Nat.card_congr e] at card
  simpa only [two_mul] using card.symm

/-- Fix a cell of the middle row at level zero. Reflecting the sheet about
that row fixes the other two marked cells. Reversing the cyclic order
interchanges which of the two is higher. -/
public theorem four (hm : 3 ≤ m) (hn : 3 ≤ n) (odd : m%2=1) :
    (m*n)*4 ∣ count m n := by
  let r : Fin m := ⟨m/2,by omega⟩
  have hr : m=2*r.val+1 := by dsimp [r]; omega
  let q : Fin m × Fin n := (r,⟨0,by omega⟩)
  let a : Fin m × Fin n := (r,⟨1,by omega⟩)
  let b : Fin m × Fin n := (r,⟨2,by omega⟩)
  have fa : flipCell m n a = a := middle_fixed r hr _
  have fb : flipCell m n b = b := middle_fixed r hr _
  have fq : flipCell m n q = q := middle_fixed r hr _
  let p (s : Pointed q) := (s.val.val a).val < (s.val.val b).val
  have inv : Function.Involutive (reversePointed (q:=q)) := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact twice (s.val.val x)
  have turn (s : Pointed q) : p (reversePointed s) ↔ ¬ p s := by
    have ea : (s.val.val a).val ≠ 0 := by
      intro h
      have ha := s.val.val.injective (show s.val.val a=s.val.val q from Fin.ext (h.trans s.property.symm))
      exact absurd (congrArg (fun x : Fin m × Fin n => x.2.val) ha) (by decide : (1:ℕ)≠0)
    have eb : (s.val.val b).val ≠ 0 := by
      intro h
      have hb := s.val.val.injective (show s.val.val b=s.val.val q from Fin.ext (h.trans s.property.symm))
      exact absurd (congrArg (fun x : Fin m × Fin n => x.2.val) hb) (by decide : (2:ℕ)≠0)
    have en : (s.val.val a).val ≠ (s.val.val b).val := by
      intro h
      have hab := s.val.val.injective (show s.val.val a=s.val.val b from Fin.ext h)
      exact absurd (congrArg (fun x : Fin m × Fin n => x.2.val) hab) (by decide : (1:ℕ)≠2)
    change (back (s.val.val a)).val < (back (s.val.val b)).val ↔ ¬ ((s.val.val a).val < (s.val.val b).val)
    simp only [level, ea, eb, ↓reduceIte]
    omega
  let mirror : Pointed q → Pointed q := fun s => ⟨flipRows s.val,by
    change (s.val.val (flipCell m n q)).val=0
    rw [fq,s.property]⟩
  let move : {s // p s} → {s // p s} := fun s => ⟨mirror s.val,by
    change (s.val.val.val (flipCell m n a)).val < (s.val.val.val (flipCell m n b)).val
    rw [fa,fb]
    exact s.property⟩
  have twice' : Function.Involutive move := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change s.val.val.val (flipCell m n (flipCell m n x)) = s.val.val.val x
    simp [flip_cell]
  have free (s : {s // p s}) : move s ≠ s := by
    intro eq
    let z : Fin m × Fin n := (⟨0,by omega⟩,q.2)
    have e : s.val.val.val (flipCell m n z) = s.val.val.val z :=
      congrArg (fun u : {s // p s} => u.val.val.val z) eq
    have j := congrArg (fun x : Fin m × Fin n => x.1.val) (s.val.val.val.injective e)
    simp only [flip_cell,z,Fin.val_rev] at j
    omega
  obtain ⟨t,ht⟩ := pairs move twice' free
  rw [rooted_count q, splitCard p reversePointed inv turn, ht]
  exact ⟨t,by rw [← Nat.mul_assoc 2 2 t,← Nat.mul_assoc]⟩

public theorem fourEither (hm : 3 ≤ m) (hn : 3 ≤ n) (odd : m%2=1 ∨ n%2=1) :
    (m*n)*4 ∣ count m n := by
  rcases odd with h|h
  · exact four hm hn h
  · rw [MapFoldingTranspose.count_transpose, Nat.mul_comm m n]
    exact four hn hm h

public theorem tighten {A B k : ℕ} (hk : k ∣ count m n) (pos : 0 < k)
    (h : UpperBound m n A) (bound : A / k * k ≤ B) : UpperBound m n B := by
  unfold UpperBound at *
  obtain ⟨t,ht⟩ := hk
  rw [ht, Nat.mul_comm] at h ⊢
  exact (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le pos).mpr h)).trans bound

end LeapsInBounds.Proofs.FoldingCycles
