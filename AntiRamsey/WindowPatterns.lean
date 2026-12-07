import AntiRamsey.LowerBound
import Mathlib.Tactic.SplitIfs

/-! The cyclic binary patterns used in Lemma 3.1 and Claim 4.6. -/

namespace AntiRamsey

/-- The word 000001(0001)^(k-1) on 4k+2 positions. -/
def successorSamePartWord (m : Nat) (i : Fin m) : Bool :=
  decide (i.val % 4 = 1 ∧ 5 ≤ i.val)

/-- The word 101011(1011)^(k-1) on 4k+2 positions. -/
def successorSplitPartWord (m : Nat) (i : Fin m) : Bool :=
  decide ((i.val % 4 = 1 ∧ 5 ≤ i.val) ∨ i.val % 2 = 0)

/-- Shifting the first successor word by one gives 000010(0010)^(k-1). -/
def pairDegreeSamePartWord (m : Nat) (i : Fin m) : Bool :=
  successorSamePartWord m (cycleShift i 1)

/-- Shifting the second successor word by one gives 010111(0111)^(k-1). -/
def pairDegreeSplitPartWord (m : Nat) (i : Fin m) : Bool :=
  successorSplitPartWord m (cycleShift i 1)

private theorem cycleShift_val_small {m : Nat} (hm : 6 ≤ m) (i : Fin m)
    (d : Nat) (hd : d ≤ 3) :
    (cycleShift i d).val = if i.val + d < m then i.val + d else i.val + d - m := by
  have hi := i.isLt
  change (i.val + d) % m = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (show m ≤ i.val + d by omega),
      Nat.mod_eq_of_lt (show i.val + d - m < m by omega)]

private def cyclicFourSum (f : Nat → Nat) {m : Nat} (i : Fin m) : Nat :=
  f i.val + f (cycleShift i 1).val + f (cycleShift i 2).val + f (cycleShift i 3).val

private theorem cyclicFourSum_boundary (f : Nat → Nat) {m : Nat} (hm : 6 ≤ m)
    (i : Fin m) :
    cyclicFourSum f i =
      if i.val + 1 < m then
        if i.val + 2 < m then
          if i.val + 3 < m then f i.val + f (i.val + 1) + f (i.val + 2) + f (i.val + 3)
          else f i.val + f (i.val + 1) + f (i.val + 2) + f 0
        else f i.val + f (i.val + 1) + f 0 + f 1
      else f i.val + f 0 + f 1 + f 2 := by
  have hi := i.isLt
  unfold cyclicFourSum
  rw [cycleShift_val_small hm i 1 (by decide), cycleShift_val_small hm i 2 (by decide),
      cycleShift_val_small hm i 3 (by decide)]
  by_cases h1 : i.val + 1 < m
  · by_cases h2 : i.val + 2 < m
    · by_cases h3 : i.val + 3 < m
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, show i.val + 3 - m = 0 by omega]
    · have h3 : ¬ i.val + 3 < m := by omega
      simp [h1, h2, h3, show i.val + 2 - m = 0 by omega,
        show i.val + 3 - m = 1 by omega]
  · have h2 : ¬ i.val + 2 < m := by omega
    have h3 : ¬ i.val + 3 < m := by omega
    simp [h1, h2, h3, show i.val + 1 - m = 0 by omega,
      show i.val + 2 - m = 1 by omega, show i.val + 3 - m = 2 by omega]


private def samePartBit (i : Nat) : Nat := if i % 4 = 1 ∧ 5 ≤ i then 1 else 0
private def evenPositionBit (i : Nat) : Nat := if i % 2 = 0 then 1 else 0

private theorem samePartBit_sum (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    cyclicFourSum samePartBit i = if i.val ≤ 1 then 0 else 1 := by
  have hi := i.isLt
  rw [cyclicFourSum_boundary _ (by omega)]
  unfold samePartBit
  split_ifs <;> omega

private theorem evenPositionBit_sum (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    cyclicFourSum evenPositionBit i = 2 := by
  have hi := i.isLt
  rw [cyclicFourSum_boundary _ (by omega)]
  unfold evenPositionBit
  split_ifs <;> first | contradiction | omega

private theorem samePartWord_toNat {m : Nat} (i : Fin m) :
    (successorSamePartWord m i).toNat = samePartBit i.val := by
  unfold successorSamePartWord samePartBit
  by_cases h : i.val % 4 = 1 ∧ 5 ≤ i.val <;> simp [h]

private theorem splitPartWord_toNat {m : Nat} (i : Fin m) :
    (successorSplitPartWord m i).toNat = samePartBit i.val + evenPositionBit i.val := by
  unfold successorSplitPartWord samePartBit evenPositionBit
  by_cases h : i.val % 4 = 1 ∧ 5 ≤ i.val <;> by_cases h' : i.val % 2 = 0
  all_goals simp [h, h'] <;> omega

/-- The first successor word has zero ones in its first two windows and one elsewhere. -/
theorem successorSamePartWord_windowCount (k : Nat) (hk : 1 ≤ k)
    (i : Fin (4 * k + 2)) :
    windowCount (successorSamePartWord (4 * k + 2)) i = if i.val ≤ 1 then 0 else 1 := by
  simpa only [windowCount, samePartWord_toNat, cyclicFourSum] using samePartBit_sum k hk i

/-- The second successor word has two ones in its first two windows and three elsewhere. -/
theorem successorSplitPartWord_windowCount (k : Nat) (hk : 1 ≤ k)
    (i : Fin (4 * k + 2)) :
    windowCount (successorSplitPartWord (4 * k + 2)) i = if i.val ≤ 1 then 2 else 3 := by
  rw [windowCount]
  simp only [splitPartWord_toNat]
  have hsame := samePartBit_sum k hk i
  have heven := evenPositionBit_sum k hk i
  simp only [cyclicFourSum] at hsame heven
  split_ifs at hsame ⊢ <;> omega

private theorem cycleShift_compose {m : Nat} (i : Fin m) (d e : Nat) :
    cycleShift (cycleShift i d) e = cycleShift i (d + e) := by
  apply Fin.ext
  change (((i.val + d) % m) + e) % m = (i.val + (d + e)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Shifting a word shifts the beginning of each window by the same offset. -/
theorem windowCount_shift {m : Nat} (w : Fin m → Bool) (i : Fin m) (d : Nat) :
    windowCount (fun j => w (cycleShift j d)) i = windowCount w (cycleShift i d) := by
  simp only [windowCount, cycleShift_compose, Nat.add_comm 1 d,
    Nat.add_comm 2 d, Nat.add_comm 3 d]

private theorem shifted_starts {m : Nat} (hm : 6 ≤ m) (i : Fin m) :
    (cycleShift i 1).val ≤ 1 ↔ i.val = 0 ∨ i.val + 1 = m := by
  have hi := i.isLt
  rw [cycleShift_val_small hm i 1 (by decide)]
  split_ifs <;> omega

private theorem decide_of_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) : decide P = decide Q := by
  by_cases p : P
  · simp [p, h.mp p]
  · have q : ¬ Q := fun q => p (h.mpr q)
    simp [p, q]

/-- The third word, written directly in terms of its true entries. -/
theorem pairDegreeSamePartWord_formula (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    pairDegreeSamePartWord (4 * k + 2) i = decide (i.val % 4 = 0 ∧ 4 ≤ i.val) := by
  have hi := i.isLt
  unfold pairDegreeSamePartWord successorSamePartWord
  apply decide_of_iff
  rw [cycleShift_val_small (by omega) i 1 (by decide)]
  split_ifs <;> omega

/-- The fourth word, written directly in terms of its true entries. -/
theorem pairDegreeSplitPartWord_formula (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    pairDegreeSplitPartWord (4 * k + 2) i =
      decide ((i.val % 4 = 0 ∧ 4 ≤ i.val) ∨ i.val % 2 = 1) := by
  have hi := i.isLt
  unfold pairDegreeSplitPartWord successorSplitPartWord
  apply decide_of_iff
  rw [cycleShift_val_small (by omega) i 1 (by decide)]
  split_ifs <;> omega

/-- In the third word, the first and last windows have zero ones. All others have one. -/
theorem pairDegreeSamePartWord_windowCount (k : Nat) (hk : 1 ≤ k)
    (i : Fin (4 * k + 2)) :
    windowCount (pairDegreeSamePartWord (4 * k + 2)) i =
      if i.val = 0 ∨ i.val + 1 = 4 * k + 2 then 0 else 1 := by
  unfold pairDegreeSamePartWord
  rw [windowCount_shift, successorSamePartWord_windowCount k hk]
  simp only [shifted_starts (by omega : 6 ≤ 4 * k + 2)]

/-- In the fourth word, the first and last windows have two ones. All others have three. -/
theorem pairDegreeSplitPartWord_windowCount (k : Nat) (hk : 1 ≤ k)
    (i : Fin (4 * k + 2)) :
    windowCount (pairDegreeSplitPartWord (4 * k + 2)) i =
      if i.val = 0 ∨ i.val + 1 = 4 * k + 2 then 2 else 3 := by
  unfold pairDegreeSplitPartWord
  rw [windowCount_shift, successorSplitPartWord_windowCount k hk]
  simp only [shifted_starts (by omega : 6 ≤ 4 * k + 2)]

theorem successorSamePartWord_even (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    Even (windowCount (successorSamePartWord (4 * k + 2)) i) ↔ i.val = 0 ∨ i.val = 1 := by
  rw [successorSamePartWord_windowCount k hk]
  split_ifs <;> rw [Nat.even_iff] <;> omega

theorem successorSplitPartWord_even (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    Even (windowCount (successorSplitPartWord (4 * k + 2)) i) ↔ i.val = 0 ∨ i.val = 1 := by
  rw [successorSplitPartWord_windowCount k hk]
  split_ifs <;> rw [Nat.even_iff] <;> omega

theorem pairDegreeSamePartWord_even (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    Even (windowCount (pairDegreeSamePartWord (4 * k + 2)) i) ↔
      i.val = 0 ∨ i.val + 1 = 4 * k + 2 := by
  rw [pairDegreeSamePartWord_windowCount k hk]
  split_ifs <;> rw [Nat.even_iff] <;> omega

theorem pairDegreeSplitPartWord_even (k : Nat) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) :
    Even (windowCount (pairDegreeSplitPartWord (4 * k + 2)) i) ↔
      i.val = 0 ∨ i.val + 1 = 4 * k + 2 := by
  rw [pairDegreeSplitPartWord_windowCount k hk]
  split_ifs <;> rw [Nat.even_iff] <;> omega

/-- A cyclic embedding realizing a given part-word has a template edge
precisely at the odd windows of that word. -/
theorem cycleEdge_notMem_oddTemplate_iff_word_even {V : Type*} [DecidableEq V] [Fintype V]
    {m : Nat} (hm : 4 ≤ m) (z : Fin m ↪ V) (X : Finset V) (w : Fin m → Bool)
    (hpattern : ∀ j, decide (z j ∈ X) = w j) (i : Fin m) :
    cycleEdge z i ∉ oddTemplate X ↔ Even (windowCount w i) := by
  have count := partSize_cycleEdge hm z X i
  rw [funext hpattern] at count
  rw [mem_oddTemplate_iff, card_cycleEdge hm, count, Nat.even_iff]
  omega

end AntiRamsey
