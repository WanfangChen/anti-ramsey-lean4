import Mathlib.Algebra.Ring.Parity

namespace AntiRamsey

/-- Shift an index in a finite cyclic order by the given offset. -/
def cycleShift {m : Nat} (i : Fin m) (offset : Nat) : Fin m :=
  ⟨(i.val + offset) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Offsets strictly less than the cycle length give distinct positions. -/
theorem cycleShift_offset_injective {m : Nat} (i : Fin m) {a b : Nat}
    (ha : a < m) (hb : b < m) (same : cycleShift i a = cycleShift i b) : a = b := by
  have hi := i.isLt
  have shift (d : Nat) (hd : d < m) :
      (i.val + d) % m = if i.val + d < m then i.val + d else i.val + d - m := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (show m ≤ i.val + d by omega),
        Nat.mod_eq_of_lt (show i.val + d - m < m by omega)]
  have eq : (i.val + a) % m = (i.val + b) % m := congrArg Fin.val same
  rw [shift a ha, shift b hb] at eq
  split at eq <;> split at eq <;> omega

/-- Number of true entries in the four consecutive positions beginning at i. -/
def windowCount {m : Nat} (w : Fin m → Bool) (i : Fin m) : Nat :=
  (w i).toNat + (w (cycleShift i 1)).toNat +
    (w (cycleShift i 2)).toNat + (w (cycleShift i 3)).toNat

private def sumPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumPrefix f n + f n

private def rawWindow (f : Nat → Nat) (i : Nat) : Nat :=
  f i + f (i + 1) + f (i + 2) + f (i + 3)

private theorem sumPrefix_shift (f : Nat → Nat) (n : Nat) :
    sumPrefix (fun i => f (i + 1)) n + f 0 = sumPrefix f n + f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumPrefix]
    omega

private theorem sumPrefix_shift_periodic (f : Nat → Nat) (m : Nat)
    (periodic : ∀ i, f (i + m) = f i) (d : Nat) :
    sumPrefix (fun i => f (i + d)) m = sumPrefix f m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := sumPrefix_shift (fun i => f (i + d)) m
    have last : f (m + d) = f d := Nat.add_comm d m ▸ periodic d
    have equalShift : (fun i => f (i + d.succ)) = (fun i => f (i + 1 + d)) := by
      funext i
      rw [show i + d.succ = i + 1 + d by omega]
    rw [equalShift]
    simp only [Nat.zero_add] at h
    omega

private theorem sumPrefix_windows (f : Nat → Nat) (n : Nat) :
    sumPrefix (rawWindow f) n = sumPrefix f n + sumPrefix (fun i => f (i + 1)) n +
      sumPrefix (fun i => f (i + 2)) n + sumPrefix (fun i => f (i + 3)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumPrefix, rawWindow]
    omega

private theorem sumPrefix_windows_periodic (f : Nat → Nat) (m : Nat)
    (periodic : ∀ i, f (i + m) = f i) :
    sumPrefix (rawWindow f) m = 4 * sumPrefix f m := by
  rw [sumPrefix_windows, sumPrefix_shift_periodic f m periodic 1,
      sumPrefix_shift_periodic f m periodic 2, sumPrefix_shift_periodic f m periodic 3]
  omega

private theorem sumPrefix_eq_zero (f : Nat → Nat) (n : Nat)
    (zero : ∀ i < n, f i = 0) : sumPrefix f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPrefix, ih (fun i hi => zero i (by omega)), zero n (by omega)]

private theorem sumPrefix_le_one (f : Nat → Nat) (n : Nat)
    (bound : ∀ i < n, f i ≤ 1)
    (unique : ∀ i < n, ∀ j < n, 0 < f i → 0 < f j → i = j) :
    sumPrefix f n ≤ 1 := by
  induction n with
  | zero => simp [sumPrefix]
  | succ n ih =>
    rw [sumPrefix]
    by_cases h : f n = 0
    · rw [h, Nat.add_zero]
      exact ih (fun i hi => bound i (by omega))
        (fun i hi j hj => unique i (by omega) j (by omega))
    · have hzero : ∀ i < n, f i = 0 := by
        intro i hi
        by_cases hfi : f i = 0
        · exact hfi
        · have eq := unique i (by omega) n (by omega) (by omega) (by omega)
          omega
      rw [sumPrefix_eq_zero f n hzero, Nat.zero_add]
      exact bound n (by omega)

private theorem sumPrefix_near_constant (f : Nat → Nat) (n center : Nat)
    (bound : ∀ i < n, f i ≤ center + 1 ∧ center ≤ f i + 1)
    (uniqueBelow : ∀ i < n, ∀ j < n, f i < center → f j < center → i = j)
    (uniqueAbove : ∀ i < n, ∀ j < n, center < f i → center < f j → i = j) :
    sumPrefix f n ≤ n * center + 1 ∧ n * center ≤ sumPrefix f n + 1 := by
  let deficit (i : Nat) := center - f i
  let excess (i : Nat) := f i - center
  have hdeficit : sumPrefix deficit n ≤ 1 := by
    apply sumPrefix_le_one
    · intro i hi
      have h := (bound i hi).2
      dsimp [deficit]
      omega
    · intro i hi j hj hfi hfj
      dsimp [deficit] at hfi hfj
      exact uniqueBelow i hi j hj (by omega) (by omega)
  have hexcess : sumPrefix excess n ≤ 1 := by
    apply sumPrefix_le_one
    · intro i hi
      have h := (bound i hi).1
      dsimp [excess]
      omega
    · intro i hi j hj hfi hfj
      dsimp [excess] at hfi hfj
      exact uniqueAbove i hi j hj (by omega) (by omega)
  have sum_balance (k : Nat) :
      sumPrefix f k + sumPrefix deficit k = k * center + sumPrefix excess k := by
    induction k with
    | zero => simp [sumPrefix]
    | succ k ih =>
      simp only [sumPrefix, Nat.succ_mul]
      have hd : f k + deficit k = center + excess k := by
        dsimp [deficit, excess]
        omega
      omega
  have h := sum_balance n
  omega

private theorem window_adjacent (f : Nat → Nat) (bound : ∀ i, f i ≤ 1) (i : Nat) :
    rawWindow f (i + 1) ≤ rawWindow f i + 1 ∧
      rawWindow f i ≤ rawWindow f (i + 1) + 1 := by
  have hi := bound i
  have hlast := bound (i + 4)
  unfold rawWindow
  rw [show i + 1 + 1 = i + 2 by omega,
      show i + 1 + 2 = i + 3 by omega, show i + 1 + 3 = i + 4 by omega]
  omega

/-- A walk whose steps have magnitude at most one must hit 2 between points on opposite sides. -/
private theorem crossing (t : Nat → Nat)
    (adjacent : ∀ i, t (i + 1) ≤ t i + 1 ∧ t i ≤ t (i + 1) + 1)
    (a b : Nat) (hab : a < b)
    (opposite : (t a < 2 ∧ 2 < t b) ∨ (2 < t a ∧ t b < 2)) :
    ∃ i, a < i ∧ i < b ∧ t i = 2 := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := adjacent b
    by_cases ht : t b = 2
    · have hab' : a < b := by
        have hn : a ≠ b := by
          intro eq
          rw [eq, ht] at opposite
          omega
        omega
      exact ⟨b, hab', by omega, ht⟩
    · have hopposite : (t a < 2 ∧ 2 < t b) ∨ (2 < t a ∧ t b < 2) := by
        rcases opposite with hc | hc
        · exact Or.inl ⟨hc.1, by omega⟩
        · exact Or.inr ⟨hc.1, by omega⟩
      have hab' : a < b := by
        rcases hopposite with hc | hc
        · by_cases h : a = b
          · rw [h] at hc
            omega
          · omega
        · by_cases h : a = b
          · rw [h] at hc
            omega
          · omega
      obtain ⟨i, hai, hib, hi⟩ := ih hab' hopposite
      exact ⟨i, hai, by omega, hi⟩

/-- The two arcs of the cycle between points on opposite sides give distinct hits of level 2. -/
private theorem double_crossing (t : Nat → Nat) (m a b : Nat) (hab : a < b) (hb : b < m)
    (periodic : ∀ i, t (i + m) = t i)
    (adjacent : ∀ i, t (i + 1) ≤ t i + 1 ∧ t i ≤ t (i + 1) + 1)
    (opposite : (t a < 2 ∧ 2 < t b) ∨ (2 < t a ∧ t b < 2)) :
    ∃ r s, r < m ∧ s < m ∧ r ≠ s ∧ t r = 2 ∧ t s = 2 := by
  obtain ⟨r, har, hrb, hr⟩ := crossing t adjacent a b hab opposite
  have opposite' : (t b < 2 ∧ 2 < t (a + m)) ∨ (2 < t b ∧ t (a + m) < 2) := by
    rw [periodic a]
    rcases opposite with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  obtain ⟨s, hbs, hsam, hs⟩ := crossing t adjacent b (a + m) (by omega) opposite'
  by_cases hsm : s < m
  · exact ⟨r, s, by omega, hsm, by omega, hr, hs⟩
  · have hwrap : s - m + m = s := by omega
    have hperiod := periodic (s - m)
    rw [hwrap, hs] at hperiod
    exact ⟨r, s - m, by omega, by omega, by omega, hr, hperiod.symm⟩

private def natWord {m : Nat} (w : Fin m → Bool) (positive : 0 < m) (i : Nat) : Nat :=
  (w ⟨i % m, Nat.mod_lt _ positive⟩).toNat

private theorem natWord_periodic {m : Nat} (w : Fin m → Bool) (positive : 0 < m) (i : Nat) :
    natWord w positive (i + m) = natWord w positive i := by
  unfold natWord
  have eq : (⟨(i + m) % m, Nat.mod_lt _ positive⟩ : Fin m) =
      ⟨i % m, Nat.mod_lt _ positive⟩ := Fin.ext (Nat.add_mod_right i m)
  rw [eq]

private theorem rawWindow_fin {m : Nat} (w : Fin m → Bool) (positive : 0 < m) (i : Nat) :
    rawWindow (natWord w positive) i = windowCount w ⟨i % m, Nat.mod_lt _ positive⟩ := by
  simp only [rawWindow, natWord, windowCount, cycleShift, Nat.mod_add_mod]

/-- For a cyclic binary word of length congruent to 2 modulo 4, two distinct
four-windows have the same even number of ones. This is the cyclic-word
argument used in the lower-bound construction (Lemma 4.1). -/
theorem two_even_windows (m : Nat) (hm : m % 4 = 2) (hmpos : 6 ≤ m)
    (w : Fin m → Bool) :
    ∃ i j : Fin m, i ≠ j ∧ Even (windowCount w i) ∧ windowCount w i = windowCount w j := by
  let positive : 0 < m := by omega
  let f := natWord w positive
  let t := rawWindow f
  have bits (i : Nat) : f i ≤ 1 := Bool.toNat_le _
  have bounded (i : Nat) : t i ≤ 4 := by
    have ha := bits i
    have hb := bits (i + 1)
    have hc := bits (i + 2)
    have hd := bits (i + 3)
    dsimp [t, rawWindow]
    omega
  have fperiod : ∀ i, f (i + m) = f i := natWord_periodic w positive
  have periodic (i : Nat) : t (i + m) = t i := by
    unfold t rawWindow
    rw [show i + m + 1 = i + 1 + m by omega,
        show i + m + 2 = i + 2 + m by omega, show i + m + 3 = i + 3 + m by omega]
    simp only [fperiod]
  have adjacent : ∀ i, t (i + 1) ≤ t i + 1 ∧ t i ≤ t (i + 1) + 1 :=
    window_adjacent f bits
  have sum_total : sumPrefix t m = 4 * sumPrefix f m :=
    sumPrefix_windows_periodic f m fperiod
  apply Classical.byContradiction
  intro nonexistent
  have unique (i j : Nat) (hi : i < m) (hj : j < m) (same : t i = t j)
      (even : t i % 2 = 0) : i = j := by
    by_cases eq : i = j
    · exact eq
    · exfalso
      apply nonexistent
      have hiw : t i = windowCount w ⟨i, hi⟩ := by
        change rawWindow (natWord w positive) i = _
        rw [rawWindow_fin w positive i]
        exact congrArg (windowCount w) (Fin.ext (Nat.mod_eq_of_lt hi))
      have hjw : t j = windowCount w ⟨j, hj⟩ := by
        change rawWindow (natWord w positive) j = _
        rw [rawWindow_fin w positive j]
        exact congrArg (windowCount w) (Fin.ext (Nat.mod_eq_of_lt hj))
      refine ⟨⟨i, hi⟩, ⟨j, hj⟩, fun h => eq (congrArg Fin.val h), ?_, ?_⟩
      · rw [← hiw]
        exact ⟨t i / 2, by omega⟩
      · rw [← hiw, ← hjw]
        exact same
  have no_straddle (i j : Nat) (hi : i < m) (hj : j < m)
      (hlo : t i < 2) (hhi : 2 < t j) : False := by
    have hits : ∃ r s, r < m ∧ s < m ∧ r ≠ s ∧ t r = 2 ∧ t s = 2 := by
      by_cases hij : i < j
      · exact double_crossing t m i j hij hj periodic adjacent (Or.inl ⟨hlo, hhi⟩)
      · have hji : j < i := by
          by_cases h : i = j
          · rw [h] at hlo
            omega
          · omega
        exact double_crossing t m j i hji hi periodic adjacent (Or.inr ⟨hhi, hlo⟩)
    obtain ⟨r, s, hr, hs, hne, hrval, hsval⟩ := hits
    exact hne (unique r s hr hs (by omega) (by omega))
  -- Thus all window counts lie in {0,1,2} or all lie in {2,3,4}.
  by_cases low : ∃ i : Nat, i < m ∧ t i < 2
  · obtain ⟨i, hi, hlo⟩ := low
    have upper (j : Nat) (hj : j < m) : t j ≤ 2 := by
      by_cases h : t j ≤ 2
      · exact h
      · exact False.elim (no_straddle i j hi hj hlo (by omega))
    have close := sumPrefix_near_constant t m 1
      (fun i hi => ⟨upper i hi, by omega⟩)
      (fun i hi j hj hfi hfj => unique i j hi hj (by omega) (by omega))
      (fun i hi j hj hfi hfj => by
        have hi' := upper i hi
        have hj' := upper j hj
        exact unique i j hi hj (by omega) (by omega))
    omega
  · have lower (i : Nat) (hi : i < m) : 2 ≤ t i := by
      by_cases h : 2 ≤ t i
      · exact h
      · exact False.elim (low ⟨i, hi, by omega⟩)
    have close := sumPrefix_near_constant t m 3
      (fun i hi => ⟨bounded i, by have h := lower i hi; omega⟩)
      (fun i hi j hj hfi hfj => by
        have hi' := lower i hi
        have hj' := lower j hj
        exact unique i j hi hj (by omega) (by omega))
      (fun i hi j hj hfi hfj => by
        have hi' := bounded i
        have hj' := bounded j
        exact unique i j hi hj (by omega) (by omega))
    omega

end AntiRamsey
