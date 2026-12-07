import Mathlib.Data.Nat.Basic

/-! The arithmetic deletion argument of Lemma 4.2, separated from the choice
of representatives and transport of finite vertex sets. -/

namespace AntiRamsey

theorem progressiveInduction
    {State : Nat → Type*} {N cap : Nat}
    (b : Nat → Nat) (size : {n : Nat} → State n → Nat)
    (dense extremal : {n : Nat} → State n → Prop)
    (hcap : ∀ x : State N, size x ≤ cap)
    (reduced : ∀ n ≥ N, ∀ x : State n,
      dense x → b n + 3 ≤ size x → size x = b n + 3 ∧ extremal x)
    (delete : ∀ n ≥ N, ∀ x : State (n + 1), ¬ dense x →
      ∃ y : State n, size x + b n < size y + b (n + 1)) :
    ∀ n ≥ N + cap + 1, ∀ x : State n,
      size x ≤ b n + 3 ∧ (size x = b n + 3 → extremal x) := by
  classical
  have surplus : ∀ t : Nat, ∀ x : State (N + t),
      b (N + t) + 3 < size x →
      size x + t ≤ b (N + t) + 3 + cap := by
    intro t
    induction t with
    | zero =>
        intro x _
        have h := hcap x
        dsimp
        omega
    | succ t ih =>
        intro x hx
        change b (N + t + 1) + 3 < size x at hx
        change size x + (t + 1) ≤ b (N + t + 1) + 3 + cap
        have hd : ¬ dense x := by
          intro h
          have ⟨hbound, _⟩ := reduced (N + t + 1) (by omega) x h (by omega)
          omega
        obtain ⟨y, hy⟩ := delete (N + t) (by omega) x hd
        have hgrowth : b (N + t) + 3 < size y := by omega
        have hb := ih y hgrowth
        omega
  have upper : ∀ n ≥ N + cap, ∀ x : State n, size x ≤ b n + 3 := by
    intro n hn x
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    by_contra hx
    have := surplus t x (show b (N + t) + 3 < size x by omega)
    omega
  intro n hn x
  refine ⟨upper n (by omega) x, ?_⟩
  intro hsize
  cases n with
  | zero => omega
  | succ n =>
      have hd : dense x := by
        by_contra hnd
        obtain ⟨y, hy⟩ := delete n (by omega) x hnd
        have := upper n (by omega) y
        omega
      exact (reduced (n + 1) (by omega) x hd (by omega)).2

end AntiRamsey
