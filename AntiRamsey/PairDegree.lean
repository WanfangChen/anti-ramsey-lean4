import AntiRamsey.InteriorStatements
import AntiRamsey.WindowPatterns
import AntiRamsey.LinkStability
import AntiRamsey.EmbeddingCompletion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local counting for the bad pair-degree estimate

The two cycle words and the bounds on missing windows used in Claim 4.6.
-/

open Finset
open scoped BigOperators

namespace AntiRamsey.PairDegree

variable {V : Type*} [DecidableEq V]

private lemma cyclicIndex_val_cases {m : ℕ} (i : Fin m) {a : ℕ} (ha : a < m) :
    (cyclicIndex i a).val = i.val + a ∨ (cyclicIndex i a).val + m = i.val + a := by
  have hi := i.isLt
  change (i.val + a) % m = _ ∨ (i.val + a) % m + m = _
  by_cases h : i.val + a < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ i.val + a)]
    rw [Nat.mod_eq_of_lt (by omega : i.val + a - m < m)]
    omega

/-- A position in a four-vertex window either lies in the unwrapped interval
or lies in its wraparound part. -/
theorem mem_windowVertices_iff_intervals {m : ℕ} (hm : 4 ≤ m) (i j : Fin m) :
    j ∈ windowVertices i ↔
      (i.val ≤ j.val ∧ j.val < i.val + 4) ∨
        (i.val ≤ j.val + m ∧ j.val + m < i.val + 4) := by
  constructor
  · intro h
    obtain ⟨d, hd, hEq⟩ := mem_windowVertices.mp h
    have hv := congrArg Fin.val hEq
    rcases cyclicIndex_val_cases i (lt_of_lt_of_le hd hm) with h | h
    · left
      omega
    · right
      omega
  · intro h
    have hj := j.isLt
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · let d := j.val - i.val
      have hd : d < 4 := by omega
      refine mem_windowVertices.mpr ⟨d, hd, ?_⟩
      apply Fin.ext
      change (i.val + d) % m = j.val
      rw [show i.val + d = j.val by omega, Nat.mod_eq_of_lt hj]
    · let d := j.val + m - i.val
      have hd : d < 4 := by omega
      refine mem_windowVertices.mpr ⟨d, hd, ?_⟩
      apply Fin.ext
      change (i.val + d) % m = j.val
      rw [show i.val + d = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- For the same-part construction, only the first and the last windows
contain both prescribed positions (0,2). -/
theorem both_slots_samePart {m : ℕ} (hm : 6 ≤ m) (i a b : Fin m)
    (ha : a.val = 0) (hb : b.val = 2) :
    (a ∈ windowVertices i ∧ b ∈ windowVertices i) ↔ i.val = 0 ∨ i.val + 1 = m := by
  rw [mem_windowVertices_iff_intervals (by omega : 4 ≤ m),
    mem_windowVertices_iff_intervals (by omega : 4 ≤ m)]
  have hi := i.isLt
  omega

/-- For the crossing construction, the only template window that contains
both prescribed positions (0,1) starts two positions before the end. -/
theorem both_slots_crossing {m : ℕ} (hm : 6 ≤ m) (i a b : Fin m)
    (ha : a.val = 0) (hb : b.val = 1) :
    (a ∈ windowVertices i ∧ b ∈ windowVertices i) ↔
      i.val = 0 ∨ i.val + 1 = m ∨ i.val + 2 = m := by
  rw [mem_windowVertices_iff_intervals (by omega : 4 ≤ m),
    mem_windowVertices_iff_intervals (by omega : 4 ≤ m)]
  have hi := i.isLt
  omega

theorem pair_subset_cycleEdge_iff {m : ℕ} (z : Fin m ↪ V) (i a b : Fin m) :
    ({z a, z b} : Finset V) ⊆ cycleEdge z i ↔ a ∈ windowVertices i ∧ b ∈ windowVertices i := by
  have hmem (j : Fin m) : z j ∈ cycleEdge z i ↔ j ∈ windowVertices i := by
    constructor
    · intro h
      obtain ⟨l, hl, heq⟩ := Finset.mem_map.mp h
      exact z.injective heq ▸ hl
    · intro h
      exact Finset.mem_map.mpr ⟨j, h, rfl⟩
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hmem a, hmem b]

/-- The two patterns in Claim 4.6 have the same set of non-template windows. -/
inductive WordType
  | samePart
  | splitPart

def word (t : WordType) (m : ℕ) : Fin m → Bool :=
  match t with
  | .samePart => pairDegreeSamePartWord m
  | .splitPart => pairDegreeSplitPartWord m

theorem non_template_window {k : ℕ} (hk : 1 ≤ k) [Fintype V]
    (z : Fin (4 * k + 2) ↪ V) (X : Finset V) (t : WordType)
    (hpart : ∀ i, decide (z i ∈ X) = word t (4 * k + 2) i) (i : Fin (4 * k + 2)) :
    cycleEdge z i ∉ oddTemplate X ↔ i.val = 0 ∨ i.val + 1 = 4 * k + 2 := by
  rw [cycleEdge_notMem_oddTemplate_iff_word_even (by omega) z X _ hpart]
  cases t
  · exact pairDegreeSamePartWord_even k hk i
  · exact pairDegreeSplitPartWord_even k hk i

/-- When the pair lies in one part, omitting the last window of a completed
label produces a page whose omitted edge contains that pair. -/
theorem completed_samePart_page {k : ℕ} (hk : 1 ≤ k) [Fintype V]
    {R : Hypergraph V} {X : Finset V} (z : Fin (4 * k + 2) ↪ V) (t : WordType)
    (hpart : ∀ i, decide (z i ∈ X) = word t (4 * k + 2) i)
    (a b last : Fin (4 * k + 2)) (ha : a.val = 0) (hb : b.val = 2)
    (hlast : last.val + 1 = 4 * k + 2)
    (hfirst : cycleEdge z a ∈ R)
    (hfilled : ∀ i, cycleEdge z i ∈ oddTemplate X → cycleEdge z i ∈ R) :
    ({z a, z b} : Finset V) ⊆ cycleEdge z last ∧ cyclePage z last ⊆ R := by
  refine ⟨?_, ?_⟩
  · rw [pair_subset_cycleEdge_iff, both_slots_samePart (by omega) last a b ha hb]
    exact Or.inr hlast
  · intro e he
    obtain ⟨hn, hE⟩ := mem_erase.mp he
    obtain ⟨i, _, rfl⟩ := mem_image.mp hE
    by_cases h : cycleEdge z i ∈ oddTemplate X
    · exact hfilled i h
    · rcases (non_template_window hk z X t hpart i).mp h with hzero | hend
      · have hia : i = a := Fin.ext (hzero.trans ha.symm)
        rwa [← hia] at hfirst
      · have hil : i = last := Fin.ext (by omega)
        exact (hn (congrArg (cycleEdge z) hil)).elim

/-- When the pair crosses, completing all the other windows forces the
special window to be absent and leaves a page through that missing window. -/
theorem completed_crossing_page {k : ℕ} (hk : 1 ≤ k) [Fintype V]
    {R : Hypergraph V} {X : Finset V} (z : Fin (4 * k + 2) ↪ V)
    (hpart : ∀ i, decide (z i ∈ X) = word .splitPart (4 * k + 2) i)
    (a b last special : Fin (4 * k + 2)) (ha : a.val = 0) (hb : b.val = 1)
    (hlast : last.val + 1 = 4 * k + 2) (hspecial : special.val + 2 = 4 * k + 2)
    (hfirst : cycleEdge z a ∈ R) (hend : cycleEdge z last ∈ R)
    (hfilled : ∀ i, i ≠ special → cycleEdge z i ∈ oddTemplate X → cycleEdge z i ∈ R)
    (hfree : TightCycleFree (4 * k + 2) R) :
    ({z a, z b} : Finset V) ⊆ cycleEdge z special ∧
      cycleEdge z special ∈ oddTemplate X \ R ∧ cyclePage z special ⊆ R := by
  have hcycle (i : Fin (4 * k + 2)) (hi : i ≠ special) : cycleEdge z i ∈ R := by
    by_cases h : cycleEdge z i ∈ oddTemplate X
    · exact hfilled i hi h
    · rcases (non_template_window hk z X .splitPart hpart i).mp h with hzero | hlast'
      · have hia : i = a := Fin.ext (hzero.trans ha.symm)
        rwa [← hia] at hfirst
      · have hil : i = last := Fin.ext (by omega)
        rwa [← hil] at hend
  have hmiss : cycleEdge z special ∉ R := by
    intro h
    apply hfree
    refine ⟨z, ?_⟩
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    by_cases hi : i = special
    · simpa only [hi] using h
    · exact hcycle i hi
  have hTemplate : cycleEdge z special ∈ oddTemplate X := by
    by_contra hn
    have := (non_template_window hk z X .splitPart hpart special).mp hn
    omega
  refine ⟨?_, Finset.mem_sdiff.mpr ⟨hTemplate, hmiss⟩, ?_⟩
  · rw [pair_subset_cycleEdge_iff, both_slots_crossing (by omega) special a b ha hb]
    exact Or.inr (Or.inr hspecial)
  · intro e he
    obtain ⟨hn, hE⟩ := mem_erase.mp he
    obtain ⟨i, _, rfl⟩ := mem_image.mp hE
    exact hcycle i (fun h => hn (congrArg (cycleEdge z) h))

section Counting

variable [Fintype V]

/-- A label is excluded if its range contains a missing edge which omits
at least one vertex of the prescribed pair. -/
noncomputable def labelsWithMissingEdge (m : ℕ) (a b : V)
    (M : Hypergraph V) (labels : Finset ((Fin m ↪ V) × Fin m)) :
    Finset ((Fin m ↪ V) × Fin m) := by
  classical
  exact labels.filter fun p => ∃ e ∈ M, e ⊆ univ.map p.1 ∧ ¬ ({a, b} : Finset V) ⊆ e

private lemma card_label_edge_union (m : ℕ) (a b : V)
    (F : Hypergraph V) (labels : Finset ((Fin m ↪ V) × Fin m)) (s : ℕ)
    (hp : ∀ p ∈ labels, ({a, b} : Finset V) ⊆ univ.map p.1)
    (hsize : ∀ e ∈ F, (({a, b} : Finset V) ∪ e).card = s) :
    (F.biUnion fun e => labels.filter (fun p => e ⊆ univ.map p.1)).card ≤
      F.card * (m ^ s * (Fintype.card V ^ (m - s) * m)) := by
  classical
  calc
    _ ≤ ∑ e ∈ F, (labels.filter (fun p => e ⊆ univ.map p.1)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, (m ^ s * (Fintype.card V ^ (m - s) * m)) := by
      apply Finset.sum_le_sum
      intro e he
      have h := card_labels_containing_fixed_vertices_le m (({a, b} : Finset V) ∪ e)
        (labels.filter (fun p => e ⊆ univ.map p.1)) (by
          intro p hq
          obtain ⟨hp', he'⟩ := Finset.mem_filter.mp hq
          exact Finset.union_subset (hp p hp') he')
      rwa [hsize e he] at h
    _ = _ := by simp

/-- Missing windows containing exactly one of the two prescribed vertices
have five fixed labels; missing windows containing neither have six.
The bound controls the exclusion counts in both cases of Claim 4.6. -/
theorem card_labelsWithMissingEdge_le (m : ℕ) {a b : V} (hab : a ≠ b)
    (M : Hypergraph V) (h4 : Uniform 4 M) (labels : Finset ((Fin m ↪ V) × Fin m))
    (hp : ∀ p ∈ labels, ({a, b} : Finset V) ⊆ univ.map p.1) :
    (labelsWithMissingEdge m a b M labels).card ≤
      (degree M {a} + degree M {b}) * (m ^ 5 * (Fintype.card V ^ (m - 5) * m)) +
        M.card * (m ^ 6 * (Fintype.card V ^ (m - 6) * m)) := by
  classical
  let Mₐ := M.filter (fun e => a ∈ e ∧ b ∉ e)
  let Mᵦ := M.filter (fun e => b ∈ e ∧ a ∉ e)
  let M₀ := M.filter (fun e => a ∉ e ∧ b ∉ e)
  let C (F : Hypergraph V) := F.biUnion fun e => labels.filter (fun p => e ⊆ univ.map p.1)
  let H₅ := m ^ 5 * (Fintype.card V ^ (m - 5) * m)
  let H₆ := m ^ 6 * (Fintype.card V ^ (m - 6) * m)
  have hIdent (e : Finset V) : ({a, b} : Finset V) ∪ e = insert a (insert b e) := by
    ext x
    simp
  have haSize (e : Finset V) (he : e ∈ Mₐ) :
      (({a, b} : Finset V) ∪ e).card = 5 := by
    obtain ⟨heM, hae, hbe⟩ := Finset.mem_filter.mp he
    rw [hIdent, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hae),
      Finset.card_insert_of_notMem hbe, h4 e heM]
  have hbSize (e : Finset V) (he : e ∈ Mᵦ) :
      (({a, b} : Finset V) ∪ e).card = 5 := by
    obtain ⟨heM, hbe, hae⟩ := Finset.mem_filter.mp he
    rw [hIdent, Finset.insert_eq_of_mem hbe, Finset.card_insert_of_notMem hae, h4 e heM]
  have h0Size (e : Finset V) (he : e ∈ M₀) :
      (({a, b} : Finset V) ∪ e).card = 6 := by
    obtain ⟨heM, hae, hbe⟩ := Finset.mem_filter.mp he
    have hab' : a ∉ insert b e := by simp [hab, hae]
    rw [hIdent, Finset.card_insert_of_notMem hab', Finset.card_insert_of_notMem hbe, h4 e heM]
  have haCard : Mₐ.card ≤ degree M {a} := by
    unfold degree
    apply Finset.card_le_card
    intro e he
    obtain ⟨heM, hae, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heM, Finset.singleton_subset_iff.mpr hae⟩
  have hbCard : Mᵦ.card ≤ degree M {b} := by
    unfold degree
    apply Finset.card_le_card
    intro e he
    obtain ⟨heM, hbe, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heM, Finset.singleton_subset_iff.mpr hbe⟩
  have h0Card : M₀.card ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hcover : labelsWithMissingEdge m a b M labels ⊆ C Mₐ ∪ C Mᵦ ∪ C M₀ := by
    intro p hp'
    obtain ⟨hpLabel, e, heM, heSub, hnotBoth⟩ := Finset.mem_filter.mp hp'
    have hin : p ∈ labels.filter (fun p => e ⊆ univ.map p.1) :=
      Finset.mem_filter.mpr ⟨hpLabel, heSub⟩
    by_cases hae : a ∈ e
    · have hbe : b ∉ e := fun hb =>
        hnotBoth (Finset.insert_subset hae (Finset.singleton_subset_iff.mpr hb))
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hae, hbe⟩, hin⟩))))
    · by_cases hbe : b ∈ e
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hbe, hae⟩, hin⟩))))
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hae, hbe⟩, hin⟩))
  have hCA : (C Mₐ).card ≤ degree M {a} * H₅ :=
    (card_label_edge_union m a b Mₐ labels 5 hp haSize).trans (Nat.mul_le_mul_right _ haCard)
  have hCB : (C Mᵦ).card ≤ degree M {b} * H₅ :=
    (card_label_edge_union m a b Mᵦ labels 5 hp hbSize).trans (Nat.mul_le_mul_right _ hbCard)
  have hC0 : (C M₀).card ≤ M.card * H₆ :=
    (card_label_edge_union m a b M₀ labels 6 hp h0Size).trans (Nat.mul_le_mul_right _ h0Card)
  calc
    _ ≤ (C Mₐ ∪ C Mᵦ ∪ C M₀).card := Finset.card_le_card hcover
    _ ≤ (C Mₐ ∪ C Mᵦ).card + (C M₀).card := Finset.card_union_le _ _
    _ ≤ ((C Mₐ).card + (C Mᵦ).card) + (C M₀).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ degree M {a} * H₅ + degree M {b} * H₅ + M.card * H₆ :=
      Nat.add_le_add (Nat.add_le_add hCA hCB) hC0
    _ = _ := by rw [Nat.add_mul]

/-- A uniform upper bound when each candidate label either contains a missing
edge omitting a prescribed vertex, or is a page through the prescribed pair. -/
theorem card_candidates_le {m : ℕ} (hm : 5 ≤ m) {a b : V} (hab : a ≠ b)
    (R M : Hypergraph V) (h4 : Uniform 4 M) (hfree : TwoPageFree m R)
    (labels : Finset ((Fin m ↪ V) × Fin m))
    (hp : ∀ p ∈ labels, ({a, b} : Finset V) ⊆ univ.map p.1)
    (hvalid : ∀ p ∈ labels, p ∉ labelsWithMissingEdge m a b M labels →
      cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset V) ⊆ cycleEdge p.1 p.2) :
    labels.card ≤ (degree M {a} + degree M {b}) *
        (m ^ 5 * (Fintype.card V ^ (m - 5) * m)) +
      M.card * (m ^ 6 * (Fintype.card V ^ (m - 6) * m)) +
      (m - 4) * (m ^ m * m) * Fintype.card V ^ (m - 3) := by
  classical
  have hpair : ({a, b} : Finset V).card = 2 := by simp [hab]
  have hcover : labels ⊆ labelsWithMissingEdge m a b M labels ∪ labeledPages m {a, b} R := by
    intro p hp'
    by_cases h : p ∈ labelsWithMissingEdge m a b M labels
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid p hp' h⟩))
  have hpage := card_labeledPages_le_pow hm ({a, b} : Finset V) (by rw [hpair]; decide)
    R hfree
  rw [hpair, show m - 2 - 1 = m - 3 by omega] at hpage
  calc
    _ ≤ (labelsWithMissingEdge m a b M labels ∪ labeledPages m {a, b} R).card :=
      Finset.card_le_card hcover
    _ ≤ (labelsWithMissingEdge m a b M labels).card + (labeledPages m {a, b} R).card :=
      Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_labelsWithMissingEdge_le m hab M h4 labels hp) hpage

omit [Fintype V] in
private theorem vertex_pair_in_range {m : ℕ} (z : Fin m ↪ V) (a b : Fin m) :
    ({z a, z b} : Finset V) ⊆ univ.map z := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩,
    Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩

private theorem window_present_of_not_excluded {m : ℕ} {a b : V}
    {R : Hypergraph V} {X : Finset V} {labels : Finset ((Fin m ↪ V) × Fin m)}
    {p : (Fin m ↪ V) × Fin m} (hp : p ∈ labels)
    (hnot : p ∉ labelsWithMissingEdge m a b (oddTemplate X \ R) labels)
    (i : Fin m) (hT : cycleEdge p.1 i ∈ oddTemplate X)
    (hpair : ¬ ({a, b} : Finset V) ⊆ cycleEdge p.1 i) :
    cycleEdge p.1 i ∈ R := by
  classical
  by_contra hn
  apply hnot
  refine Finset.mem_filter.mpr ⟨hp, cycleEdge p.1 i, Finset.mem_sdiff.mpr ⟨hT, hn⟩, ?_, hpair⟩
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

/-- The candidate-label validity premise of `card_candidates_le`, for
the same-part construction. -/
theorem samePart_candidates_valid {k : ℕ} (hk : 1 ≤ k) {a b : V}
    {R : Hypergraph V} {X : Finset V} {labels : Finset ((Fin (4 * k + 2) ↪ V) × Fin (4 * k + 2))}
    (i₀ i₂ : Fin (4 * k + 2)) (h₀ : i₀.val = 0) (h₂ : i₂.val = 2)
    {p : (Fin (4 * k + 2) ↪ V) × Fin (4 * k + 2)} (hp : p ∈ labels)
    (ha : p.1 i₀ = a) (hb : p.1 i₂ = b) (homit : p.2.val + 1 = 4 * k + 2)
    (t : WordType) (hpart : ∀ i, decide (p.1 i ∈ X) = word t (4 * k + 2) i)
    (hfirst : cycleEdge p.1 i₀ ∈ R)
    (hnot : p ∉ labelsWithMissingEdge (4 * k + 2) a b (oddTemplate X \ R) labels) :
    cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset V) ⊆ cycleEdge p.1 p.2 := by
  have hfilled (i : Fin (4 * k + 2)) (hi : cycleEdge p.1 i ∈ oddTemplate X) :
      cycleEdge p.1 i ∈ R := by
    apply window_present_of_not_excluded hp hnot i hi
    intro hq
    rw [← ha, ← hb, pair_subset_cycleEdge_iff, both_slots_samePart (by omega) i i₀ i₂ h₀ h₂] at hq
    exact ((non_template_window hk p.1 X t hpart i).mpr hq) hi
  obtain ⟨hpair, hPage⟩ := completed_samePart_page hk p.1 t hpart i₀ i₂ p.2 h₀ h₂ homit hfirst hfilled
  exact ⟨hPage, by simpa only [ha, hb] using hpair⟩

/-- The candidate-label validity premise of `card_candidates_le`, for
the crossing construction. -/
theorem crossing_candidates_valid {k : ℕ} (hk : 1 ≤ k) {a b : V}
    {R : Hypergraph V} {X : Finset V} {labels : Finset ((Fin (4 * k + 2) ↪ V) × Fin (4 * k + 2))}
    (i₀ i₁ last : Fin (4 * k + 2)) (h₀ : i₀.val = 0) (h₁ : i₁.val = 1)
    (hlast : last.val + 1 = 4 * k + 2)
    {p : (Fin (4 * k + 2) ↪ V) × Fin (4 * k + 2)} (hp : p ∈ labels)
    (ha : p.1 i₀ = a) (hb : p.1 i₁ = b) (homit : p.2.val + 2 = 4 * k + 2)
    (hpart : ∀ i, decide (p.1 i ∈ X) = word .splitPart (4 * k + 2) i)
    (hfirst : cycleEdge p.1 i₀ ∈ R) (hend : cycleEdge p.1 last ∈ R)
    (hFree : TightCycleFree (4 * k + 2) R)
    (hnot : p ∉ labelsWithMissingEdge (4 * k + 2) a b (oddTemplate X \ R) labels) :
    cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset V) ⊆ cycleEdge p.1 p.2 := by
  have hfilled (i : Fin (4 * k + 2)) (hi : i ≠ p.2) (hiT : cycleEdge p.1 i ∈ oddTemplate X) :
      cycleEdge p.1 i ∈ R := by
    apply window_present_of_not_excluded hp hnot i hiT
    intro hq
    rw [← ha, ← hb, pair_subset_cycleEdge_iff, both_slots_crossing (by omega) i i₀ i₁ h₀ h₁] at hq
    apply (non_template_window hk p.1 X .splitPart hpart i).mpr _ hiT
    rcases hq with hzero | hlast' | hspec
    · exact Or.inl hzero
    · exact Or.inr hlast'
    · exact (hi (Fin.ext (by omega))).elim
  obtain ⟨hpair, _, hPage⟩ :=
    completed_crossing_page hk p.1 hpart i₀ i₁ last p.2 h₀ h₁ hlast homit hfirst hend hfilled hFree
  exact ⟨hPage, by simpa only [ha, hb] using hpair⟩

end Counting

section Forks

variable {A B : Type*} [DecidableEq B]

/-- The ordered tuples ((c,d,z)) with (d,z) distinct neighbors of (c).
This is the family used to prescribe the five positions in the crossing case. -/
def orderedForks (P : Finset A) (neighbors : A → Finset B) :
    Finset (Σ _ : A, B × B) :=
  P.sigma fun c => (neighbors c).offDiag

/-- Double counting the ordered off-diagonal neighbor pairs. -/
theorem card_orderedForks_add_total (P : Finset A) (neighbors : A → Finset B) :
    ((orderedForks P neighbors).card : ℝ) + ∑ c ∈ P, ((neighbors c).card : ℝ) =
      ∑ c ∈ P, ((neighbors c).card : ℝ)^2 := by
  rw [orderedForks, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.offDiag_card]
  have h : (neighbors c).card ≤ (neighbors c).card * (neighbors c).card := Nat.le_mul_self _
  rw [Nat.cast_sub h, Nat.cast_mul]
  ring

/-- The crossing-case convexity bound, in its undivided form. -/
theorem orderedForks_cauchy_schwarz (P : Finset A) (neighbors : A → Finset B) :
    (∑ c ∈ P, ((neighbors c).card : ℝ))^2 ≤
      ((orderedForks P neighbors).card + ∑ c ∈ P, ((neighbors c).card : ℝ)) * (P.card : ℝ) := by
  rw [card_orderedForks_add_total]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq P (fun c => ((neighbors c).card : ℝ))
    (fun _ => (1 : ℝ))

/-- A bipartite graph with at least `η n²` pairs and at most `n` vertices
in each class has at least `η² n³ / 2` ordered forks for `2 ≤ η² n`. -/
theorem half_cubic_le_card_orderedForks (P : Finset A) (neighbors : A → Finset B)
    {n : ℕ} {η : ℝ}
    (hn : 0 < n) (hη : 0 ≤ η) (hsize : P.card ≤ n)
    (hdegree : ∀ c ∈ P, (neighbors c).card ≤ n)
    (hdense : η * (n : ℝ)^2 ≤ ∑ c ∈ P, ((neighbors c).card : ℝ))
    (hlarge : 2 ≤ η ^ 2 * (n : ℝ)) :
    η ^ 2 * (n : ℝ)^3 / 2 ≤ ((orderedForks P neighbors).card : ℝ) := by
  let T := ∑ c ∈ P, ((neighbors c).card : ℝ)
  let Q := ((orderedForks P neighbors).card : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsizeR : (P.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsize
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hTmax : T ≤ (n : ℝ)^2 := calc
    _ ≤ ∑ _c ∈ P, (n : ℝ) := Finset.sum_le_sum fun c hc => by exact_mod_cast hdegree c hc
    _ = (P.card : ℝ) * (n : ℝ) := by simp
    _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hsizeR hnR.le
    _ = _ := by ring
  have hC : T ^ 2 ≤ (Q + (n : ℝ)^2) * (n : ℝ) := calc
    _ ≤ (Q + T) * (P.card : ℝ) := orderedForks_cauchy_schwarz P neighbors
    _ ≤ (Q + T) * (n : ℝ) := mul_le_mul_of_nonneg_left hsizeR (add_nonneg hQ hT)
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hTmax) hnR.le
  have hd : (η * (n : ℝ)^2)^2 ≤ (Q + (n : ℝ)^2) * (n : ℝ) :=
    (pow_le_pow_left₀ (mul_nonneg hη (sq_nonneg _)) hdense 2).trans hC
  have hHalf : η ^ 2 * (n : ℝ)^3 / 2 * (n : ℝ) * 2 ≥
      2 * (n : ℝ)^2 * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (n : ℝ)^3 by positivity)
    linarith only [h]
  apply le_of_mul_le_mul_right (a := (n : ℝ)) _ hnR
  linarith only [hd, hHalf]

end Forks

section SeedCompletion

variable {I Seed : Type*} [DecidableEq I] [Fintype I] [Fintype V]

/-- The union of the allowed embeddings across a family of prescriptions. -/
noncomputable def seedCompletions (seeds : Finset Seed) (fixed : Finset I)
    (allowed : Seed → I → Finset V) (base : Seed → I → V) : Finset (I ↪ V) := by
  classical
  exact seeds.biUnion fun p => extendingEmbeddings (allowed p) fixed (base p)

/-- Distinct prescriptions yield disjoint families of embeddings, so the
greedy bound applies once for each seed. -/
theorem card_seedCompletions_ge (seeds : Finset Seed) (fixed : Finset I)
    (allowed : Seed → I → Finset V) (base : Seed → I → V) (choices : ℕ)
    (hdis : ∀ p ∈ seeds, ∀ q ∈ seeds, (∀ i ∈ fixed, base p i = base q i) → p = q)
    (hlarge : ∀ p ∈ seeds, ∀ i, choices + Fintype.card I ≤ (allowed p i).card)
    (hinj : ∀ p ∈ seeds, Set.InjOn (base p) (↑fixed : Set I))
    (hfixed : ∀ p ∈ seeds, ∀ i ∈ fixed, base p i ∈ allowed p i) :
    seeds.card * choices ^ (Fintype.card I - fixed.card) ≤
      (seedCompletions seeds fixed allowed base).card := by
  classical
  let E (p : Seed) := extendingEmbeddings (allowed p) fixed (base p)
  have hpairwise : (↑seeds : Set Seed).PairwiseDisjoint E := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro z hpZ hqZ
    apply hne
    exact hdis p hp q hq fun i hi =>
      ((mem_extendingEmbeddings.mp hpZ).2 i hi).symm.trans ((mem_extendingEmbeddings.mp hqZ).2 i hi)
  calc
    _ = ∑ _p ∈ seeds, choices ^ (Fintype.card I - fixed.card) := by simp
    _ ≤ ∑ p ∈ seeds, (E p).card := Finset.sum_le_sum fun p hp =>
      pow_le_card_extendingEmbeddings (allowed p) choices (hlarge p hp)
        fixed (base p) (hinj p hp) (hfixed p hp)
    _ = _ := (Finset.card_biUnion hpairwise).symm

end SeedCompletion

section Quantitative

def missingFactor (m : ℕ) : ℝ := 2 * (m : ℝ)^6 + (m : ℝ)^7

def pageFactor (m : ℕ) : ℝ := ((m - 4 : ℕ) : ℝ) * ((m : ℝ)^m * (m : ℝ))

/-- The total missing-edge count, obtained from the vertex-degree estimate. -/
theorem missing_card_le_of_vertex_bounds {n : ℕ} {M : Hypergraph (Fin n)} {ε : ℝ}
    (h4 : Uniform 4 M) (hvert : ∀ v : Fin n, (degree M {v} : ℝ) ≤ ε * (n : ℝ)^3) :
    (M.card : ℝ) ≤ ε * (n : ℝ)^4 / 4 := by
  have hsum : ∑ v : Fin n, (degree M {v} : ℝ) = (M.card : ℝ) * 4 := by
    exact_mod_cast sum_vertex_degrees_eq 4 M h4
  have h : (M.card : ℝ) * 4 ≤ (n : ℝ) * (ε * (n : ℝ)^3) := calc
    _ = ∑ v : Fin n, (degree M {v} : ℝ) := hsum.symm
    _ ≤ ∑ _v : Fin n, ε * (n : ℝ)^3 := Finset.sum_le_sum fun v _ => hvert v
    _ = _ := by simp
  linarith only [h]

/-- The quantitative upper bound for candidates after applying the missing
vertex-degree hypothesis. The (n^{m-3}) term counts pages. -/
theorem card_candidates_scaled_le {n m : ℕ} (hm : 6 ≤ m) {a b : Fin n} (hab : a ≠ b)
    {R M : Hypergraph (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) (h4 : Uniform 4 M)
    (hvert : ∀ v : Fin n, (degree M {v} : ℝ) ≤ ε * (n : ℝ)^3)
    (hfree : TwoPageFree m R) (labels : Finset ((Fin m ↪ Fin n) × Fin m))
    (hp : ∀ p ∈ labels, ({a, b} : Finset (Fin n)) ⊆ univ.map p.1)
    (hvalid : ∀ p ∈ labels, p ∉ labelsWithMissingEdge m a b M labels →
      cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset (Fin n)) ⊆ cycleEdge p.1 p.2) :
    (labels.card : ℝ) ≤ missingFactor m * ε * (n : ℝ)^(m - 2) +
      pageFactor m * (n : ℝ)^(m - 3) := by
  have hNat := card_candidates_le (by omega : 5 ≤ m) hab R M h4 hfree labels hp hvalid
  simp only [Fintype.card_fin] at hNat
  have hcount : (labels.card : ℝ) ≤
      ((degree M {a} : ℝ) + (degree M {b} : ℝ)) * ((m : ℝ)^5 * ((n : ℝ)^(m - 5) * m)) +
        (M.card : ℝ) * ((m : ℝ)^6 * ((n : ℝ)^(m - 6) * m)) +
        pageFactor m * (n : ℝ)^(m - 3) := by
    unfold pageFactor
    exact_mod_cast hNat
  have hd : (degree M {a} : ℝ) + (degree M {b} : ℝ) ≤ 2 * ε * (n : ℝ)^3 := by
    linarith only [hvert a, hvert b]
  have hM : (M.card : ℝ) ≤ ε * (n : ℝ)^4 :=
    (missing_card_le_of_vertex_bounds h4 hvert).trans (by
      have hnonneg : 0 ≤ ε * (n : ℝ)^4 := by positivity
      linarith)
  have hpow₅ : (n : ℝ)^3 * (n : ℝ)^(m-5) = (n : ℝ)^(m-2) := by
    rw [← pow_add, show 3 + (m - 5) = m - 2 by omega]
  have hpow₆ : (n : ℝ)^4 * (n : ℝ)^(m-6) = (n : ℝ)^(m-2) := by
    rw [← pow_add, show 4 + (m - 6) = m - 2 by omega]
  calc
    _ ≤ 2 * ε * (n : ℝ)^3 * ((m : ℝ)^5 * ((n : ℝ)^(m - 5) * m)) +
        ε * (n : ℝ)^4 * ((m : ℝ)^6 * ((n : ℝ)^(m - 6) * m)) +
        pageFactor m * (n : ℝ)^(m - 3) :=
      hcount.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
        (mul_le_mul_of_nonneg_right hM (by positivity))) (le_refl _))
    _ = _ := by
      unfold missingFactor
      rw [show 2 * ε * (n : ℝ)^3 * ((m : ℝ)^5 * ((n : ℝ)^(m - 5) * m)) =
          2 * (m : ℝ)^6 * ε * ((n : ℝ)^3 * (n : ℝ)^(m-5)) by ring,
        show ε * (n : ℝ)^4 * ((m : ℝ)^6 * ((n : ℝ)^(m - 6) * m)) =
          (m : ℝ)^7 * ε * ((n : ℝ)^4 * (n : ℝ)^(m-6)) by ring,
        hpow₅, hpow₆]
      ring

/-- The common output of the two constructions of candidate embeddings.
The conditions depend on the part word but the label count suffices for
assembling the quantitative contradiction. -/
def LabelSupply (k : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ (R : Hypergraph (Fin n)) (X : Finset (Fin n)), Uniform 4 R →
      TightCycleFree (cycleLength k) R → n ≤ 3 * X.card → n ≤ 3 * (n - X.card) →
      ∀ {a b : Fin n}, a ≠ b → η * (n : ℝ)^2 ≤ (degree (R \ oddTemplate X) {a,b} : ℝ) →
      ∃ labels : Finset ((Fin (cycleLength k) ↪ Fin n) × Fin (cycleLength k)),
        c * (n : ℝ)^(cycleLength k - 2) ≤ (labels.card : ℝ) ∧
        (∀ p ∈ labels, ({a, b} : Finset (Fin n)) ⊆ univ.map p.1) ∧
        ∀ p ∈ labels,
          p ∉ labelsWithMissingEdge (cycleLength k) a b (oddTemplate X \ R) labels →
          cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset (Fin n)) ⊆ cycleEdge p.1 p.2

/-- The small constants in Claim 4.6 follow from the lower bound on
candidate labels. -/
theorem badPairDegreeBound_of_labelSupply {k : ℕ} (hk : 1 ≤ k)
    (supply : LabelSupply k) : BadPairDegreeBound k := by
  classical
  let m := cycleLength k
  have hm : 6 ≤ m := by unfold m cycleLength; omega
  intro η hη
  obtain ⟨c, hc, N, hSupply⟩ := supply η hη
  let ε := c / (4 * (missingFactor m + 1))
  have hK : 0 ≤ missingFactor m := by unfold missingFactor; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hKε : missingFactor m * ε ≤ c / 4 := by
    unfold ε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 4 * (missingFactor m + 1) by positivity)).2
    nlinarith only [hK, hc]
  obtain ⟨N', hN'⟩ := exists_nat_ge (4 * pageFactor m / c)
  refine ⟨ε, hε, max 1 (max N N'), ?_⟩
  intro n hn R X h4 hFree hTwo ⟨hX, hY, hM⟩ p hp
  by_contra! hbad
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
  obtain ⟨labels, hlower, hpair, hvalid⟩ := hSupply n (by omega) R X h4 hFree hX hY hab hbad
  have hM4 : Uniform 4 (oddTemplate X \ R) := fun _ he =>
    (mem_oddTemplate_iff.mp (Finset.mem_sdiff.mp he).1).1
  have hupper := card_candidates_scaled_le hm hab hε.le hM4 hM hTwo labels hpair hvalid
  have hNn : (N' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N' ≤ n by omega)
  have hpage : pageFactor m ≤ (c / 4) * (n : ℝ) := by
    have hBound := (div_le_iff₀ hc).mp (hN'.trans hNn)
    linarith only [hBound]
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n : ℝ) * (n : ℝ)^(m-3) = (n : ℝ)^(m-2) := by
    conv_lhs => lhs; rw [← pow_one (n : ℝ)]
    rw [← pow_add, show 1 + (m - 3) = m - 2 by omega]
  have hub : (labels.card : ℝ) ≤ (c / 2) * (n : ℝ)^(m-2) := calc
    _ ≤ (c / 4) * (n : ℝ)^(m-2) + ((c / 4) * (n : ℝ)) * (n : ℝ)^(m-3) :=
      hupper.trans (add_le_add (mul_le_mul_of_nonneg_right hKε (by positivity))
        (mul_le_mul_of_nonneg_right hpage (by positivity)))
    _ = _ := by rw [mul_assoc, hpow]; ring
  change c * (n : ℝ)^(m-2) ≤ (labels.card : ℝ) at hlower
  have hpos : 0 < c * (n : ℝ)^(m-2) := by positivity
  linarith only [hub, hlower, hpos]

end Quantitative

section SeedStructure

variable [Fintype V]

theorem oddTemplate_compl (X : Finset V) : oddTemplate Xᶜ = oddTemplate X := by
  ext e
  have hds : partSize X e + partSize Xᶜ e = e.card := by
    have h := Finset.card_sdiff_add_card_inter e X
    rw [Finset.sdiff_eq_inter_compl] at h
    exact (Nat.add_comm _ _).trans h
  rw [mem_oddTemplate_iff, mem_oddTemplate_iff]
  omega

omit [Fintype V] in
private lemma partSize_insert {X e : Finset V} {v : V} (hv : v ∉ e) :
    partSize X (insert v e) = partSize X e + if v ∈ X then 1 else 0 := by
  unfold partSize
  by_cases h : v ∈ X
  · have h' : v ∉ e ∩ X := fun hin => hv (Finset.mem_inter.mp hin).1
    rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem h', if_pos h]
  · simp [h]

/-- The two positions outside a prescribed pair in a bad edge. The
four-set parity tells whether the two new vertices are in the same part. -/
structure Tail (X : Finset V) (a b : V) (e : Finset V) where
  c : V
  d : V
  c_ne_a : c ≠ a
  c_ne_b : c ≠ b
  d_ne_a : d ≠ a
  d_ne_b : d ≠ b
  c_ne_d : c ≠ d
  edge_eq : e = {a, b, c, d}
  parts_iff : (c ∈ X ↔ d ∈ X) ↔ (a ∈ X ↔ b ∈ X)

theorem exists_tail {X e : Finset V} {a b : V} (hab : a ≠ b)
    (he : e.card = 4) (heven : e ∉ oddTemplate X) (hp : ({a,b} : Finset V) ⊆ e) :
    Nonempty (Tail X a b e) := by
  have hp2 : ({a,b} : Finset V).card = 2 := by simp [hab]
  have hrest : (e \ {a,b}).card = 2 := by rw [Finset.card_sdiff_of_subset hp, he, hp2]
  obtain ⟨c, d, hcd, hrest'⟩ := Finset.card_eq_two.mp hrest
  have hcv : c ∉ ({a,b} : Finset V) :=
    (Finset.mem_sdiff.mp (by rw [hrest']; simp)).2
  have hdv : d ∉ ({a,b} : Finset V) :=
    (Finset.mem_sdiff.mp (by rw [hrest']; simp)).2
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hcv hdv
  have hform : e = {a,b,c,d} := by
    have h := Finset.union_sdiff_of_subset hp
    rw [hrest'] at h
    calc
      e = ({a,b} : Finset V) ∪ {c,d} := h.symm
      _ = _ := by ext x; simp [or_left_comm, or_comm]
  refine ⟨⟨c, d, hcv.1, hcv.2, hdv.1, hdv.2, hcd, hform, ?_⟩⟩
  have hpar : partSize X e % 2 = 0 := by
    have hh : partSize X e % 2 ≠ 1 := fun h => heven (mem_oddTemplate_iff.mpr ⟨he, h⟩)
    omega
  have hdSize : partSize X ({d} : Finset V) = if d ∈ X then 1 else 0 := by
    simpa [partSize] using partSize_insert (X := X) (e := ∅) (v := d) (by simp)
  rw [hform, partSize_insert (by simp [hab, Ne.symm hcv.1, Ne.symm hdv.1]),
    partSize_insert (by simp [Ne.symm hcv.2, Ne.symm hdv.2]),
    partSize_insert (by simp [hcd]), hdSize] at hpar
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X <;> by_cases hd : d ∈ X <;>
    simp [ha, hb, hc, hd] at hpar ⊢

end SeedStructure

section PrescribedSlots

/- The suffix is immaterial outside the fixed slots of a partial assignment. -/

def prefixSlots {r m : ℕ} (h : r ≤ m) : Finset (Fin m) :=
  univ.map (Fin.castLEEmb h)

@[simp] theorem card_prefixSlots {r m : ℕ} (h : r ≤ m) :
    (prefixSlots h).card = r := by simp [prefixSlots]

@[simp] theorem mem_prefixSlots {r m : ℕ} (h : r ≤ m) (i : Fin m) :
    i ∈ prefixSlots h ↔ i.val < r := by
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.isLt
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i.val,hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

def vectorOfFour (a b c d : V) : Fin 4 → V := ![a,b,c,d]

omit [DecidableEq V] in
theorem vectorOfFour_injective {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective (vectorOfFour a b c d) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [vectorOfFour]

def fillTail {m : ℕ} (f : Fin 4 → V) (extra : V) (i : Fin m) : V :=
  if h : i.val < 4 then f ⟨i.val, h⟩ else extra

omit [DecidableEq V] in
@[simp] theorem fillTail_at_cast {m : ℕ} (hm : 4 ≤ m) (f : Fin 4 → V) (extra : V)
    (i : Fin 4) : fillTail f extra (Fin.castLEEmb hm i) = f i := by
  have h : (Fin.castLEEmb hm i).val < 4 := i.isLt
  rw [fillTail, dif_pos h]
  rfl

omit [DecidableEq V] in
theorem fillTail_injOn {m : ℕ} (hm : 4 ≤ m) (f : Fin 4 ↪ V) (extra : V) :
    Set.InjOn (fillTail f extra) (↑(prefixSlots hm) : Set (Fin m)) := by
  intro i hi j hj heq
  have hi' := (mem_prefixSlots hm i).mp hi
  have hj' := (mem_prefixSlots hm j).mp hj
  rw [fillTail, dif_pos hi', fillTail, dif_pos hj'] at heq
  exact Fin.ext (congrArg (fun j : Fin 4 => j.val) (f.injective heq))

omit [DecidableEq V] in
theorem fillTail_injOn_last {m : ℕ} (hm : 6 ≤ m) (f : Fin 4 ↪ V) (extra : V)
    (hExtra : ∀ i : Fin 4, f i ≠ extra) (last : Fin m) (hlast : last.val + 1 = m) :
    Set.InjOn (fillTail f extra)
      (↑(insert last (prefixSlots (by omega : 4 ≤ m))) : Set (Fin m)) := by
  have hl : ¬ last.val < 4 := by omega
  intro i hi j hj heq
  change i ∈ insert last (prefixSlots (by omega : 4 ≤ m)) at hi
  change j ∈ insert last (prefixSlots (by omega : 4 ≤ m)) at hj
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · rfl
    · have hj' := (mem_prefixSlots (by omega : 4 ≤ m) j).mp hj
      rw [fillTail, dif_neg hl, fillTail, dif_pos hj'] at heq
      exact (hExtra _ heq.symm).elim
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · have hi' := (mem_prefixSlots (by omega : 4 ≤ m) i).mp hi
      rw [fillTail, dif_pos hi', fillTail, dif_neg hl] at heq
      exact (hExtra _ heq).elim
    · exact fillTail_injOn (by omega) f extra hi hj heq

theorem first_window_eq_prefix {m : ℕ} (hm : 4 ≤ m) (first : Fin m) (hf : first.val = 0) :
    windowVertices first = prefixSlots hm := by
  ext j
  rw [mem_windowVertices_iff_intervals hm, mem_prefixSlots]
  have hj := j.isLt
  omega

theorem last_window_eq_prefix {m : ℕ} (hm : 6 ≤ m) (last : Fin m) (hl : last.val + 1 = m) :
    windowVertices last = insert last (prefixSlots (by omega : 3 ≤ m)) := by
  ext j
  rw [mem_windowVertices_iff_intervals (by omega : 4 ≤ m), Finset.mem_insert, mem_prefixSlots]
  have h : j = last ↔ j.val = last.val := ⟨congrArg Fin.val, Fin.ext⟩
  rw [h]
  have hj := j.isLt
  omega

section PartAssignments

variable [Fintype V]

def allowedPart {m : ℕ} (X : Finset V) (w : Fin m → Bool) (i : Fin m) : Finset V :=
  if w i then X else Xᶜ

@[simp] theorem mem_allowedPart {m : ℕ} (X : Finset V) (w : Fin m → Bool) (i : Fin m) (v : V) :
    v ∈ allowedPart X w i ↔ decide (v ∈ X) = w i := by
  cases h : w i <;> simp [allowedPart, h]

private theorem allowed_has_choices {m choices : ℕ} {X : Finset V} {w : Fin m → Bool}
    (hX : choices + m ≤ X.card) (hY : choices + m ≤ Xᶜ.card) (i : Fin m) :
    choices + m ≤ (allowedPart X w i).card := by
  cases h : w i
  · simpa [allowedPart, h] using hY
  · simpa [allowedPart, h] using hX

private theorem zeroWord_first_four {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    word .samePart (4 * k + 2) (Fin.castLEEmb (by omega) i) = false := by
  rw [show word .samePart (4 * k + 2) = pairDegreeSamePartWord (4 * k + 2) by rfl,
    pairDegreeSamePartWord_formula k hk]
  have hi : ¬4 ≤ i.val := Nat.not_le_of_lt i.isLt
  simp [hi]

private theorem splitWord_first_four {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    word .splitPart (4 * k + 2) (Fin.castLEEmb (by omega) i) = decide (i.val % 2 = 1) := by
  rw [show word .splitPart (4 * k + 2) = pairDegreeSplitPartWord (4 * k + 2) by rfl,
    pairDegreeSplitPartWord_formula k hk]
  have hi : ¬4 ≤ i.val := Nat.not_le_of_lt i.isLt
  simp [hi]

private theorem splitWord_last {k : ℕ} (hk : 1 ≤ k) (last : Fin (4 * k + 2))
    (hLast : last.val + 1 = 4 * k + 2) :
    word .splitPart (4 * k + 2) last = true := by
  rw [show word .splitPart (4 * k + 2) = pairDegreeSplitPartWord (4 * k + 2) by rfl,
    pairDegreeSplitPartWord_formula k hk]
  have : last.val % 2 = 1 := by omega
  simp [this]

omit [Fintype V] [DecidableEq V] in
private theorem apply_at_start {m : ℕ} (hm : 4 ≤ m) {z : Fin m ↪ V}
    {f : Fin 4 → V} {extra : V}
    (hfill : ∀ i ∈ prefixSlots hm, z i = fillTail f extra i) (i : Fin 4) :
    z (Fin.castLEEmb hm i) = f i :=
  (hfill (Fin.castLEEmb hm i) ((mem_prefixSlots hm _).mpr i.isLt)).trans (fillTail_at_cast hm f extra i)

omit [Fintype V] in
private theorem first_window_of_start {m : ℕ} (hm : 4 ≤ m) {z : Fin m ↪ V}
    {a b c d extra : V} (first : Fin m) (hfirst : first.val = 0)
    (hfill : ∀ i ∈ prefixSlots hm, z i = fillTail (vectorOfFour a b c d) extra i) :
    cycleEdge z first = {a,b,c,d} := by
  have hstart := apply_at_start hm hfill
  simp only [Fin.coe_castLEEmb] at hstart
  unfold cycleEdge
  rw [first_window_eq_prefix hm first hfirst, prefixSlots, Finset.map_map]
  rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp [hstart, vectorOfFour]

omit [Fintype V] in
private theorem last_window_of_start {m : ℕ} (hm : 6 ≤ m) {z : Fin m ↪ V}
    {a b c d extra : V} (last : Fin m) (hlast : last.val + 1 = m)
    (hfill : ∀ i ∈ prefixSlots (by omega : 4 ≤ m),
      z i = fillTail (vectorOfFour a b c d) extra i) :
    cycleEdge z last = {z last,a,b,c} := by
  have hstart := apply_at_start (by omega : 4 ≤ m) hfill
  have h₀ : Fin.castLEEmb (by omega : 3 ≤ m) (0 : Fin 3) =
      Fin.castLEEmb (by omega : 4 ≤ m) (0 : Fin 4) := rfl
  have h₁ : Fin.castLEEmb (by omega : 3 ≤ m) (1 : Fin 3) =
      Fin.castLEEmb (by omega : 4 ≤ m) (1 : Fin 4) := rfl
  have h₂ : Fin.castLEEmb (by omega : 3 ≤ m) (2 : Fin 3) =
      Fin.castLEEmb (by omega : 4 ≤ m) (2 : Fin 4) := rfl
  simp only [Fin.coe_castLEEmb] at h₀ h₁ h₂ hstart
  unfold cycleEdge
  rw [last_window_eq_prefix hm last hlast, prefixSlots, Finset.map_insert, Finset.map_map]
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
  simp [h₀, h₁, h₂, hstart, vectorOfFour]

end PartAssignments

end PrescribedSlots

section SamePartSupply

variable [Fintype V]

/-- For a pair in the zero part, every bad edge through it gives a distinct
four-slot seed. Either both other vertices are in the zero part (the first
word), or both are in the one part (the second word). -/
theorem samePart_supply {k choices : ℕ} (hk : 1 ≤ k) {R : Hypergraph V} (hR : Uniform 4 R)
    {X : Finset V} {a b : V} (hab : a ≠ b) (ha : a ∉ X) (hb : b ∉ X)
    (hX : choices + (4 * k + 2) ≤ X.card) (hY : choices + (4 * k + 2) ≤ Xᶜ.card) :
    ∃ labels : Finset ((Fin (4 * k + 2) ↪ V) × Fin (4 * k + 2)),
      degree (R \ oddTemplate X) {a,b} * choices ^ (4 * k + 2 - 4) ≤ labels.card ∧
      (∀ p ∈ labels, ({a, b} : Finset V) ⊆ univ.map p.1) ∧
      ∀ p ∈ labels, p ∉ labelsWithMissingEdge (4 * k + 2) a b (oddTemplate X \ R) labels →
        cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset V) ⊆ cycleEdge p.1 p.2 := by
  classical
  let m := 4 * k + 2
  have hm : 6 ≤ m := by unfold m; omega
  have hm4 : 4 ≤ m := by omega
  let S := prefixSlots hm4
  let seeds := (R \ oddTemplate X).filter fun e => ({a,b} : Finset V) ⊆ e
  have hSeed (p : ↥seeds) : p.val ∈ R ∧ p.val ∉ oddTemplate X ∧ ({a,b} : Finset V) ⊆ p.val := by
    obtain ⟨hq, hp⟩ := Finset.mem_filter.mp p.property
    obtain ⟨hIn, hOut⟩ := Finset.mem_sdiff.mp hq
    exact ⟨hIn, hOut, hp⟩
  let tail (p : ↥seeds) : Tail X a b p.val :=
    Classical.choice (exists_tail hab (hR _ (hSeed p).1) (hSeed p).2.1 (hSeed p).2.2)
  let kind (p : ↥seeds) : WordType := if (tail p).c ∈ X then .splitPart else .samePart
  let f (p : ↥seeds) := vectorOfFour a (tail p).c b (tail p).d
  let base (p : ↥seeds) := fillTail (m := m) (f p) a
  let allowed (p : ↥seeds) := allowedPart X (word (kind p) m)
  have hInj (p : ↥seeds) : Function.Injective (f p) :=
    vectorOfFour_injective (Ne.symm (tail p).c_ne_a) hab (Ne.symm (tail p).d_ne_a)
      (tail p).c_ne_b (tail p).c_ne_d (Ne.symm (tail p).d_ne_b)
  have hAllowed (p : ↥seeds) : ∀ i ∈ S, base p i ∈ allowed p i := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    rw [show base p (Fin.castLEEmb hm4 i) = f p i from fillTail_at_cast hm4 _ _ _]
    apply (mem_allowedPart X _ _ _).mpr
    have hcd := (tail p).parts_iff.mpr (by simp [ha, hb])
    by_cases hc : (tail p).c ∈ X
    · have hd := hcd.mp hc
      change decide (f p i ∈ X) = word (kind p) m (Fin.castLEEmb hm4 i)
      rw [show kind p = .splitPart by simp [kind,hc], splitWord_first_four hk]
      fin_cases i <;> simp [f, vectorOfFour, ha, hb, hc, hd]
    · have hd : (tail p).d ∉ X := fun h => hc (hcd.mpr h)
      change decide (f p i ∈ X) = word (kind p) m (Fin.castLEEmb hm4 i)
      rw [show kind p = .samePart by simp [kind,hc], zeroWord_first_four hk]
      fin_cases i <;> simp [f, vectorOfFour, ha, hb, hc, hd]
  have hdiff (p q : ↥seeds) (heq : ∀ i ∈ S, base p i = base q i) : p = q := by
    have hc := heq (Fin.castLEEmb hm4 (1 : Fin 4)) ((mem_prefixSlots hm4 _).mpr (1 : Fin 4).isLt)
    have hd := heq (Fin.castLEEmb hm4 (3 : Fin 4)) ((mem_prefixSlots hm4 _).mpr (3 : Fin 4).isLt)
    have hc' : (tail p).c = (tail q).c := by simpa [base, f, vectorOfFour] using hc
    have hd' : (tail p).d = (tail q).d := by simpa [base, f, vectorOfFour] using hd
    apply Subtype.ext
    rw [(tail p).edge_eq, (tail q).edge_eq, hc', hd']
  let Z := seedCompletions seeds.attach S allowed base
  let last : Fin m := ⟨m - 1, by omega⟩
  let mapLast : (Fin m ↪ V) ↪ (Fin m ↪ V) × Fin m :=
    ⟨fun z => (z,last), fun _ _ h => congrArg Prod.fst h⟩
  let labels := Z.map mapLast
  have hlower := card_seedCompletions_ge seeds.attach S allowed base choices
    (fun p _ q _ => hdiff p q)
    (fun p _ i => by
      rw [Fintype.card_fin]
      exact allowed_has_choices hX hY i)
    (fun p _ => fillTail_injOn hm4 ⟨f p, hInj p⟩ a)
    (fun p _ => hAllowed p)
  have hL : seeds.card * choices^(m-4) ≤ labels.card := by
    simpa only [labels, Finset.card_map, Finset.card_attach, Fintype.card_fin,
      S, card_prefixSlots] using hlower
  let i₀ : Fin m := Fin.castLEEmb hm4 (0 : Fin 4)
  let i₂ : Fin m := Fin.castLEEmb hm4 (2 : Fin 4)
  have hdecode (p : (Fin m ↪ V) × Fin m) (hp : p ∈ labels) :
      ∃ q : ↥seeds, p.2 = last ∧ (∀ i, decide (p.1 i ∈ X) = word (kind q) m i) ∧
        ∀ i ∈ S, p.1 i = base q i := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hzal, hzval⟩ := mem_extendingEmbeddings.mp hq
    exact ⟨q, rfl, fun i => (mem_allowedPart X _ _ _).mp (hzal i), hzval⟩
  have assign_pair (p : (Fin m ↪ V) × Fin m) (q : ↥seeds)
      (hfill : ∀ i ∈ S, p.1 i = base q i) : p.1 i₀ = a ∧ p.1 i₂ = b := by
    have hstart := apply_at_start hm4 hfill
    exact ⟨by simpa [i₀,f,vectorOfFour] using hstart (0 : Fin 4),
      by simpa [i₂,f,vectorOfFour] using hstart (2 : Fin 4)⟩
  refine ⟨labels, hL, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, _, hfill⟩ := hdecode p hp
    obtain ⟨ha0,hb2⟩ := assign_pair p q hfill
    rw [← ha0, ← hb2]
    exact vertex_pair_in_range p.1 i₀ i₂
  · intro p hp hnon
    obtain ⟨q, hLast, hpart, hfill⟩ := hdecode p hp
    obtain ⟨ha0,hb2⟩ := assign_pair p q hfill
    have he := first_window_of_start hm4 i₀ rfl hfill
    have hfirst : cycleEdge p.1 i₀ ∈ R := by
      have hswap : ({a, (tail q).c, b, (tail q).d} : Finset V) = q.val := by
        calc
          _ = ({a, b, (tail q).c, (tail q).d} : Finset V) := by
            ext x
            simp [or_left_comm]
          _ = q.val := (tail q).edge_eq.symm
      rw [he, hswap]
      exact (hSeed q).1
    have hOmit : p.2.val + 1 = 4 * k + 2 := by
      rw [hLast]
      change m - 1 + 1 = m
      omega
    exact samePart_candidates_valid hk i₀ i₂ rfl rfl hp ha0 hb2 hOmit (kind q) hpart hfirst hnon

end SamePartSupply

section CrossingSupply

variable [Fintype V]

/-- Eligible fourth vertices once a vertex of the zero part has been fixed. -/
def crossNeighbors (R : Hypergraph V) (X : Finset V) (a b c : V) : Finset V :=
  X.filter fun d => d ≠ b ∧ ({a,b,c,d} : Finset V) ∈ R \ oddTemplate X

theorem card_crossing_pairs {R : Hypergraph V} (hR : Uniform 4 R)
    {X : Finset V} {a b : V} (ha : a ∉ X) (hb : b ∈ X) :
    ∑ c ∈ Xᶜ.erase a, (crossNeighbors R X a b c).card = degree (R \ oddTemplate X) {a,b} := by
  classical
  let A := Xᶜ.erase a
  let pairs := A.sigma (crossNeighbors R X a b)
  let target := (R \ oddTemplate X).filter fun e => ({a,b} : Finset V) ⊆ e
  let edge (p : Σ _ : V, V) : Finset V := {a,b,p.1,p.2}
  have hCross : a ≠ b := fun h => ha (h.symm ▸ hb)
  have hmem (p : Σ _ : V, V) (hp : p ∈ pairs) : p.1 ∉ X ∧ p.1 ≠ a ∧
      p.2 ∈ X ∧ p.2 ≠ b ∧ edge p ∈ R \ oddTemplate X := by
    obtain ⟨hleft, hright⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hc, hcX⟩ := Finset.mem_erase.mp hleft
    obtain ⟨hdX, hd, hEdge⟩ := Finset.mem_filter.mp hright
    exact ⟨Finset.mem_compl.mp hcX, hc, hdX, hd, hEdge⟩
  have hInj : Set.InjOn edge (↑pairs : Set (Σ _ : V, V)) := by
    intro p hp q hq heq
    obtain ⟨c,d⟩ := p
    obtain ⟨c',d'⟩ := q
    obtain ⟨hcX,hcA,hdX,hdB,_⟩ := hmem ⟨c,d⟩ hp
    obtain ⟨hc'X,hc'A,hd'X,hd'B,_⟩ := hmem ⟨c',d'⟩ hq
    have hmc : c ∈ ({a,b,c',d'} : Finset V) := by
      change ({a,b,c,d} : Finset V) = {a,b,c',d'} at heq
      rw [← heq]
      simp
    have hmd : d ∈ ({a,b,c',d'} : Finset V) := by
      change ({a,b,c,d} : Finset V) = {a,b,c',d'} at heq
      rw [← heq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmc hmd
    have hc : c = c' := by
      rcases hmc with h | h | h | h
      · exact (hcA h).elim
      · exact (hcX (h.symm ▸ hb)).elim
      · exact h
      · exact (hcX (h.symm ▸ hd'X)).elim
    have hd : d = d' := by
      rcases hmd with h | h | h | h
      · exact (ha (h ▸ hdX)).elim
      · exact (hdB h).elim
      · exact (hc'X (h ▸ hdX)).elim
      · exact h
    subst c'
    subst d'
    rfl
  have hImage : pairs.image edge = target := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(hmem p hp).2.2.2.2, by unfold edge; simp⟩
    · intro he
      obtain ⟨heB,hepair⟩ := Finset.mem_filter.mp he
      obtain ⟨heR,heNotT⟩ := Finset.mem_sdiff.mp heB
      obtain ⟨tail⟩ := exists_tail hCross (hR e heR) heNotT hepair
      have hCross' : ¬ (tail.c ∈ X ↔ tail.d ∈ X) := fun h =>
        ha ((tail.parts_iff.mp h).mpr hb)
      by_cases hc : tail.c ∈ X
      · have hd : tail.d ∉ X := fun h => hCross' ⟨fun _ => h, fun _ => hc⟩
        have heq : ({a,b,tail.d,tail.c} : Finset V) = e := by
          calc
            _ = ({a,b,tail.c,tail.d} : Finset V) := by
              ext x
              simp [or_comm]
            _ = e := tail.edge_eq.symm
        refine Finset.mem_image.mpr ⟨⟨tail.d,tail.c⟩, ?_, heq⟩
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_erase.mpr ⟨tail.d_ne_a, Finset.mem_compl.mpr hd⟩,
            Finset.mem_filter.mpr ⟨hc, tail.c_ne_b, heq.symm ▸ heB⟩⟩
      · have hd : tail.d ∈ X := by
          by_contra hn
          exact hCross' ⟨fun p => (hc p).elim, fun p => (hn p).elim⟩
        refine Finset.mem_image.mpr ⟨⟨tail.c,tail.d⟩, ?_, tail.edge_eq.symm⟩
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_erase.mpr ⟨tail.c_ne_a, Finset.mem_compl.mpr hc⟩,
            Finset.mem_filter.mpr ⟨hd, tail.d_ne_b, tail.edge_eq ▸ heB⟩⟩
  change (∑ c ∈ A, (crossNeighbors R X a b c).card) = target.card
  rw [← hImage, Finset.card_image_of_injOn hInj]
  exact (Finset.card_sigma _ _).symm

/-- In the crossing case an ordered fork gives a five-slot seed, and both
non-template windows of every completion belong to the graph. -/
theorem crossing_supply {k choices : ℕ} (hk : 1 ≤ k) {R : Hypergraph V}
    (hFree : TightCycleFree (4 * k + 2) R)
    {X : Finset V} {a b : V} (ha : a ∉ X) (hb : b ∈ X)
    (hX : choices + (4 * k + 2) ≤ X.card) (hY : choices + (4 * k + 2) ≤ Xᶜ.card) :
    ∃ labels : Finset ((Fin (4 * k + 2) ↪ V) × Fin (4 * k + 2)),
      (orderedForks (Xᶜ.erase a) (crossNeighbors R X a b)).card *
        choices ^ (4 * k + 2 - 5) ≤ labels.card ∧
      (∀ p ∈ labels, ({a, b} : Finset V) ⊆ univ.map p.1) ∧
      ∀ p ∈ labels, p ∉ labelsWithMissingEdge (4 * k + 2) a b (oddTemplate X \ R) labels →
        cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset V) ⊆ cycleEdge p.1 p.2 := by
  classical
  let m := 4 * k + 2
  have hm : 6 ≤ m := by unfold m; omega
  have hm4 : 4 ≤ m := by omega
  let last : Fin m := ⟨m - 1, by omega⟩
  let special : Fin m := ⟨m - 2, by omega⟩
  have hLast : last.val + 1 = m := by change m - 1 + 1 = m; omega
  have hSpecial : special.val + 2 = m := by change m - 2 + 2 = m; omega
  have hLast' : ¬ last.val < 4 := by omega
  let S := insert last (prefixSlots hm4)
  have hS : S.card = 5 := by
    unfold S
    rw [Finset.card_insert_of_notMem (fun h => hLast' ((mem_prefixSlots hm4 _).mp h)), card_prefixSlots]
  let P := Xᶜ.erase a
  let N := crossNeighbors R X a b
  let seeds := orderedForks P N
  have hSeed (p : Σ _ : V, V×V) (hp : p ∈ seeds) :
      (p.1 ∉ X ∧ p.1 ≠ a) ∧
      (p.2.1 ∈ X ∧ p.2.1 ≠ b ∧ ({a,b,p.1,p.2.1} : Finset V) ∈ R) ∧
      (p.2.2 ∈ X ∧ p.2.2 ≠ b ∧ ({a,b,p.1,p.2.2} : Finset V) ∈ R) ∧
      p.2.1 ≠ p.2.2 := by
    obtain ⟨hleft, hright⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd, hz, hdz⟩ := Finset.mem_offDiag.mp hright
    obtain ⟨hcA, hcX⟩ := Finset.mem_erase.mp hleft
    obtain ⟨hdX, hdB, hdR⟩ := Finset.mem_filter.mp hd
    obtain ⟨hzX, hzB, hzR⟩ := Finset.mem_filter.mp hz
    exact ⟨⟨Finset.mem_compl.mp hcX, hcA⟩,
      ⟨hdX, hdB, (Finset.mem_sdiff.mp hdR).1⟩, ⟨hzX, hzB, (Finset.mem_sdiff.mp hzR).1⟩, hdz⟩
  let f (p : Σ _ : V, V×V) := vectorOfFour a b p.1 p.2.1
  let base (p : Σ _ : V, V×V) := fillTail (m := m) (f p) p.2.2
  let allowed (_ : Σ _ : V, V×V) := allowedPart X (word .splitPart m)
  have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
  have hInj (p : Σ _ : V, V×V) (hp : p ∈ seeds) : Function.Injective (f p) := by
    obtain ⟨⟨hcX,hcA⟩,⟨hdX,hdB,_⟩,_,_⟩ := hSeed p hp
    exact vectorOfFour_injective hab (Ne.symm hcA) (fun h => ha (h.symm ▸ hdX))
      (fun h => hcX (h ▸ hb)) (Ne.symm hdB) (fun h => hcX (h.symm ▸ hdX))
  have hLastVal (p : Σ _ : V, V×V) : base p last = p.2.2 := by
    unfold base fillTail
    rw [dif_neg hLast']
  have hAllowed (p : Σ _ : V, V×V) (hp : p ∈ seeds) : ∀ i ∈ S, base p i ∈ allowed p i := by
    obtain ⟨⟨hcX,_⟩,⟨hdX,_,_⟩,⟨hzX,_,_⟩,_⟩ := hSeed p hp
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hLastVal]
      apply (mem_allowedPart X _ _ _).mpr
      rw [splitWord_last hk last hLast]
      simp [hzX]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      rw [show base p (Fin.castLEEmb hm4 i) = f p i from fillTail_at_cast hm4 _ _ _]
      apply (mem_allowedPart X _ _ _).mpr
      change decide (f p i ∈ X) = word .splitPart m (Fin.castLEEmb hm4 i)
      rw [splitWord_first_four hk]
      fin_cases i <;> simp [f, vectorOfFour, ha, hb, hcX, hdX]
  have hdiff (p q : Σ _ : V, V×V) (heq : ∀ i ∈ S, base p i = base q i) : p = q := by
    have hc := heq (Fin.castLEEmb hm4 (2 : Fin 4)) (Finset.mem_insert_of_mem
      ((mem_prefixSlots hm4 _).mpr (2 : Fin 4).isLt))
    have hd := heq (Fin.castLEEmb hm4 (3 : Fin 4)) (Finset.mem_insert_of_mem
      ((mem_prefixSlots hm4 _).mpr (3 : Fin 4).isLt))
    have hz := heq last (Finset.mem_insert_self _ _)
    have hc' : p.1 = q.1 := by simpa [base, f, vectorOfFour] using hc
    have hd' : p.2.1 = q.2.1 := by simpa [base, f, vectorOfFour] using hd
    have hz' : p.2.2 = q.2.2 := by simpa only [hLastVal] using hz
    obtain ⟨c,d,z⟩ := p
    obtain ⟨c',d',z'⟩ := q
    change c = c' at hc'
    change d = d' at hd'
    change z = z' at hz'
    subst c'
    subst d'
    subst z'
    rfl
  have hInjS (p : Σ _ : V, V×V) (hp : p ∈ seeds) :
      Set.InjOn (base p) (↑S : Set (Fin m)) := by
    obtain ⟨⟨hcX,_⟩,⟨hdX,hdB,_⟩,⟨hzX,hzB,_⟩,hdz⟩ := hSeed p hp
    apply fillTail_injOn_last hm ⟨f p, hInj p hp⟩ p.2.2 _ last hLast
    intro i
    have haz : a ≠ p.2.2 := fun h => ha (h.symm ▸ hzX)
    have hcz : p.1 ≠ p.2.2 := fun h => hcX (h.symm ▸ hzX)
    fin_cases i <;> simp [f, vectorOfFour, haz, Ne.symm hzB, hcz, hdz]
  let Z := seedCompletions seeds S allowed base
  let mapSpecial : (Fin m ↪ V) ↪ (Fin m ↪ V) × Fin m :=
    ⟨fun z => (z,special), fun _ _ h => congrArg Prod.fst h⟩
  let labels := Z.map mapSpecial
  have hlower := card_seedCompletions_ge seeds S allowed base choices
    (fun p _ q _ => hdiff p q)
    (fun _ _ i => by rw [Fintype.card_fin]; exact allowed_has_choices hX hY i)
    hInjS hAllowed
  have hL : seeds.card * choices^(m-5) ≤ labels.card := by
    simpa only [labels, Finset.card_map, Fintype.card_fin, hS] using hlower
  let i₀ : Fin m := Fin.castLEEmb hm4 (0 : Fin 4)
  let i₁ : Fin m := Fin.castLEEmb hm4 (1 : Fin 4)
  have hdecode (p : (Fin m ↪ V) × Fin m) (hp : p ∈ labels) :
      ∃ q ∈ seeds, p.2 = special ∧ (∀ i, decide (p.1 i ∈ X) = word .splitPart m i) ∧
        ∀ i ∈ S, p.1 i = base q i := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q, hq, hq'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hzal, hzval⟩ := mem_extendingEmbeddings.mp hq'
    exact ⟨q, hq, rfl, fun i => (mem_allowedPart X _ _ _).mp (hzal i), hzval⟩
  have prefix_fill (p : (Fin m ↪ V) × Fin m) (q : Σ _ : V, V×V)
      (hf : ∀ i ∈ S, p.1 i = base q i) :
      ∀ i ∈ prefixSlots hm4, p.1 i = fillTail (vectorOfFour a b q.1 q.2.1) q.2.2 i :=
    fun i hi => hf i (Finset.mem_insert_of_mem hi)
  have assign_pair (p : (Fin m ↪ V) × Fin m) (q : Σ _ : V, V×V)
      (hfill : ∀ i ∈ S, p.1 i = base q i) : p.1 i₀ = a ∧ p.1 i₁ = b := by
    have hstart := apply_at_start hm4 (prefix_fill p q hfill)
    exact ⟨by simpa [i₀,vectorOfFour] using hstart (0 : Fin 4),
      by simpa [i₁,vectorOfFour] using hstart (1 : Fin 4)⟩
  refine ⟨labels, hL, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, _, _, hfill⟩ := hdecode p hp
    obtain ⟨ha0,hb1⟩ := assign_pair p q hfill
    rw [← ha0, ← hb1]
    exact vertex_pair_in_range p.1 i₀ i₁
  · intro p hp hnon
    obtain ⟨q, hq, hSpec, hpart, hfill⟩ := hdecode p hp
    obtain ⟨ha0,hb1⟩ := assign_pair p q hfill
    obtain ⟨_,⟨_,_,hOld⟩,⟨_,_,hNew⟩,_⟩ := hSeed q hq
    have hFirst : cycleEdge p.1 i₀ ∈ R := by
      rw [first_window_of_start hm4 i₀ rfl (prefix_fill p q hfill)]
      exact hOld
    have hEnd : cycleEdge p.1 last ∈ R := by
      have hz : p.1 last = q.2.2 := (hfill last (Finset.mem_insert_self _ _)).trans (hLastVal q)
      have hEq : ({q.2.2,a,b,q.1} : Finset V) = {a,b,q.1,q.2.2} := by
        ext x
        simp [or_comm, or_left_comm]
      rw [last_window_of_start hm last hLast (prefix_fill p q hfill), hz, hEq]
      exact hNew
    have hOmit : p.2.val + 2 = 4 * k + 2 := hSpec ▸ hSpecial
    exact crossing_candidates_valid hk i₀ i₁ last rfl rfl hLast hp ha0 hb1 hOmit
      hpart hFirst hEnd hFree hnon

end CrossingSupply

/-- The two seed constructions supply polynomially many candidate labels. -/
theorem labelSupply (k : ℕ) (hk : 1 ≤ k) : LabelSupply k := by
  classical
  let m := cycleLength k
  have hm : 6 ≤ m := by unfold m cycleLength; omega
  intro η hη
  let cA : ℝ := η / (6 : ℝ)^(m-4)
  let cB : ℝ := (η^2 / 2) / (6 : ℝ)^(m-5)
  let c : ℝ := min cA cB
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / η^2)
  have hc : 0 < c := by unfold c cA cB; positivity
  refine ⟨c, hc, max (12*m) N, ?_⟩
  intro n hn R X hR hFree hX hY a b hab hBadX
  let q := n / 4
  have hnLarge : 12 * m ≤ n := (le_max_left _ _).trans hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N ≤ n from (le_max_right _ _).trans hn)
  have hn0 : 0 < n := by omega
  have hq : (n : ℝ) / 6 ≤ (q : ℝ) := by
    have hnat : n ≤ 6 * q := by unfold q; omega
    have hreal : (n : ℝ) ≤ 6 * (q : ℝ) := by exact_mod_cast hnat
    linarith
  have hLargeη : 2 ≤ η^2 * (n : ℝ) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hη)).mp (hN.trans hNn)
    simpa only [mul_comm] using h
  have hq₄ : ((n : ℝ) / 6)^(m-4) ≤ (q : ℝ)^(m-4) :=
    pow_le_pow_left₀ (by positivity) hq _
  have hq₅ : ((n : ℝ) / 6)^(m-5) ≤ (q : ℝ)^(m-5) :=
    pow_le_pow_left₀ (by positivity) hq _
  have hcA : c * (n : ℝ)^(m-2) ≤ (η * (n : ℝ)^2) * ((n : ℝ) / 6)^(m-4) := calc
    _ ≤ cA * (n : ℝ)^(m-2) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    _ = _ := by
      have hp : (n : ℝ)^2 * (n : ℝ)^(m-4) = (n : ℝ)^(m-2) := by
        rw [← pow_add, show 2 + (m-4) = m-2 by omega]
      rw [← hp, div_pow]
      unfold cA
      ring
  have hcB : c * (n : ℝ)^(m-2) ≤ (η^2 * (n : ℝ)^3 / 2) * ((n : ℝ) / 6)^(m-5) := calc
    _ ≤ cB * (n : ℝ)^(m-2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = _ := by
      have hp : (n : ℝ)^3 * (n : ℝ)^(m-5) = (n : ℝ)^(m-2) := by
        rw [← pow_add, show 3 + (m-5) = m-2 by omega]
      rw [← hp, div_pow]
      unfold cB
      ring
  let supports (Y : Finset (Fin n)) : Prop :=
    ∃ labels : Finset ((Fin m ↪ Fin n) × Fin m),
        c * (n : ℝ)^(m-2) ≤ (labels.card : ℝ) ∧
        (∀ p ∈ labels, ({a, b} : Finset (Fin n)) ⊆ univ.map p.1) ∧
        ∀ p ∈ labels,
          p ∉ labelsWithMissingEdge m a b (oddTemplate Y \ R) labels →
          cyclePage p.1 p.2 ⊆ R ∧ ({a, b} : Finset (Fin n)) ⊆ cycleEdge p.1 p.2
  have one_sided (Y : Finset (Fin n)) (ha : a ∉ Y)
      (hlarge₁ : n ≤ 3 * Y.card) (hlarge₀ : n ≤ 3 * Yᶜ.card)
      (hBad : η * (n : ℝ)^2 ≤ (degree (R \ oddTemplate Y) {a,b} : ℝ)) : supports Y := by
    have hallowed₁ : q + m ≤ Y.card := by unfold q; omega
    have hallowed₀ : q + m ≤ Yᶜ.card := by unfold q; omega
    by_cases hb : b ∈ Y
    · obtain ⟨labels,hLabels,hPair,hValid⟩ :=
        crossing_supply hk hFree ha hb hallowed₁ hallowed₀
      have hPsize : (Yᶜ.erase a).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (Yᶜ.erase a)
      have hNsize (v : Fin n) (_ : v ∈ Yᶜ.erase a) : (crossNeighbors R Y a b v).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (crossNeighbors R Y a b v)
      have hSum : ∑ v ∈ Yᶜ.erase a, ((crossNeighbors R Y a b v).card : ℝ) =
          (degree (R \ oddTemplate Y) {a,b} : ℝ) := by exact_mod_cast card_crossing_pairs hR ha hb
      have hQ := half_cubic_le_card_orderedForks (Yᶜ.erase a) (crossNeighbors R Y a b)
        hn0 hη.le hPsize hNsize (hBad.trans_eq hSum.symm) hLargeη
      refine ⟨labels, ?_, hPair, hValid⟩
      exact hcB.trans ((mul_le_mul hQ hq₅ (by positivity) (by positivity)).trans
        (by exact_mod_cast hLabels))
    · obtain ⟨labels,hLabels,hPair,hValid⟩ :=
        samePart_supply hk hR hab ha hb hallowed₁ hallowed₀
      refine ⟨labels, ?_, hPair, hValid⟩
      exact hcA.trans ((mul_le_mul hBad hq₄ (by positivity) (by positivity)).trans
        (by exact_mod_cast hLabels))
  have hY' : n ≤ 3 * Xᶜ.card := by simpa [Finset.card_compl] using hY
  change supports X
  by_cases ha : a ∈ X
  · have hBadY : η * (n : ℝ)^2 ≤ (degree (R \ oddTemplate Xᶜ) {a,b} : ℝ) := by
      simpa only [oddTemplate_compl] using hBadX
    have hXC : n ≤ 3 * (Xᶜ)ᶜ.card := by simpa only [compl_compl] using hX
    have hsup := one_sided Xᶜ (by simpa) hY' hXC hBadY
    simpa only [supports, oddTemplate_compl] using hsup
  · exact one_sided X ha hX hY' hBadX

/-- Claim 4.6. -/
theorem badPairDegreeBound (k : ℕ) (hk : 1 ≤ k) : BadPairDegreeBound k :=
  badPairDegreeBound_of_labelSupply hk (labelSupply k hk)

end AntiRamsey.PairDegree
