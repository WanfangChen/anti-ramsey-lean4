import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import AntiRamsey.Basic

/-! Finite-family counting for Lemma 2.2. -/

namespace AntiRamsey

open Finset

variable {V A : Type*} [DecidableEq V]

/-- If a fixed set meets every member of a uniform family, count that family by
the choice of a point in the cover and the remaining vertices. -/
theorem card_le_cover_mul_choose (U cover : Finset V) (F : Finset (Finset V)) (r : ℕ)
    (hsub : ∀ s ∈ F, s ⊆ U) (hc : ∀ s ∈ F, s.card = r)
    (hcover : ∀ s ∈ F, (cover ∩ s).Nonempty) :
    F.card ≤ cover.card * U.card.choose (r - 1) := by
  let through (v : V) := (U.powersetCard (r - 1)).image (insert v)
  calc
    F.card ≤ (cover.biUnion through).card := by
      apply card_le_card
      intro s hs
      obtain ⟨v, hv⟩ := hcover s hs
      obtain ⟨hvc, hvs⟩ := mem_inter.mp hv
      refine mem_biUnion.mpr ⟨v, hvc, mem_image.mpr ⟨s.erase v, ?_, insert_erase hvs⟩⟩
      refine mem_powersetCard.mpr ⟨(erase_subset v s).trans (hsub s hs), ?_⟩
      rw [card_erase_of_mem hvs, hc s hs]
    _ ≤ cover.card * U.card.choose (r - 1) := by
      apply card_biUnion_le_card_mul
      intro v _
      exact card_image_le.trans_eq (card_powersetCard _ _)

/-- The outside vertex sets of pages over one omitted edge form an intersecting
family. Any one set covers the family and yields the required count. -/
theorem card_intersecting_le (U : Finset V) (F : Finset (Finset V)) (r : ℕ)
    (hr : 0 < r) (hsub : ∀ s ∈ F, s ⊆ U) (hc : ∀ s ∈ F, s.card = r)
    (hinter : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).Nonempty) :
    F.card ≤ r * U.card.choose (r - 1) := by
  by_cases hF : F.Nonempty
  · obtain ⟨cover, hcover⟩ := hF
    have hmeet : ∀ s ∈ F, (cover ∩ s).Nonempty := by
      intro s hs
      by_cases h : cover = s
      · have hpos : 0 < cover.card := by rw [hc cover hcover]; exact hr
        simpa [← h] using card_pos.mp hpos
      · exact hinter cover hcover s hs h
    simpa only [hc cover hcover] using card_le_cover_mul_choose U cover F r hsub hc hmeet
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    exact Nat.zero_le _

/-- Count labeled objects by their keys and a uniform bound on each fiber. -/
theorem card_le_mul_of_fibers_le {K : Type*} [DecidableEq A] [DecidableEq K]
    (objects : Finset A) (keys : Finset K) (key : A → K) (bound : ℕ)
    (hkey : ∀ x ∈ objects, key x ∈ keys)
    (hfiber : ∀ k ∈ keys, (objects.filter fun x => key x = k).card ≤ bound) :
    objects.card ≤ keys.card * bound := by
  calc
    objects.card ≤ (keys.biUnion fun k => objects.filter fun x => key x = k).card := by
      apply card_le_card
      intro x hx
      exact mem_biUnion.mpr ⟨key x, hkey x hx, mem_filter.mpr ⟨hx, rfl⟩⟩
    _ ≤ keys.card * bound := card_biUnion_le_card_mul _ _ _ hfiber

/-- Count the possible omitted edges that contain a prescribed vertex set. -/
theorem card_sets_containing_le_choose (U fixed : Finset V) (F : Finset (Finset V)) (r : ℕ)
    (hsub : ∀ s ∈ F, s ⊆ U) (hfixed : ∀ s ∈ F, fixed ⊆ s)
    (hc : ∀ s ∈ F, s.card = r) :
    F.card ≤ (U \ fixed).card.choose (r - fixed.card) := by
  let ext := (U \ fixed).powersetCard (r - fixed.card)
  calc
    F.card ≤ (ext.image (fixed ∪ ·)).card := by
      apply card_le_card
      intro s hs
      refine mem_image.mpr ⟨s \ fixed, mem_powersetCard.mpr ⟨?_, ?_⟩,
        union_sdiff_of_subset (hfixed s hs)⟩
      · intro v hv
        obtain ⟨hvs, hvfixed⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨hsub s hs hvs, hvfixed⟩
      · rw [card_sdiff_of_subset (hfixed s hs), hc s hs]
    _ ≤ (U \ fixed).card.choose (r - fixed.card) :=
      card_image_le.trans_eq (card_powersetCard _ _)

private abbrev PageLabel (m : ℕ) (V : Type*) := (Fin m ↪ V) × Fin m

private def omitted {m : ℕ} (p : PageLabel m V) : Finset V := cycleEdge p.1 p.2

private def outside {m : ℕ} (p : PageLabel m V) : Finset V := pageOutside p.1 p.2

omit [DecidableEq V] in
private theorem omitted_subset_range {m : ℕ} (p : PageLabel m V) :
    omitted p ⊆ univ.map p.1 := map_subset_map.mpr (subset_univ _)

private theorem outside_card {m : ℕ} (hm : 4 ≤ m) (p : PageLabel m V) :
    (outside p).card = m - 4 := by
  change ((univ.map p.1) \ omitted p).card = _
  rw [card_sdiff_of_subset (omitted_subset_range p), card_map, card_univ,
    Fintype.card_fin, show (omitted p).card = 4 from card_cycleEdge hm p.1 p.2]

/-- Once both sets are fixed, encode a label by its ordered list of vertices and its
omitted cyclic position. This upper bound suffices without a permutation formula. -/
private theorem card_fixed_labels_le {m : ℕ} (hm : 4 ≤ m)
    (s t : Finset V) (copies : Finset (PageLabel m V))
    (hs : s.card = 4) (ht : t.card = m - 4)
    (hcopy : ∀ p ∈ copies, omitted p = s ∧ outside p = t) :
    copies.card ≤ m ^ m * m := by
  classical
  let support := s ∪ t
  have hsupport : support.card ≤ m := by
    have h := card_union_le s t
    dsimp [support]
    omega
  let encode (p : ↥copies) : (Fin m → ↥support) × Fin m :=
    (fun j => ⟨p.val.1 j, by
      obtain ⟨hp, hq⟩ := hcopy p.val p.property
      have hU : omitted p.val ∪ outside p.val = univ.map p.val.1 :=
        union_sdiff_of_subset (omitted_subset_range p.val)
      rw [show support = s ∪ t from rfl, ← hp, ← hq, hU]
      exact mem_map.mpr ⟨j, mem_univ j, rfl⟩⟩, p.val.2)
  have hencode : Function.Injective encode := by
    intro p q heq
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro j
      exact congrArg (fun a : (Fin m → ↥support) × Fin m => (a.1 j).val) heq
    · exact congrArg (fun a : (Fin m → ↥support) × Fin m => a.2) heq
  calc
    copies.card = (copies.attach.image encode).card := by
      rw [card_image_of_injective _ hencode, card_attach]
    _ ≤ support.card ^ m * m := by
      simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
        card_le_univ (copies.attach.image encode)
    _ ≤ m ^ m * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsupport _)

/-- Lemma 2.2, with explicit binomial factors. Each pair consists of an embedding
of the cyclically ordered vertices and the index of the omitted window. -/
theorem card_page_labels_le_choose {m : ℕ} (hm : 5 ≤ m) (U A : Finset V)
    (R : Hypergraph V) (hfree : TwoPageFree m R) (copies : Finset ((Fin m ↪ V) × Fin m))
    (hcopies : ∀ p ∈ copies, cyclePage p.1 p.2 ⊆ R ∧ univ.map p.1 ⊆ U ∧
      A ⊆ cycleEdge p.1 p.2) :
    copies.card ≤ U.card.choose (4 - A.card) *
      ((m - 4) * U.card.choose (m - 5) * (m ^ m * m)) := by
  classical
  have hm4 : 4 ≤ m := by omega
  let omissions := copies.image omitted
  have hOmit : ∀ s ∈ omissions, s ⊆ U ∧ A ⊆ s ∧ s.card = 4 := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    have h := hcopies p hp
    exact ⟨(omitted_subset_range p).trans h.2.1, h.2.2, card_cycleEdge hm4 p.1 p.2⟩
  have hOmitCard : omissions.card ≤ U.card.choose (4 - A.card) :=
    (card_sets_containing_le_choose U A omissions 4 (fun s hs => (hOmit s hs).1)
      (fun s hs => (hOmit s hs).2.1) (fun s hs => (hOmit s hs).2.2)).trans
      (Nat.choose_le_choose _ (card_le_card sdiff_subset))
  have hFiber (s : Finset V) (hs : s ∈ omissions) :
      (copies.filter fun p => omitted p = s).card ≤
        (m - 4) * U.card.choose (m - 5) * (m ^ m * m) := by
    let over := copies.filter fun p => omitted p = s
    let outs := over.image outside
    have hOutside : ∀ t ∈ outs, t ⊆ U ∧ t.card = m - 4 := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      have h := hcopies p (mem_filter.mp hp).1
      exact ⟨sdiff_subset.trans h.2.1, outside_card hm4 p⟩
    have hInter : ∀ t ∈ outs, ∀ u ∈ outs, t ≠ u → (t ∩ u).Nonempty := by
      intro t ht u hu _
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
      by_contra hn
      have hd : Disjoint (outside p) (outside q) := disjoint_left.mpr fun v hv hv' =>
        hn ⟨v, mem_inter.mpr ⟨hv, hv'⟩⟩
      have hpo := mem_filter.mp hp
      have hqo := mem_filter.mp hq
      exact hfree p.1 q.1 p.2 q.2 (hpo.2.trans hqo.2.symm) hd
        ⟨(hcopies p hpo.1).1, (hcopies q hqo.1).1⟩
    have hOutCard : outs.card ≤ (m - 4) * U.card.choose (m - 5) := by
      have hpos : 0 < m - 4 := by omega
      simpa only [show m - 4 - 1 = m - 5 by omega] using
        card_intersecting_le U outs (m - 4) hpos
          (fun t ht => (hOutside t ht).1) (fun t ht => (hOutside t ht).2) hInter
    have hlabels : ∀ t ∈ outs, (over.filter fun p => outside p = t).card ≤ m ^ m * m := by
      intro t ht
      apply card_fixed_labels_le hm4 s t _ (hOmit s hs).2.2 (hOutside t ht).2
      intro p hp
      obtain ⟨hp, hq⟩ := mem_filter.mp hp
      exact ⟨(mem_filter.mp hp).2, hq⟩
    exact (card_le_mul_of_fibers_le over outs outside _ (fun p hp => mem_image_of_mem _ hp)
      hlabels).trans (Nat.mul_le_mul_right _ hOutCard)
  exact (card_le_mul_of_fibers_le copies omissions omitted _
    (fun p hp => mem_image_of_mem _ hp) hFiber).trans (Nat.mul_le_mul_right _ hOmitCard)

/-- Lemma 2.2 in the polynomial form used in the stability argument. -/
theorem card_page_labels_le_pow {m : ℕ} (hm : 5 ≤ m) (U A : Finset V)
    (hA : A.card ≤ 4) (R : Hypergraph V) (hfree : TwoPageFree m R)
    (copies : Finset ((Fin m ↪ V) × Fin m))
    (hcopies : ∀ p ∈ copies, cyclePage p.1 p.2 ⊆ R ∧ univ.map p.1 ⊆ U ∧
      A ⊆ cycleEdge p.1 p.2) :
    copies.card ≤ (m - 4) * (m ^ m * m) * U.card ^ (m - A.card - 1) := by
  calc
    copies.card ≤ U.card.choose (4 - A.card) *
      ((m - 4) * U.card.choose (m - 5) * (m ^ m * m)) :=
      card_page_labels_le_choose hm U A R hfree copies hcopies
    _ ≤ U.card ^ (4 - A.card) * ((m - 4) * U.card ^ (m - 5) * (m ^ m * m)) := by
      gcongr <;> apply Nat.choose_le_pow
    _ = (m - 4) * (m ^ m * m) * U.card ^ (m - A.card - 1) := by
      rw [← show (4 - A.card) + (m - 5) = m - A.card - 1 by omega, Nat.pow_add]
      ac_rfl

/-- The labeled bound remains valid when the omitted index is fixed and only the
embeddings are enumerated. -/
theorem card_page_embeddings_le_pow {m : ℕ} [Fintype V] (hm : 5 ≤ m)
    (A : Finset V) (hA : A.card ≤ 4) (R : Hypergraph V) (hfree : TwoPageFree m R) (i : Fin m)
    (copies : Finset (Fin m ↪ V))
    (hcopies : ∀ z ∈ copies, cyclePage z i ⊆ R ∧ A ⊆ cycleEdge z i) :
    copies.card ≤ (m - 4) * (m ^ m * m) * Fintype.card V ^ (m - A.card - 1) := by
  let addIndex : (Fin m ↪ V) ↪ ((Fin m ↪ V) × Fin m) :=
    ⟨fun z => (z, i), fun _ _ h => congrArg Prod.fst h⟩
  have hLabels : ∀ p ∈ copies.map addIndex,
      cyclePage p.1 p.2 ⊆ R ∧ univ.map p.1 ⊆ (univ : Finset V) ∧ A ⊆ cycleEdge p.1 p.2 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hp
    exact ⟨(hcopies z hz).1, subset_univ _, (hcopies z hz).2⟩
  simpa only [card_map, card_univ] using
    card_page_labels_le_pow hm (univ : Finset V) A hA R hfree (copies.map addIndex) hLabels

/-- The complete enumeration of labeled pages whose omitted edge contains A. -/
noncomputable def labeledPages [Fintype V] (m : ℕ) (A : Finset V)
    (R : Hypergraph V) : Finset ((Fin m ↪ V) × Fin m) := by
  classical
  exact univ.filter fun p => cyclePage p.1 p.2 ⊆ R ∧ A ⊆ cycleEdge p.1 p.2

theorem card_labeledPages_le_pow {m : ℕ} [Fintype V] (hm : 5 ≤ m)
    (A : Finset V) (hA : A.card ≤ 4) (R : Hypergraph V) (hfree : TwoPageFree m R) :
    (labeledPages m A R).card ≤ (m - 4) * (m ^ m * m) * Fintype.card V ^ (m - A.card - 1) := by
  classical
  have hLabels : ∀ p ∈ labeledPages m A R,
      cyclePage p.1 p.2 ⊆ R ∧ univ.map p.1 ⊆ (univ : Finset V) ∧ A ⊆ cycleEdge p.1 p.2 := by
    intro p hp
    obtain ⟨hPage, hA⟩ := (mem_filter.mp hp).2
    exact ⟨hPage, subset_univ _, hA⟩
  simpa only [card_univ] using
    card_page_labels_le_pow hm (univ : Finset V) A hA R hfree (labeledPages m A R) hLabels

end AntiRamsey
