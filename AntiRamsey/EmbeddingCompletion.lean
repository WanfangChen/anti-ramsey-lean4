import AntiRamsey.LinkStability
import Mathlib.Logic.Function.Basic

namespace AntiRamsey

open Finset

variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]

/-- The allowed embeddings extending a partially prescribed assignment. -/
noncomputable def extendingEmbeddings (allowed : I → Finset V)
    (fixed : Finset I) (base : I → V) : Finset (I ↪ V) := by
  classical
  exact univ.filter fun z => (∀ i, z i ∈ allowed i) ∧ (∀ i ∈ fixed, z i = base i)

@[simp] theorem mem_extendingEmbeddings {allowed : I → Finset V}
    {fixed : Finset I} {base : I → V} {z : I ↪ V} :
    z ∈ extendingEmbeddings allowed fixed base ↔
      (∀ i, z i ∈ allowed i) ∧ (∀ i ∈ fixed, z i = base i) := by
  classical
  simp [extendingEmbeddings]

/-- A greedy lower bound on the number of injective assignments. The quantity
`choices` is a uniform lower bound on the number of available vertices after
excluding every vertex already used by an earlier slot. -/
theorem pow_le_card_extendingEmbeddings (allowed : I → Finset V) (choices : ℕ)
    (large : ∀ i, choices + Fintype.card I ≤ (allowed i).card)
    (fixed : Finset I) (base : I → V)
    (fixedInj : Set.InjOn base (↑fixed : Set I))
    (fixedAllowed : ∀ i ∈ fixed, base i ∈ allowed i) :
    choices ^ (Fintype.card I - fixed.card) ≤ (extendingEmbeddings allowed fixed base).card := by
  classical
  have go : ∀ (q : ℕ) (S : Finset I) (f : I → V),
      Fintype.card I - S.card = q → Set.InjOn f (↑S : Set I) →
      (∀ i ∈ S, f i ∈ allowed i) → choices^q ≤ (extendingEmbeddings allowed S f).card := by
    intro q
    induction q with
    | zero =>
        intro S f hq hinj hall
        have hS : S = univ := Finset.eq_of_subset_of_card_le (subset_univ _)
          (by simp only [card_univ]; omega)
        subst S
        let z : I ↪ V := ⟨f, fun i j h => hinj (by simp) (by simp) h⟩
        have hz : z ∈ extendingEmbeddings allowed univ f :=
          mem_extendingEmbeddings.mpr ⟨fun i => hall i (mem_univ _), fun _ _ => rfl⟩
        simpa using Finset.card_pos.mpr ⟨z, hz⟩
    | succ q ih =>
        intro S f hq hinj hall
        have hS : S ≠ univ := by
          intro he
          rw [he, card_univ] at hq
          omega
        have someFree : ∃ i : I, i ∉ S := by
          by_contra h
          apply hS
          ext i
          simp only [mem_univ, iff_true]
          by_contra hi
          exact h ⟨i, hi⟩
        obtain ⟨i, hi⟩ := someFree
        let options := allowed i \ S.image f
        let fibers (x : V) := extendingEmbeddings allowed (insert i S) (Function.update f i x)
        have numOptions : choices ≤ options.card := by
          have hinter : (allowed i ∩ S.image f).card ≤ Fintype.card I :=
            (card_le_card inter_subset_right).trans (card_image_le.trans (card_le_univ _))
          have hoff := card_sdiff_add_card_inter (allowed i) (S.image f)
          have hl := large i
          change choices ≤ (allowed i \ S.image f).card
          omega
        have oneFiber (x : V) (hx : x ∈ options) : choices^q ≤ (fibers x).card := by
          have ⟨ha, hfresh⟩ := mem_sdiff.mp hx
          refine ih (insert i S) (Function.update f i x) ?_ ?_ ?_
          · rw [card_insert_of_notMem hi]; omega
          · intro j hj l hl h
            change j ∈ insert i S at hj
            change l ∈ insert i S at hl
            by_cases hji : j = i <;> by_cases hli : l = i
            · exact hji.trans hli.symm
            · subst j
              rw [Function.update_self, Function.update_of_ne hli] at h
              exact (hfresh (mem_image.mpr ⟨l, (mem_insert.mp hl).resolve_left hli, h.symm⟩)).elim
            · subst l
              rw [Function.update_of_ne hji, Function.update_self] at h
              exact (hfresh (mem_image.mpr ⟨j, (mem_insert.mp hj).resolve_left hji, h⟩)).elim
            · rw [Function.update_of_ne hji, Function.update_of_ne hli] at h
              exact hinj ((mem_insert.mp hj).resolve_left hji) ((mem_insert.mp hl).resolve_left hli) h
          · intro j hj
            by_cases he : j = i
            · subst j; simpa using ha
            · rw [Function.update_of_ne he]
              exact hall _ ((mem_insert.mp hj).resolve_left he)
        have hdis : (↑options : Set V).PairwiseDisjoint fibers := by
          intro x _ y _ hne
          apply Finset.disjoint_left.mpr
          intro z hx hy
          have hx' : z i = x := by
            simpa using (mem_extendingEmbeddings.mp hx).2 i (mem_insert_self _ _)
          have hy' : z i = y := by
            simpa using (mem_extendingEmbeddings.mp hy).2 i (mem_insert_self _ _)
          exact hne (hx'.symm.trans hy')
        have hsub : options.biUnion fibers ⊆ extendingEmbeddings allowed S f := by
          intro z hz
          obtain ⟨x, _, hz⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨hzal, hzext⟩ := mem_extendingEmbeddings.mp hz
          refine mem_extendingEmbeddings.mpr ⟨hzal, fun j hj => ?_⟩
          have hji : j ≠ i := fun he => hi (he ▸ hj)
          simpa only [Function.update_of_ne hji] using hzext j (mem_insert_of_mem hj)
        calc
          choices^(q+1) = choices * choices^q := by rw [pow_succ']
          _ ≤ options.card * choices^q := Nat.mul_le_mul_right _ numOptions
          _ = ∑ _ ∈ options, choices^q := by simp
          _ ≤ ∑ x ∈ options, (fibers x).card := Finset.sum_le_sum oneFiber
          _ = (options.biUnion fibers).card := (Finset.card_biUnion hdis).symm
          _ ≤ _ := card_le_card hsub
  exact go _ fixed base rfl fixedInj fixedAllowed

/-- The upper bound when a fixed set of vertices must occur somewhere in a
labeled embedding. The order of those vertices is not prescribed. -/
theorem card_embeddings_containing_le {m : ℕ} (hm : 0 < m) (S : Finset V)
    (copies : Finset (Fin m ↪ V)) (hS : ∀ f ∈ copies, S ⊆ univ.map f) :
    copies.card ≤ (m^(S.card+1)) * Fintype.card V^(m - S.card) := by
  classical
  let f : (Fin m ↪ V) ↪ (Fin m ↪ V) × Fin m := ⟨fun z => (z, ⟨0, hm⟩),
    fun _ _ h => congrArg Prod.fst h⟩
  have h := card_labels_containing_fixed_vertices_le m S (copies.map f) (by
    intro l hl
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hl
    exact hS z hz)
  simpa only [Finset.card_map, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

end AntiRamsey
