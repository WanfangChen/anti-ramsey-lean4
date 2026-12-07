import AntiRamsey.GlobalStability

/-! Rotating a tight cycle changes the index of its omitted window. -/

namespace AntiRamsey

open Finset

namespace PageRotation

private def rotate {m : ℕ} (offset : ℕ) : Fin m ↪ Fin m where
  toFun i := cyclicIndex i offset
  inj' := by
    intro a b hab
    have hmod : a.val + offset ≡ b.val + offset [MOD m] := congrArg Fin.val hab
    exact Fin.ext ((Nat.ModEq.add_right_cancel' offset hmod).eq_of_lt_of_lt a.isLt b.isLt)

private theorem cycleEdge_rotate {m : ℕ} (offset : ℕ) (i : Fin m) :
    cycleEdge (rotate offset) i =
      cycleEdge (Function.Embedding.refl _) (rotate offset i) := by
  have hshift (d : ℕ) : rotate offset (cyclicIndex i d) = cyclicIndex (rotate offset i) d := by
    change cyclicIndex (cyclicIndex i d) offset = cyclicIndex (cyclicIndex i offset) d
    rw [cyclicIndex_add, cyclicIndex_add, Nat.add_comm d offset]
  ext x
  simp only [cycleEdge, map_refl, mem_map, mem_windowVertices]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, h⟩
    exact ⟨d, hd, (hshift d).symm.trans h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨cyclicIndex i d, ⟨d, hd, rfl⟩, (hshift d).trans h⟩

private theorem cycleEdges_rotate {m : ℕ} (offset : ℕ) :
    cycleEdges (rotate offset : Fin m ↪ Fin m) = tightCycle m := by
  have hsurj := Finite.surjective_of_injective (rotate (m := m) offset).injective
  ext e
  simp only [cycleEdges, tightCycle, mem_image, mem_univ, true_and, cycleEdge_rotate]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨rotate offset i, hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hsurj i
    exact ⟨j, hj.symm ▸ hi⟩

/-- Any choices of omitted window give isomorphic deleted cycles. -/
theorem copy_tightCycleMinus_eq {m : ℕ} (i j : Fin m) :
    ∃ rot : Fin m ↪ Fin m, copyEdges rot (tightCycleMinus m i) = tightCycleMinus m j := by
  let offset := j.val + m - i.val
  have hij : rotate offset i = j := by
    have hsum : i.val + offset = j.val + m := by
      dsimp [offset]
      have := i.isLt
      omega
    apply Fin.ext
    change (i.val + offset) % m = j.val
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  refine ⟨rotate offset, ?_⟩
  rw [copyEdges_tightCycleMinus, cyclePage, cycleEdges_rotate, cycleEdge_rotate, hij]
  rfl

/-- Both embeddings between the zero-window page and an arbitrary page, as equalities on edges. -/
theorem embed_zero_and_index {m : ℕ} (hm : 5 ≤ m) (i : Fin m) :
    (∃ rot : Fin m ↪ Fin m,
      copyEdges rot (tightCycleMinus m ⟨0, by omega⟩) = tightCycleMinus m i) ∧
    (∃ rot : Fin m ↪ Fin m,
      copyEdges rot (tightCycleMinus m i) = tightCycleMinus m ⟨0, by omega⟩) :=
  ⟨copy_tightCycleMinus_eq _ _, copy_tightCycleMinus_eq _ _⟩

private theorem copyEdges_rotate_comp {m : ℕ} {V : Type*} (rot : Fin m ↪ Fin m)
    (f : Fin m ↪ V) (F : Hypergraph (Fin m)) :
    copyEdges (rot.trans f) F = copyEdges f (copyEdges rot F) := by
  ext e
  simp only [copyEdges, mem_map]
  constructor
  · rintro ⟨source, hs, rfl⟩
    exact ⟨source.map rot, ⟨source, hs, rfl⟩, by
      change (source.map rot).map f = source.map (rot.trans f)
      rw [map_map]⟩
  · rintro ⟨_, ⟨source, hs, rfl⟩, rfl⟩
    exact ⟨source, hs, by
      change source.map (rot.trans f) = (source.map rot).map f
      rw [map_map]⟩

/-- Freeness from a deleted cycle is independent of its omitted index. -/
theorem free_tightCycleMinus_iff {m : ℕ} {V : Type*} (i j : Fin m) (R : Hypergraph V) :
    Free (tightCycleMinus m i) R ↔ Free (tightCycleMinus m j) R := by
  have transfer (a b : Fin m) (hfree : Free (tightCycleMinus m a) R) :
      Free (tightCycleMinus m b) R := by
    rintro ⟨f, hf⟩
    obtain ⟨rot, hrot⟩ := copy_tightCycleMinus_eq a b
    apply hfree
    refine ⟨rot.trans f, ?_⟩
    rwa [copyEdges_rotate_comp, hrot]
  exact ⟨transfer i j, transfer j i⟩

/-- Forbidding one page excludes a two-page obstruction. -/
theorem twoPageFree_of_free_tightCycleMinus {m : ℕ} {V : Type*} [DecidableEq V]
    {i : Fin m} {R : Hypergraph V} (hfree : Free (tightCycleMinus m i) R) :
    TwoPageFree m R := by
  intro z₁ _ i₁ _ _ _ hpages
  apply (free_tightCycleMinus_iff i i₁ R).mp hfree
  refine ⟨z₁, ?_⟩
  simpa only [copyEdges_tightCycleMinus] using hpages.1

end PageRotation

end AntiRamsey
