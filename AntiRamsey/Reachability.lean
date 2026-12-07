import AntiRamsey.Propagation
import AntiRamsey.ReplacementCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterating the one-vertex replacement lemma along four coordinates. -/

namespace AntiRamsey

open Finset
open scoped BigOperators

variable {n : ℕ}

private abbrev Tuple (n : ℕ) := Fin 4 → Fin n

private def tupleEdge (u : Tuple n) : Finset (Fin n) := univ.image u

private theorem mem_tupleEdge {u : Tuple n} {v : Fin n} :
    v ∈ tupleEdge u ↔ ∃ j, u j = v := by
  simp [tupleEdge]

private theorem tupleEdge_eq (u : Tuple n) : tupleEdge u = {u 0, u 1, u 2, u 3} := by
  ext v
  rw [mem_tupleEdge]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private theorem injective_of_edge_card {u : Tuple n} (h : (tupleEdge u).card = 4) :
    Function.Injective u := by
  have hcard : (univ.image u).card = (univ : Finset (Fin 4)).card := by
    simpa [tupleEdge] using h
  simpa only [coe_univ, Set.injOn_univ] using card_image_iff.mp hcard

private def bit (X : Finset (Fin n)) (v : Fin n) : ℕ := if v ∈ X then 1 else 0

private theorem partSize_tupleEdge (X : Finset (Fin n)) (u : Tuple n)
    (h : (tupleEdge u).card = 4) :
    partSize X (tupleEdge u) = bit X (u 0) + bit X (u 1) + bit X (u 2) + bit X (u 3) := by
  rw [partSize, ← filter_mem_eq_inter, tupleEdge, filter_image,
    card_image_of_injective _ (injective_of_edge_card h), card_filter]
  exact Fin.sum_univ_four (fun i => bit X (u i))

/-- Coordinates 0,1,2,3 denote d,a,b,c. In the split case, 0 and 3
are in one part, and 1 and 2 in the other part. -/
private def PartPattern (X : Finset (Fin n)) (u : Tuple n) : Prop :=
  ((u 0 ∈ X ↔ u 1 ∈ X) ∧ (u 0 ∈ X ↔ u 2 ∈ X) ∧ (u 0 ∈ X ↔ u 3 ∈ X)) ∨
  ((u 0 ∈ X ↔ u 3 ∈ X) ∧ (u 1 ∈ X ↔ u 2 ∈ X) ∧ (u 0 ∈ X ↔ u 1 ∉ X))

private theorem pattern_congr {X : Finset (Fin n)} {u v : Tuple n}
    (parts : ∀ i, v i ∈ X ↔ u i ∈ X) (p : PartPattern X u) : PartPattern X v := by
  simpa only [PartPattern, parts] using p

private theorem start_order (X e t : Finset (Fin n)) (he : e.card = 4) (ht : t.card = 3)
    (hs : t ⊆ e) (even : partSize X e % 2 = 0) :
    ∃ u : Tuple n, tupleEdge u = e ∧ {u 2, u 3, u 0} = t ∧ PartPattern X u := by
  have cDiff : (e \ t).card = 1 := by rw [card_sdiff_of_subset hs, he, ht]
  obtain ⟨a, ha⟩ := card_eq_one.mp cDiff
  obtain ⟨u, v, w, _, _, _, htrip⟩ := card_eq_three.mp ht
  have hwhole : {a} ∪ {u,v,w} = e := by
    rw [← htrip, ← ha, sdiff_union_of_subset hs]
  let p0 : Tuple n := ![w,a,u,v]
  let p1 : Tuple n := ![w,a,v,u]
  let p2 : Tuple n := ![v,a,w,u]
  have edge0 : tupleEdge p0 = e := by
    rw [tupleEdge_eq, ← hwhole]
    change ({w,a,u,v} : Finset (Fin n)) = _
    ext x
    simp
    tauto
  have edge1 : tupleEdge p1 = e := by
    rw [tupleEdge_eq, ← hwhole]
    change ({w,a,v,u} : Finset (Fin n)) = _
    ext x
    simp
    tauto
  have edge2 : tupleEdge p2 = e := by
    rw [tupleEdge_eq, ← hwhole]
    change ({v,a,w,u} : Finset (Fin n)) = _
    ext x
    simp
    tauto
  have count := partSize_tupleEdge X p0 (by rwa [edge0])
  rw [edge0] at count
  change partSize X e = bit X w + bit X a + bit X u + bit X v at count
  have shape : PartPattern X p0 ∨ PartPattern X p1 ∨ PartPattern X p2 := by
    by_cases ha : a ∈ X <;> by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;>
      by_cases hw : w ∈ X <;>
      simp [PartPattern, p0, p1, p2, bit, ha, hu, hv, hw] at count ⊢ <;> omega
  rcases shape with p | p | p
  · refine ⟨p0, edge0, ?_, p⟩
    rw [htrip]
    rfl
  · refine ⟨p1, edge1, ?_, p⟩
    rw [htrip]
    change ({v,u,w} : Finset (Fin n)) = _
    ext x
    simp
    tauto
  · refine ⟨p2, edge2, ?_, p⟩
    rw [htrip]
    change ({w,u,v} : Finset (Fin n)) = _
    ext x
    simp
    tauto

private theorem matching_terminal_order (X : Finset (Fin n)) (u : Tuple n)
    (T : Finset (Fin n)) (hcard : T.card = (tupleEdge u).card)
    (hparts : partSize X T = partSize X (tupleEdge u)) :
    ∃ v : Tuple n, tupleEdge v = T ∧ ∀ i, v i ∈ X ↔ u i ∈ X := by
  classical
  let E := tupleEdge u
  let pos : (E ∩ X : Finset (Fin n)) ≃ (T ∩ X : Finset (Fin n)) :=
    Finset.equivOfCardEq hparts.symm
  have negCard : (E \ X).card = (T \ X).card := by
    have plusE := card_sdiff_add_card_eq_card (s := E ∩ X) inter_subset_left
    have plusT := card_sdiff_add_card_eq_card (s := T ∩ X) inter_subset_left
    have diff (A : Finset (Fin n)) : A \ (A ∩ X) = A \ X := by ext a; simp
    rw [diff] at plusE plusT
    change (T ∩ X).card = (E ∩ X).card at hparts
    change T.card = E.card at hcard
    omega
  let neg : (E \ X : Finset (Fin n)) ≃ (T \ X : Finset (Fin n)) :=
    Finset.equivOfCardEq negCard
  have inE (i : Fin 4) : u i ∈ E := mem_tupleEdge.mpr ⟨i,rfl⟩
  let v (i : Fin 4) : Fin n :=
    if h : u i ∈ X then (pos ⟨u i, mem_inter.mpr ⟨inE i,h⟩⟩).val
    else (neg ⟨u i, mem_sdiff.mpr ⟨inE i,h⟩⟩).val
  refine ⟨v, ?_, ?_⟩
  · ext y
    rw [mem_tupleEdge]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : u i ∈ X
      · simpa only [v, dif_pos h] using
          (mem_inter.mp (pos ⟨u i, mem_inter.mpr ⟨inE i,h⟩⟩).property).1
      · simpa only [v, dif_neg h] using
          (mem_sdiff.mp (neg ⟨u i, mem_sdiff.mpr ⟨inE i,h⟩⟩).property).1
    · intro hy
      by_cases h : y ∈ X
      · let y' : (T ∩ X : Finset (Fin n)) := ⟨y, mem_inter.mpr ⟨hy,h⟩⟩
        let x := pos.symm y'
        obtain ⟨i, hi⟩ := mem_tupleEdge.mp (mem_inter.mp x.property).1
        have hiX : u i ∈ X := hi ▸ (mem_inter.mp x.property).2
        refine ⟨i, ?_⟩
        have input : (⟨u i, mem_inter.mpr ⟨inE i,hiX⟩⟩ : (E ∩ X : Finset (Fin n))) = x :=
          Subtype.ext hi
        simp [v, hiX, input, x, y']
      · let y' : (T \ X : Finset (Fin n)) := ⟨y, mem_sdiff.mpr ⟨hy,h⟩⟩
        let x := neg.symm y'
        obtain ⟨i, hi⟩ := mem_tupleEdge.mp (mem_sdiff.mp x.property).1
        have hiX : u i ∉ X := fun H => (mem_sdiff.mp x.property).2 (hi ▸ H)
        refine ⟨i, ?_⟩
        have input : (⟨u i, mem_sdiff.mpr ⟨inE i,hiX⟩⟩ : (E \ X : Finset (Fin n))) = x :=
          Subtype.ext hi
        simp [v, hiX, input, x, y']
  · intro i
    by_cases h : u i ∈ X
    · simp only [v, dif_pos h, iff_true_right, h]
      exact (mem_inter.mp (pos ⟨u i, mem_inter.mpr ⟨inE i,h⟩⟩).property).2
    · simp only [v, dif_neg h]
      have hv := (mem_sdiff.mp (neg ⟨u i, mem_sdiff.mpr ⟨inE i,h⟩⟩).property).2
      exact ⟨fun h' => (hv h').elim, fun h' => (h h').elim⟩

private def stage (start target : Tuple n) (i : ℕ) (j : Fin 4) : Fin n :=
  if j.val < i then target j else start j

private theorem stage_current (start target : Tuple n) (i : Fin 4) :
    stage start target i.val i = start i := by simp [stage]

private theorem stage_next (start target : Tuple n) (i : Fin 4) :
    stage start target (i.val + 1) i = target i := by simp [stage]

private theorem stage_off (start target : Tuple n) (i j : Fin 4) (hne : j ≠ i) :
    stage start target (i.val + 1) j = stage start target i.val j := by
  have hv : j.val ≠ i.val := fun h => hne (Fin.ext h)
  by_cases h : j.val < i.val
  · simp [stage, h, show j.val < i.val + 1 by omega]
  · simp [stage, h, show ¬j.val < i.val + 1 by omega]

private theorem stage_edge_next (start target : Tuple n) (i : Fin 4)
    (hcard : (tupleEdge (stage start target i.val)).card = 4) :
    tupleEdge (stage start target (i.val + 1)) =
      insert (target i) ((tupleEdge (stage start target i.val)).erase (start i)) := by
  ext x
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := mem_tupleEdge.mp h
    by_cases hj : j = i
    · subst j
      rw [stage_next]
      exact mem_insert_self _ _
    · rw [stage_off _ _ _ _ hj]
      apply mem_insert_of_mem
      refine mem_erase.mpr ⟨?_, mem_tupleEdge.mpr ⟨j, rfl⟩⟩
      rw [← stage_current start target i]
      exact fun equal => hj (injective_of_edge_card hcard equal)
  · intro hx
    rcases mem_insert.mp hx with hx | hx
    · exact mem_tupleEdge.mpr ⟨i, (stage_next start target i).trans hx.symm⟩
    · obtain ⟨hn, hx⟩ := mem_erase.mp hx
      obtain ⟨j, hj⟩ := mem_tupleEdge.mp hx
      have hij : j ≠ i := by
        intro heq
        subst j
        exact hn (hj.symm.trans (stage_current start target i))
      exact mem_tupleEdge.mpr ⟨j, (stage_off _ _ _ _ hij).trans hj⟩

private def aIndex : Fin 4 → Fin 4 := ![1,3,3,1]
private def bIndex : Fin 4 → Fin 4 := ![2,0,0,2]
private def cIndex : Fin 4 → Fin 4 := ![3,2,1,0]

private def markedTriple (u : Tuple n) (i : Fin 4) : Finset (Fin n) :=
  {u (bIndex i), u (cIndex i), u i}

private theorem orderEdge_eq (u : Tuple n) (i : Fin 4) :
    ({u (aIndex i), u (bIndex i), u (cIndex i), u i} : Finset (Fin n)) = tupleEdge u := by
  rw [tupleEdge_eq]
  fin_cases i
  · change ({u 1,u 2,u 3,u 0} : Finset (Fin n)) = _
    ext v
    simp only [mem_insert, mem_singleton]
    tauto
  · change ({u 3,u 0,u 2,u 1} : Finset (Fin n)) = _
    ext v
    simp only [mem_insert, mem_singleton]
    tauto
  · change ({u 3,u 0,u 1,u 2} : Finset (Fin n)) = _
    ext v
    simp only [mem_insert, mem_singleton]
    tauto
  · change ({u 1,u 2,u 0,u 3} : Finset (Fin n)) = _
    ext v
    simp only [mem_insert, mem_singleton]
    tauto

private theorem admissible_from_pattern (X : Finset (Fin n)) (M : Hypergraph (Fin n))
    (u : Tuple n) (i : Fin 4) (T : ℝ) (card : (tupleEdge u).card = 4)
    (mark : (degree M (markedTriple u i) : ℝ) ≤ T) (shape : PartPattern X u) :
    AdmissibleOrder X M (u (aIndex i)) (u (bIndex i)) (u (cIndex i)) (u i) T := by
  unfold AdmissibleOrder
  dsimp only
  rw [orderEdge_eq]
  refine ⟨card, mark, ?_⟩
  have hsize := partSize_tupleEdge X u card
  fin_cases i <;> dsimp [aIndex,bIndex,cIndex] <;>
    by_cases h0 : u 0 ∈ X <;> by_cases h1 : u 1 ∈ X <;>
    by_cases h2 : u 2 ∈ X <;> by_cases h3 : u 3 ∈ X <;>
    simp [PartPattern, bit, h0,h1,h2,h3] at shape hsize ⊢ <;> omega

private theorem coordinate_pair (u : Tuple n) (hcard : (tupleEdge u).card = 4)
    (i j : Fin 4) (hne : i ≠ j) :
    ({u i, u j} : Finset (Fin n)) ⊆ tupleEdge u ∧ ({u i, u j} : Finset (Fin n)).card = 2 := by
  constructor
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_tupleEdge.mpr ⟨i,rfl⟩
    · exact mem_tupleEdge.mpr ⟨j,rfl⟩
  · have h := fun equal => hne (injective_of_edge_card hcard equal)
    rw [card_insert_of_notMem (by simpa using h), card_singleton]

private theorem next_triple (start target : Tuple n) (i j : Fin 4) (next : j.val = i.val + 1)
    (hc : (tupleEdge (stage start target i.val)).card = 4) :
    ∃ p : Finset (Fin n), p ⊆ tupleEdge (stage start target i.val) ∧ p.card = 2 ∧
      markedTriple (stage start target j.val) j = insert (target i) p := by
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ (_ = _)) next)
  · obtain ⟨hp, hcard⟩ := coordinate_pair _ hc 2 1 (by decide)
    exact ⟨_, hp, hcard, rfl⟩
  · obtain ⟨hp, hcard⟩ := coordinate_pair _ hc 0 2 (by decide)
    refine ⟨_, hp, hcard, ?_⟩
    change ({target 0,target 1,start 2} : Finset (Fin n)) = {target 1,target 0,start 2}
    rw [insert_comm]
  · obtain ⟨hp, hcard⟩ := coordinate_pair _ hc 0 3 (by decide)
    exact ⟨_, hp, hcard, rfl⟩

private theorem reconstruct_stage (start target : Tuple n) (i : Fin 4) :
    stage start (Fin.insertNth i (start i) (target ∘ i.succAbove)) i.val =
      stage start target i.val := by
  funext j
  by_cases h : j.val < i.val
  · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq
      (show j ≠ i by intro hn; rw [hn] at h; omega)
    simp [stage,h]
  · simp [stage,h]

private noncomputable def stageFailures (X : Finset (Fin n)) (M : Hypergraph (Fin n))
    (χ : Coloring (Fin n) ℕ) (start : Tuple n) (P T : ℝ) (i : Fin 4)
    (p : Fin 3 → Fin n) : Finset (Fin n) := by
  classical
  let u := stage start (Fin.insertNth i (start i) p) i.val
  exact if AdmissibleOrder X M (u (aIndex i)) (u (bIndex i)) (u (cIndex i)) (u i) T ∧
    smallPairs M (tupleEdge u) P
  then failedReplacements X χ M (tupleEdge u) (u i) P T else ∅

private theorem terminal_color (X : Finset (Fin n)) (M : Hypergraph (Fin n))
    (χ : Coloring (Fin n) ℕ) (P T : ℝ) (start target : Tuple n)
    (card : (tupleEdge start).card = 4) (pair : smallPairs M (tupleEdge start) P)
    (triple : (degree M {start 2, start 3, start 0} : ℝ) ≤ T)
    (pattern : PartPattern X start) (parts : ∀ i, target i ∈ X ↔ start i ∈ X)
    (passes : ∀ i, target i ∉ stageFailures X M χ start P T i (target ∘ i.succAbove)) :
    χ (tupleEdge target) = χ (tupleEdge start) := by
  classical
  have currentParts (j : ℕ) (i : Fin 4) : stage start target j i ∈ X ↔ start i ∈ X := by
    by_cases h : i.val < j <;> simp [stage,h,parts]
  have valid (j : ℕ) (hj : j ≤ 4) :
      let u := stage start target j
      (tupleEdge u).card = 4 ∧ smallPairs M (tupleEdge u) P ∧
      χ (tupleEdge u) = χ (tupleEdge start) ∧
      ∀ i : Fin 4, i.val = j → (degree M (markedTriple u i) : ℝ) ≤ T := by
    induction j with
    | zero =>
      have hzero : stage start target 0 = start := by funext i; simp [stage]
      dsimp only
      rw [hzero]
      refine ⟨card,pair,rfl,?_⟩
      intro i hi
      have hi' : i = 0 := Fin.ext hi
      subst i
      exact triple
    | succ j ih =>
      let i : Fin 4 := ⟨j, by omega⟩
      let u := stage start target j
      obtain ⟨hcard,hpair,hcol,htriple⟩ := ih (by omega)
      have admissible := admissible_from_pattern X M u i T hcard (htriple i rfl)
        (pattern_congr (currentParts j) pattern)
      have notFailed := passes i
      unfold stageFailures at notFailed
      dsimp only at notFailed
      rw [reconstruct_stage start target i] at notFailed
      change target i ∉ (if _ then failedReplacements X χ M (tupleEdge u) (u i) P T else ∅) at notFailed
      rw [if_pos ⟨admissible,hpair⟩] at notFailed
      have same : target i ∈ X ↔ u i ∈ X := (parts i).trans (currentParts j i).symm
      have hsuccess : ¬ NotSuccessful χ M (tupleEdge u) (u i) (target i) P T := by
        intro h
        apply notFailed
        exact mem_filter.mpr ⟨mem_univ _,same,h⟩
      obtain ⟨fresh,hpair',newTriples,hcol'⟩ := Classical.not_not.mp hsuccess
      have hc : u i = start i := stage_current start target i
      have nextEdge : tupleEdge (stage start target (j + 1)) =
          insert (target i) ((tupleEdge u).erase (u i)) := by
        rw [hc]
        exact stage_edge_next start target i hcard
      change (tupleEdge (stage start target (j+1))).card = 4 ∧
        smallPairs M (tupleEdge (stage start target (j+1))) P ∧
        χ (tupleEdge (stage start target (j+1))) = χ (tupleEdge start) ∧ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [nextEdge, card_insert_of_notMem (by
            intro hh
            exact fresh (mem_erase.mp hh).2),
          card_erase_of_mem (mem_tupleEdge.mpr ⟨i,rfl⟩), hcard]
      · rw [nextEdge]
        exact hpair'
      · rw [nextEdge]
        exact hcol'.trans hcol
      · intro newi hnew
        obtain ⟨p,hsub,hpc,hp⟩ := next_triple start target i newi hnew hcard
        rw [← hnew, hp]
        exact newTriples p hsub hpc
  have hend : stage start target 4 = target := by
    funext i
    simp [stage,i.isLt]
  have h := (valid 4 le_rfl).2.2.1
  rw [hend] at h
  exact h

private theorem exception_bound_of_stage_bound (X : Finset (Fin n))
    (M : Hypergraph (Fin n)) (χ : Coloring (Fin n) ℕ) (P T L : ℝ) (hL : 0 ≤ L)
    (oneStep : ∀ a b c d : Fin n,
      AdmissibleOrder X M a b c d T → smallPairs M {a,b,c,d} P →
      ((failedReplacements X χ M {a,b,c,d} d P T).card : ℝ) ≤ L)
    (e : Finset (Fin n)) (he : e.card = 4) (even : partSize X e % 2 = 0)
    (pairs : smallPairs M e P)
    (triple : ∃ τ : Finset (Fin n), τ ⊆ e ∧ τ.card = 3 ∧ (degree M τ : ℝ) ≤ T) :
    ((exceptions χ (evenPartClass X (partSize X e)) (χ e)).card : ℝ) ≤
      4 * (n : ℝ)^3 * L := by
  classical
  obtain ⟨τ, hsub, hcτ, hτ⟩ := triple
  obtain ⟨start, hedge, hmark, hpattern⟩ := start_order X e τ he hcτ hsub even
  let failures := stageFailures X M χ start P T
  have fb (i : Fin 4) (p : Fin 3 → Fin n) : ((failures i p).card : ℝ) ≤ L := by
    unfold failures stageFailures
    dsimp only
    let u := stage start (Fin.insertNth i (start i) p) i.val
    change (((if _ then failedReplacements X χ M (tupleEdge u) (u i) P T else ∅) :
      Finset (Fin n)).card : ℝ) ≤ L
    split_ifs with h
    · rw [← orderEdge_eq u i]
      exact oneStep _ _ _ _ h.1 (by simpa only [orderEdge_eq] using h.2)
    · simpa
  let B := ⌊L⌋₊
  have bound (i : Fin 4) (p : Fin 3 → Fin n) : (failures i p).card ≤ B :=
    (Nat.le_floor_iff hL).2 (fb i p)
  let badTuples : Finset (Tuple n) :=
    univ.filter fun u => ∃ i : Fin 4, u i ∈ failures i (u ∘ i.succAbove)
  have cover : exceptions χ (evenPartClass X (partSize X e)) (χ e) ⊆ badTuples.image tupleEdge := by
    intro f h
    simp only [exceptions, mem_filter, evenPartClass, mem_completeEdges] at h
    obtain ⟨⟨hf,hpart,_⟩,hne⟩ := h
    obtain ⟨target, htarget, same⟩ := matching_terminal_order X start f (by rw [hedge,hf,he])
      (by rw [hedge,hpart])
    refine mem_image.mpr ⟨target, mem_filter.mpr ⟨mem_univ _,?_⟩, htarget⟩
    by_contra survived
    have passes (i : Fin 4) : target i ∉
        stageFailures X M χ start P T i (target ∘ i.succAbove) :=
      fun hi => survived ⟨i,hi⟩
    apply hne
    have color := terminal_color X M χ P T start target (by rwa [hedge]) (by rwa [hedge])
      (by rwa [hmark]) hpattern same passes
    simpa only [hedge,htarget] using color
  have count : badTuples.card ≤ 4 * n^3 * B := by
    simpa only [Fintype.card_fin] using card_failed_four_replacements_le failures B bound
  have combined : (exceptions χ (evenPartClass X (partSize X e)) (χ e)).card ≤ 4 * n^3 * B :=
    (card_le_card cover).trans (card_image_le.trans count)
  calc
    _ ≤ 4 * (n : ℝ)^3 * (B : ℝ) := by exact_mod_cast combined
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hL) (by positivity)

/-- Lemma 3.2 follows from the quantitative one-step bound of Lemma 3.1. -/
theorem reachability_of_successor (k : ℕ) (hs : SuccessorBound k) : ReachabilityBound k := by
  obtain ⟨K,hK,hs⟩ := hs
  refine ⟨4*K, by positivity, ?_⟩
  obtain ⟨α,hα,hs⟩ := hs
  refine ⟨α,hα,?_⟩
  intro ρ₁ hρ₁
  obtain ⟨β,hβ,hs⟩ := hs ρ₁ hρ₁
  refine ⟨β,hβ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨γ,hγ,hs⟩ := hs ρ₀ hρ₀
  refine ⟨γ,hγ,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hs ε hε
  refine ⟨N,?_⟩
  intro n hn χ R X noRainbow represents missing e he outside good
  let M := oddTemplate X \ R
  let P := ρ₀ * (n : ℝ)^2
  let T := ρ₁ * (n : ℝ)
  let eta := ρ₀/ρ₁ + ε/ρ₀ + 1/(n : ℝ)
  have hρ₁pos := hρ₁.1
  have hρ₀pos := hρ₀.1
  have hεpos := hε.1
  have nonneg : 0 ≤ K * eta * n := by
    dsimp [eta]
    positivity
  have limit := hN n hn χ R X noRainbow represents missing
  have even : partSize X e % 2 = 0 := by
    have notOdd : partSize X e % 2 ≠ 1 := by
      simpa [oddTemplate,parityTemplate,he] using outside
    omega
  have pairs : smallPairs M e P := by
    simpa [smallPairs,degree,Charging.degree,Charging.fiber,M,P] using good.1
  have triple : ∃ τ : Finset (Fin n), τ ⊆ e ∧ τ.card = 3 ∧ (degree M τ : ℝ) ≤ T := by
    simpa [degree,Charging.degree,Charging.fiber,M,T] using good.2
  have count := exception_bound_of_stage_bound X M χ P T (K * eta * n) nonneg
    limit e he even pairs triple
  calc
    _ ≤ 4 * (n : ℝ)^3 * (K * eta * n) := count
    _ = (4*K) * eta * (n : ℝ)^4 := by ring

end AntiRamsey
