import AntiRamsey.ExternalStatements
import AntiRamsey.GlobalStability

/-! The cycle embeddings in CHLZZ Lemma 2.5. -/

namespace AntiRamsey
namespace CycleBlowup

open Finset

/-- Replace each vertex of a finite pattern by `multiplicity` independent copies. -/
def blowup {V : Type*} [Fintype V] [DecidableEq V] (F : Hypergraph V)
    (multiplicity : ℕ) : Hypergraph (V × Fin multiplicity) :=
  univ.powerset.filter fun edge =>
    edge.image Prod.fst ∈ F ∧ edge.card = (edge.image Prod.fst).card

@[simp] theorem mem_blowup {V : Type*} [Fintype V] [DecidableEq V] {F : Hypergraph V}
    {multiplicity : ℕ} {edge : Finset (V × Fin multiplicity)} :
    edge ∈ blowup F multiplicity ↔
      edge.image Prod.fst ∈ F ∧ edge.card = (edge.image Prod.fst).card := by
  simp [blowup]

private def foldLabel {base extra : ℕ} (hbase : 6 ≤ base)
    (i : Fin (base + 4 * extra)) : Fin base :=
  if h : i.val < base then ⟨i.val, h⟩ else ⟨(i.val - base) % 4, by omega⟩

private def foldLayer {base extra : ℕ} (i : Fin (base + 4 * extra)) : Fin (extra + 1) :=
  if h : i.val < base then 0 else ⟨(i.val - base) / 4 + 1, by have := i.isLt; omega⟩

/-- One circuit of the base cycle, followed by `extra` traversals of its first edge. -/
def cycleFold {base extra : ℕ} (hbase : 6 ≤ base) :
    Fin (base + 4 * extra) ↪ Fin base × Fin (extra + 1) where
  toFun i := (foldLabel hbase i, foldLayer i)
  inj' := by
    intro i j h
    have hlabel := congrArg (fun x : Fin base × Fin (extra + 1) => x.1.val) h
    have hlayer := congrArg (fun x : Fin base × Fin (extra + 1) => x.2.val) h
    by_cases hi : i.val < base <;> by_cases hj : j.val < base
    · apply Fin.ext
      simpa [foldLabel, hi, hj] using hlabel
    · simp [foldLayer, hi, hj] at hlayer
    · simp [foldLayer, hi, hj] at hlayer
    · simp [foldLayer, hi, hj] at hlayer
      simp [foldLabel, hi, hj] at hlabel
      apply Fin.ext
      omega

/-- A projected window starting in the initial circuit is the corresponding base window. -/
private theorem fold_initial_offset {base extra : ℕ} (hb : 6 ≤ base)
    (i : Fin (base + 4 * extra)) (hi : i.val < base) {a : ℕ} (ha : a < 4) :
    foldLabel hb (cyclicIndex i a) = cyclicIndex (⟨i.val, hi⟩ : Fin base) a := by
  apply Fin.ext
  change (foldLabel hb (cyclicIndex i a)).val = (i.val + a) % base
  by_cases hbefore : i.val + a < base
  · have hsource : i.val + a < base + 4 * extra := by omega
    simp [foldLabel, cyclicIndex, hbefore, Nat.mod_eq_of_lt hbefore, Nat.mod_eq_of_lt hsource]
  · have hremainder : i.val + a - base < 4 := by omega
    rw [Nat.mod_eq_sub_mod (by omega : base ≤ i.val + a),
      Nat.mod_eq_of_lt (show i.val + a - base < base by omega)]
    by_cases he : extra = 0
    · subst extra
      have hsmall : i.val + a - base < base := by omega
      simp [foldLabel, cyclicIndex, Nat.mod_eq_sub_mod (by omega : base ≤ i.val + a),
        Nat.mod_eq_of_lt hsmall, hsmall]
    · have hsource : i.val + a < base + 4 * extra := by omega
      simp [foldLabel, cyclicIndex, Nat.mod_eq_of_lt hsource, hbefore,
        Nat.mod_eq_of_lt hremainder]

/-- In the repeated segment the projected labels advance modulo four, including at the wrap. -/
private theorem fold_repeated_offset {base extra : ℕ} (hb : 6 ≤ base)
    (i : Fin (base + 4 * extra)) (hi : base ≤ i.val) {a : ℕ} (ha : a < 4) :
    (foldLabel hb (cyclicIndex i a)).val = (i.val + a - base) % 4 := by
  by_cases hbefore : i.val + a < base + 4 * extra
  · simp [foldLabel, cyclicIndex, Nat.mod_eq_of_lt hbefore,
      show ¬ i.val + a < base by omega]
  · have hlt := i.isLt
    have hremainder : i.val + a - (base + 4 * extra) < base := by omega
    have hmod : (i.val + a) % (base + 4 * extra) = i.val + a - (base + 4 * extra) := by
      rw [Nat.mod_eq_sub_mod (by omega : base + 4 * extra ≤ i.val + a),
        Nat.mod_eq_of_lt (show i.val + a - (base + 4 * extra) < base + 4 * extra by omega)]
    simp only [foldLabel, cyclicIndex, hmod, dif_pos hremainder]
    omega

/-- Initial windows retain their index, and repeated windows project to the first edge. -/
def projectedStart {base extra : ℕ} (hb : 6 ≤ base)
    (i : Fin (base + 4 * extra)) : Fin base :=
  if h : i.val < base then ⟨i.val, h⟩ else ⟨0, by omega⟩

theorem image_window_cycleFold {base extra : ℕ} (hb : 6 ≤ base)
    (i : Fin (base + 4 * extra)) :
    (cycleEdge (cycleFold hb) i).image Prod.fst = windowVertices (projectedStart hb i) := by
  have himage : (cycleEdge (cycleFold hb) i).image Prod.fst =
      (windowVertices i).image (foldLabel hb) := by
    ext x
    simp only [cycleEdge, mem_image, mem_map]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
      exact ⟨j, hj, h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨cycleFold hb j, ⟨j, hj, rfl⟩, h⟩
  rw [himage]
  ext x
  by_cases hi : i.val < base
  · simp only [projectedStart, dif_pos hi, mem_image, mem_windowVertices]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ha, (fold_initial_offset hb i hi ha).symm.trans hx⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨cyclicIndex i a, ⟨a, ha, rfl⟩, (fold_initial_offset hb i hi ha).trans hx⟩
  · have hrange : ∀ a : ℕ, a < 4 →
        (cyclicIndex (⟨0, by omega⟩ : Fin base) a).val = a := by
      intro a ha
      simp [cyclicIndex, Nat.mod_eq_of_lt (show a < base by omega)]
    simp only [projectedStart, dif_neg hi, mem_image, mem_windowVertices]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      let b := (i.val + a - base) % 4
      have hblt : b < 4 := Nat.mod_lt _ (by decide)
      refine ⟨b, hblt, Fin.ext ?_⟩
      rw [hrange b hblt, ← hx, fold_repeated_offset hb i (by omega) ha]
    · rintro ⟨b, hb', hx⟩
      let a := (b + 4 - (i.val - base) % 4) % 4
      have halt : a < 4 := Nat.mod_lt _ (by decide)
      refine ⟨cyclicIndex i a, ⟨a, halt, rfl⟩, Fin.ext ?_⟩
      rw [fold_repeated_offset hb i (by omega) halt, ← hx, hrange b hb']
      dsimp [a]
      omega

private theorem cycleEdge_refl {m : ℕ} (i : Fin m) :
    cycleEdge (Function.Embedding.refl _) i = windowVertices i := by simp [cycleEdge]

private theorem window_mem_tightCycle {m : ℕ} (i : Fin m) :
    windowVertices i ∈ tightCycle m := by
  rw [← cycleEdge_refl]
  exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

private theorem copyEdges_mem_cycle {base extra : ℕ} (hb : 6 ≤ base)
    {F : Hypergraph (Fin (base + 4 * extra))} (hF : F ⊆ tightCycle (base + 4 * extra))
    {e : Finset (Fin base × Fin (extra + 1))} (he : e ∈ copyEdges (cycleFold hb) F) :
    ∃ i : Fin (base + 4 * extra), windowVertices i ∈ F ∧ e = cycleEdge (cycleFold hb) i := by
  obtain ⟨source, hs, rfl⟩ := mem_map.mp he
  obtain ⟨i, _, rfl⟩ := mem_image.mp (hF hs)
  rw [cycleEdge_refl] at hs ⊢
  exact ⟨i, hs, rfl⟩

theorem copy_tightCycle_subset_blowup {base extra : ℕ} (hb : 6 ≤ base) :
    copyEdges (cycleFold hb) (tightCycle (base + 4 * extra)) ⊆
      blowup (tightCycle base) (extra + 1) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := copyEdges_mem_cycle hb (Subset.rfl) he
  rw [mem_blowup, image_window_cycleFold hb i]
  refine ⟨window_mem_tightCycle _, ?_⟩
  rw [card_cycleEdge (by omega), ← cycleEdge_refl, card_cycleEdge (by omega)]

private def lastInitial {base extra : ℕ} (hb : 6 ≤ base) : Fin (base + 4 * extra) :=
  ⟨base - 1, by omega⟩

theorem copy_tightCycleMinus_subset_blowup {base extra : ℕ} (hb : 6 ≤ base) :
    copyEdges (cycleFold hb) (tightCycleMinus (base + 4 * extra) (lastInitial hb)) ⊆
      blowup (tightCycleMinus base (lastInitial (extra := 0) hb |>.cast (by omega)))
        (extra + 1) := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := copyEdges_mem_cycle hb (erase_subset _ _) he
  rw [mem_blowup, image_window_cycleFold hb i]
  refine ⟨?_, ?_⟩
  · unfold tightCycleMinus cyclePage
    refine mem_erase.mpr ⟨?_, window_mem_tightCycle _⟩
    rw [cycleEdge_refl]
    intro heq
    have hstart := windowVertices_injective (m := base) (by omega) heq
    have hval := congrArg Fin.val hstart
    change (projectedStart hb i).val = base - 1 at hval
    have hi' : i.val = base - 1 := by
      by_cases h : i.val < base <;> simp [projectedStart, h] at hval
      · exact hval
      · omega
    have hindex : i = lastInitial hb := Fin.ext hi'
    subst i
    exact (mem_erase.mp hi).1 (cycleEdge_refl _).symm
  · rw [card_cycleEdge (by omega), ← cycleEdge_refl, card_cycleEdge (by omega)]

/-- CHLZZ Lemma 2.5(i). -/
theorem tightCycle_subset_ten_blowup (k : ℕ) (hk : 2 ≤ k) :
    ∃ f : Fin (cycleLength k) ↪ Fin 10 × Fin (k - 1),
      copyEdges f (tightCycle (cycleLength k)) ⊆ blowup (tightCycle 10) (k - 1) := by
  have hm : cycleLength k = 10 + 4 * (k - 2) := by dsimp [cycleLength]; omega
  have ht : k - 1 = k - 2 + 1 := by omega
  rw [hm, ht]
  exact ⟨cycleFold (by decide), copy_tightCycle_subset_blowup (by decide)⟩

private theorem six_blowup_aux (m t : ℕ) (hm : m = 6 + 4 * t)
    (i : Fin m) (hi : i.val = 5) :
    ∃ f : Fin m ↪ Fin 6 × Fin (t+1),
      copyEdges f (tightCycleMinus m i) ⊆ blowup (tightCycleMinus 6 5) (t+1) := by
  subst m
  have hi' : i = lastInitial (base := 6) (by decide) := Fin.ext hi
  subst i
  exact ⟨cycleFold (by decide), copy_tightCycleMinus_subset_blowup (by decide)⟩

/-- CHLZZ Lemma 2.5(ii), with the omitted start at index five. -/
theorem tightCycleMinus_subset_six_blowup (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : Fin (cycleLength k) ↪ Fin 6 × Fin k,
      copyEdges f (tightCycleMinus (cycleLength k) ⟨5, by dsimp [cycleLength]; omega⟩) ⊆
        blowup (tightCycleMinus 6 5) k := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 1 := ⟨k - 1, by omega⟩
  have hrewrite : cycleLength (t + 1) = 6 + 4 * t := by dsimp [cycleLength]; omega
  exact six_blowup_aux _ t hrewrite _ rfl

section TwoPages

variable {U V W : Type*}

private theorem copyEdges_image {F : Hypergraph U} {f : U ↪ V} {edge : Finset V} :
    edge ∈ copyEdges f F ↔ ∃ source ∈ F, source.map f = edge := by
  exact mem_map

private theorem copyEdges_comp (f : U ↪ V) (g : V ↪ W) (F : Hypergraph U) :
    copyEdges (f.trans g) F = copyEdges g (copyEdges f F) := by
  ext e
  simp only [copyEdges_image]
  constructor
  · rintro ⟨source, hs, rfl⟩
    exact ⟨source.map f, ⟨source, hs, rfl⟩, by rw [map_map]⟩
  · rintro ⟨_, ⟨source, hs, rfl⟩, rfl⟩
    exact ⟨source, hs, by rw [map_map]⟩

private theorem copyEdges_mono (f : U ↪ V) {F G : Hypergraph U} (hFG : F ⊆ G) :
    copyEdges f F ⊆ copyEdges f G := by
  intro e he
  obtain ⟨source, hs, rfl⟩ := copyEdges_image.mp he
  exact copyEdges_image.mpr ⟨source, hFG hs, rfl⟩

private theorem copyEdges_blowup_of_same_labels [Fintype V] [DecidableEq V]
    {F : Hypergraph U} {G : Hypergraph V}
    {layers newLayers : ℕ} {f : U ↪ V × Fin layers} {g : U ↪ V × Fin newLayers}
    (hf : copyEdges f F ⊆ blowup G layers) (hl : ∀ a, (f a).1 = (g a).1) :
    copyEdges g F ⊆ blowup G newLayers := by
  intro e he
  obtain ⟨source, hs, rfl⟩ := copyEdges_image.mp he
  have hprev := mem_blowup.mp (hf (copyEdges_image.mpr ⟨source, hs, rfl⟩))
  have hl' : (source.map f).image Prod.fst = (source.map g).image Prod.fst := by
    simp only [map_eq_image, image_image, Function.comp_def, hl]
  exact mem_blowup.mpr ⟨hl' ▸ hprev.1, by simpa only [card_map, hl'] using hprev.2⟩

private def pageInLayers {m : ℕ} (labels : Fin m → V) (shared : Finset (Fin m))
    (second : Bool) : Fin m ↪ V × Fin (2 * m) where
  toFun i := (labels i, ⟨i.val + if second = true ∧ i ∉ shared then m else 0, by
    split <;> have := i.isLt <;> omega⟩)
  inj' := by
    intro i j h
    have hLayer := congrArg (fun x : V × Fin (2 * m) => x.2.val) h
    change i.val + (if second = true ∧ i ∉ shared then m else 0) =
      j.val + (if second = true ∧ j ∉ shared then m else 0) at hLayer
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    split at hLayer <;> split at hLayer <;> omega

private theorem pageInLayers_same_at_shared {m : ℕ} (labels : Fin m → V)
    {shared : Finset (Fin m)} {j : Fin m} (hj : j ∈ shared) :
    pageInLayers labels shared false j = pageInLayers labels shared true j := by
  simp [pageInLayers, hj]

private theorem twoPages_in_layered_blowup [Fintype V] [DecidableEq V] [DecidableEq W] {m layers : ℕ}
    (F : Hypergraph V) (i : Fin m) (f : Fin m ↪ V × Fin layers)
    (hf : copyEdges f (tightCycleMinus m i) ⊆ blowup F layers)
    (g : V × Fin (2*m) ↪ W) {R : Hypergraph W}
    (hg : copyEdges g (blowup F (2*m)) ⊆ R) :
    ¬ TwoPageFree m R := by
  let labels : Fin m → V := fun j => (f j).1
  let shared := windowVertices i
  let z₀ := (pageInLayers labels shared false).trans g
  let z₁ := (pageInLayers labels shared true).trans g
  have hSub (b : Bool) : cyclePage ((pageInLayers labels shared b).trans g) i ⊆ R := by
    rw [← copyEdges_tightCycleMinus, copyEdges_comp]
    exact (copyEdges_mono g (copyEdges_blowup_of_same_labels hf (fun _ => rfl))).trans hg
  intro hfree
  apply hfree z₀ z₁ i i _ _ ⟨hSub false, hSub true⟩
  · ext x
    simp only [cycleEdge, mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, congrArg g (pageInLayers_same_at_shared labels hj).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, congrArg g (pageInLayers_same_at_shared labels hj)⟩
  · rw [disjoint_left]
    intro x hx₀ hx₁
    obtain ⟨hmap₀, _⟩ := mem_sdiff.mp hx₀
    obtain ⟨hmap₁, hout₁⟩ := mem_sdiff.mp hx₁
    obtain ⟨j₀, _, hj₀⟩ := mem_map.mp hmap₀
    obtain ⟨j₁, _, hj₁⟩ := mem_map.mp hmap₁
    have hnot₁ : j₁ ∉ shared := by
      intro h
      exact hout₁ (mem_map.mpr ⟨j₁, h, hj₁⟩)
    have heq := congrArg (fun x : V × Fin (2*m) => x.2.val)
      (g.injective (hj₀.trans hj₁.symm))
    change j₀.val + (if false = true ∧ j₀ ∉ shared then m else 0) =
      j₁.val + (if true = true ∧ j₁ ∉ shared then m else 0) at heq
    simp [hnot₁] at heq
    have := j₀.isLt
    omega

/-- A sufficiently large blowup of the six-vertex page contains two longer pages
whose vertex sets meet precisely in the common omitted window. -/
theorem not_twoPageFree_of_six_blowup {W : Type*} [DecidableEq W]
    (k : ℕ) (hk : 1 ≤ k)
    (g : Fin 6 × Fin (2*cycleLength k) ↪ W) {R : Hypergraph W}
    (hg : copyEdges g (blowup (tightCycleMinus 6 5) (2*cycleLength k)) ⊆ R) :
    ¬ TwoPageFree (cycleLength k) R := by
  obtain ⟨f, hf⟩ := tightCycleMinus_subset_six_blowup k hk
  exact twoPages_in_layered_blowup _ _ f hf g hg

private def liftLayers (f : U ↪ V) (multiplicity : ℕ) : U × Fin multiplicity ↪ V × Fin multiplicity where
  toFun x := (f x.1, x.2)
  inj' := by
    intro x y h
    exact Prod.ext (f.injective (congrArg Prod.fst h))
      (congrArg (fun p : V × Fin multiplicity => p.2) h)

private theorem copyEdges_blowup [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : Hypergraph U} {G : Hypergraph V}
    (f : U ↪ V) (hf : copyEdges f F ⊆ G) (multiplicity : ℕ) :
    copyEdges (liftLayers f multiplicity) (blowup F multiplicity) ⊆ blowup G multiplicity := by
  intro e he
  obtain ⟨source, hs, rfl⟩ := copyEdges_image.mp he
  have hproj : (source.map (liftLayers f multiplicity)).image Prod.fst =
      (source.image Prod.fst).map f := by
    simp [map_eq_image, image_image, Function.comp_def, liftLayers]
  have hsrc := mem_blowup.mp hs
  refine mem_blowup.mpr ⟨?_, ?_⟩
  · exact hproj ▸ hf (copyEdges_image.mpr ⟨_, hsrc.1, rfl⟩)
  · simpa only [hproj, card_map] using hsrc.2

private def rotateSix : Fin 6 ↪ Fin 6 where
  toFun i := cyclicIndex i 1
  inj' := by decide

private theorem rotateSix_page :
    copyEdges rotateSix (tightCycleMinus 6 5) ⊆ tightCycleMinus 6 0 := by decide

/-- The two-page obstruction in a blowup of the six-vertex page with index zero omitted. -/
theorem not_twoPageFree_of_six_zero_blowup {W : Type*} [DecidableEq W]
    (k : ℕ) (hk : 1 ≤ k)
    (g : Fin 6 × Fin (2*cycleLength k) ↪ W) {R : Hypergraph W}
    (hg : copyEdges g (blowup (tightCycleMinus 6 0) (2*cycleLength k)) ⊆ R) :
    ¬ TwoPageFree (cycleLength k) R := by
  refine not_twoPageFree_of_six_blowup k hk ((liftLayers rotateSix _).trans g) ?_
  rw [copyEdges_comp]
  exact (copyEdges_mono g (copyEdges_blowup rotateSix rotateSix_page _)).trans hg

end TwoPages

end CycleBlowup
end AntiRamsey
