import AntiRamsey.EmbeddingCompletion
import AntiRamsey.LocalExtensionBase
import AntiRamsey.WindowPatterns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Completion of the four colored link patterns to cycle pages. -/

namespace AntiRamsey

open Finset

private def anchor {m : ℕ} (hm : 6 ≤ m) : Fin 6 ↪ Fin m where
  toFun i := ⟨if i.val < 3 then i.val else m - 6 + i.val, by
    have hi := i.isLt
    split_ifs <;> omega⟩
  inj' := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have h' := congrArg Fin.val h
    change (if i.val < 3 then i.val else m - 6 + i.val) =
      (if j.val < 3 then j.val else m - 6 + j.val) at h'
    apply Fin.ext
    split_ifs at h' <;> omega

private theorem anchor_residue (k : ℕ) (hk : 1 ≤ k) (j : Fin 6) :
    (anchor (show 6 ≤ cycleLength k by unfold cycleLength; omega) j).val % 4 = j.val % 4 := by
  change (if j.val < 3 then j.val else (4*k+2) - 6 + j.val) % 4 = j.val % 4
  split_ifs <;> omega

private theorem anchor_zero {m : ℕ} (hm : 6 ≤ m) : (anchor hm 0).val = 0 := by
  rfl

private theorem anchor_val_pos {m : ℕ} (hm : 6 ≤ m) (j : Fin 6) (hj : j ≠ 0) :
    0 < (anchor hm j).val := by
  change 0 < if j.val < 3 then j.val else m - 6 + j.val
  have h : j.val ≠ 0 := fun h => hj (Fin.ext h)
  split_ifs <;> omega

private theorem index_val {m : ℕ} (hm : 6 ≤ m) (i : Fin m) (d : ℕ) (hd : d < 4) :
    (cyclicIndex i d).val = if i.val + d < m then i.val + d else i.val + d - m := by
  have hi := i.isLt
  change (i.val + d) % m = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (show m ≤ i.val + d by omega),
      Nat.mod_eq_of_lt (show i.val + d - m < m by omega)]

private theorem through_zero_iff {m : ℕ} (hm : 6 ≤ m) (i : Fin m) :
    anchor hm 0 ∈ windowVertices i ↔ i.val = 0 ∨ m ≤ i.val + 3 := by
  have hi := i.isLt
  constructor
  · intro h
    obtain ⟨d, hd, hdi⟩ := mem_windowVertices.mp h
    have he : (cyclicIndex i d).val = 0 := (congrArg Fin.val hdi).trans (anchor_zero hm)
    rw [index_val hm i d hd] at he
    split_ifs at he <;> omega
  · rintro (h | h)
    · have hi0 : i = anchor hm 0 := Fin.ext (h.trans (anchor_zero hm).symm)
      subst i
      exact mem_windowVertices.mpr ⟨0, by decide, cyclicIndex_zero _⟩
    · refine mem_windowVertices.mpr ⟨m - i.val, by omega, ?_⟩
      apply Fin.ext
      rw [index_val hm i _ (by omega), if_neg (by omega)]
      change i.val + (m - i.val) - m = 0
      omega

private theorem anchor_window {m : ℕ} (hm : 6 ≤ m) (j : Fin 6) (hj : 3 ≤ j.val) :
    windowVertices (anchor hm j) = (windowVertices j).map (anchor hm) := by
  have hj6 := j.isLt
  have hshift (d : ℕ) (hd : d < 4) : cyclicIndex (anchor hm j) d = anchor hm (cyclicIndex j d) := by
    apply Fin.ext
    rw [index_val hm _ d hd]
    change (if (if j.val < 3 then j.val else m - 6 + j.val) + d < m then
      (if j.val < 3 then j.val else m - 6 + j.val) + d
      else (if j.val < 3 then j.val else m - 6 + j.val) + d - m) =
        (if (cyclicIndex j d).val < 3 then (cyclicIndex j d).val
        else m - 6 + (cyclicIndex j d).val)
    rw [index_val (by decide : 6 ≤ 6) j d hd, if_neg (by omega : ¬ j.val < 3)]
    split_ifs <;> omega
  ext i
  simp only [mem_windowVertices, mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨cyclicIndex j d, ⟨d, hd, rfl⟩, (hshift d hd).symm⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, hshift d hd⟩

private def blueResidue (p : Fin 4) : ℕ := if p.val % 2 = 0 then 3 else 1

private def oldBlue (p : Fin 4) (i : ℕ) : Prop :=
  if p.val < 2 then i % 4 = blueResidue p else i % 4 ≠ blueResidue p

private instance (p : Fin 4) (i : ℕ) : Decidable (oldBlue p i) := by
  unfold oldBlue
  split <;> infer_instance

private theorem oldBlue_anchor (k : ℕ) (hk : 1 ≤ k) (p : Fin 4) (j : Fin 6)
    (hj : j ≠ 0) :
    oldBlue p (anchor (show 6 ≤ cycleLength k by unfold cycleLength; omega) j).val ↔
      localExtensionSixOrder j ∈ (linkPatternBlue p).map localExtensionSixLabels := by
  have hb : ∀ (q : Fin 4) (i : Fin 6), i ≠ 0 → (oldBlue q i.val ↔
      localExtensionSixOrder i ∈ (linkPatternBlue q).map localExtensionSixLabels) := by decide
  have he : oldBlue p (anchor (show 6 ≤ cycleLength k by unfold cycleLength; omega) j).val =
      oldBlue p j.val := by
    unfold oldBlue
    rw [anchor_residue k hk]
  rw [he]
  exact hb p j hj

private def oldWord {m : ℕ} (p : Fin 4) (i : Fin m) : Bool :=
  decide (i.val ≠ 0 ∧ oldBlue p i.val)

private theorem oldWord_odd {m : ℕ} (hm : 6 ≤ m) (p : Fin 4) (i : Fin m)
    (hi : anchor hm 0 ∉ windowVertices i) : ¬ Even (windowCount (oldWord p) i) := by
  have hstart : i.val ≠ 0 := fun e => hi ((through_zero_iff hm i).2 (Or.inl e))
  have hend : i.val + 3 < m := by
    by_contra! e
    exact hi ((through_zero_iff hm i).2 (Or.inr e))
  have value (d : ℕ) (hd : d < 4) :
      (oldWord p (cyclicIndex i d)).toNat = if oldBlue p (i.val + d) then 1 else 0 := by
    unfold oldWord
    rw [index_val hm i d hd, if_pos (by omega)]
    by_cases hh : oldBlue p (i.val + d) <;> simp [hh, hstart]
  have count : windowCount (oldWord p) i = if p.val < 2 then 1 else 3 := by
    have val0 := value 0 (by decide)
    rw [cyclicIndex_zero] at val0
    change (oldWord p i).toNat + (oldWord p (cyclicIndex i 1)).toNat +
      (oldWord p (cyclicIndex i 2)).toNat + (oldWord p (cyclicIndex i 3)).toNat = _
    rw [val0, value 1 (by decide), value 2 (by decide), value 3 (by decide)]
    have mod0 : i.val + 0 = i.val := by omega
    rw [mod0]
    unfold oldBlue blueResidue
    split_ifs <;> omega
  rw [count]
  split_ifs <;> decide


variable {V : Type*}

private def linkLabels (v : V) (f : Fin 5 ↪ V) (hf : ∀ j, f j ≠ v) : Fin 6 ↪ V where
  toFun := Fin.cases v f
  inj' := by
    intro a b h
    induction a using Fin.cases <;> induction b using Fin.cases
    · rfl
    · exact (hf _ h.symm).elim
    · exact (hf _ h).elim
    · exact congrArg Fin.succ (f.injective h)

private theorem linkLabels_zero (v : V) (f : Fin 5 ↪ V) (hf : ∀ j, f j ≠ v) :
    linkLabels v f hf 0 = v := rfl

private theorem labels_old (v : V) (f : Fin 5 ↪ V) (hf : ∀ j, f j ≠ v) :
    localExtensionSixLabels.trans (linkLabels v f hf) = f := by
  ext j
  rfl

variable [DecidableEq V]

private theorem mapped_prescribed (v : V) (f : Fin 5 ↪ V) (hf : ∀ j, f j ≠ v) :
    copyEdges (linkLabels v f hf) (localExtensionSixPage.filter fun e => (0 : Fin 6) ∈ e) =
      (copyEdges f linkPatternEdges).image (insert v) := by
  have labels := labels_old v f hf
  rw [localExtensionSix_prescribed]
  ext e
  simp only [copyEdges, mem_map, mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    refine ⟨g.map f, ⟨g, hg, rfl⟩, ?_⟩
    change insert v (g.map f) =
      (insert 0 (g.map localExtensionSixLabels)).map (linkLabels v f hf)
    rw [map_insert, map_map, labels, linkLabels_zero]
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨insert 0 (g.map localExtensionSixLabels), ⟨_, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
    change (insert 0 (g.map localExtensionSixLabels)).map (linkLabels v f hf) =
      insert v (g.map f)
    rw [map_insert, map_map, labels, linkLabels_zero]

omit [DecidableEq V] in
private theorem mem_through_anchor {m : ℕ} (hm : 6 ≤ m)
    (z : Fin m ↪ V) (i : Fin m) :
    z (anchor hm 0) ∈ cycleEdge z i ↔ anchor hm 0 ∈ windowVertices i := by
  simp [cycleEdge]

private theorem mem_page_iff {m : ℕ} (hm : 5 ≤ m)
    (z : Fin m ↪ V) (j : Fin m) (e : Finset V) :
    e ∈ cyclePage z j ↔ ∃ i, i ≠ j ∧ cycleEdge z i = e := by
  simp only [cyclePage, cycleEdges, mem_erase, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hn, i, rfl⟩
    exact ⟨i, fun h => hn (congrArg (cycleEdge z) h), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨fun h => hi (cycleEdge_injective hm z h), i, rfl⟩

private theorem incidentPage_eq {m : ℕ} (hm : 6 ≤ m) (lab : Fin 6 ↪ V)
    (z : Fin m ↪ V) (hz : ∀ j, z (anchor hm j) = lab (localExtensionSixOrder j)) :
    (cyclePage z (anchor hm 0)).filter (fun e => lab 0 ∈ e) =
      copyEdges lab (localExtensionSixPage.filter fun e => (0 : Fin 6) ∈ e) := by
  have h0 : z (anchor hm 0) = lab 0 := hz 0
  have matching (j : Fin 6) (hj : 3 ≤ j.val) :
      cycleEdge z (anchor hm j) = (cycleEdge localExtensionSixOrder j).map lab := by
    simp only [cycleEdge, anchor_window hm j hj, map_map]
    congr 1
    ext i
    exact hz i
  have around (i : Fin m) (hi : m ≤ i.val + 3) :
      ∃ j : Fin 6, 3 ≤ j.val ∧ anchor hm j = i := by
    have hlt := i.isLt
    let j : Fin 6 := ⟨i.val + 6 - m, by omega⟩
    refine ⟨j, by change 3 ≤ i.val + 6 - m; omega, ?_⟩
    apply Fin.ext
    change (if i.val + 6 - m < 3 then i.val + 6 - m else
      m - 6 + (i.val + 6 - m)) = i.val
    rw [if_neg (by omega)]
    omega
  ext e
  simp only [mem_filter, copyEdges, mem_map]
  constructor
  · rintro ⟨he, hv⟩
    obtain ⟨i, hi, rfl⟩ := (mem_page_iff (by omega) _ _ _).mp he
    rw [← h0, mem_through_anchor, through_zero_iff hm] at hv
    have hinz : i.val ≠ 0 := fun h => hi (Fin.ext (h.trans (anchor_zero hm).symm))
    obtain ⟨j, hj, rfl⟩ := around i (hv.resolve_left hinz)
    have hj0 : j ≠ 0 := by intro h; subst j; omega
    refine ⟨cycleEdge localExtensionSixOrder j, ⟨?_, ?_⟩, (matching j hj).symm⟩
    · exact (mem_page_iff (by decide) _ _ _).mpr ⟨j, hj0, rfl⟩
    · have ha : (anchor hm j).val = m - 6 + j.val := if_neg (by omega)
      have hh : lab 0 ∈ (cycleEdge localExtensionSixOrder j).map lab := by
        rw [← matching j hj, ← h0, mem_through_anchor, through_zero_iff hm]
        exact Or.inr (by omega)
      simpa using hh
  · rintro ⟨g, ⟨hg, hv⟩, rfl⟩
    obtain ⟨j, hj0, rfl⟩ := (mem_page_iff (by decide) _ _ _).mp hg
    have hj : 3 ≤ j.val := by
      have hf : (0 : Fin 6) ∈ windowVertices j := by
        change localExtensionSixOrder 0 ∈ (windowVertices j).map localExtensionSixOrder at hv
        obtain ⟨i, hi, he⟩ := mem_map.mp hv
        rwa [localExtensionSixOrder.injective he] at hi
      have hd : j.val = 0 ∨ 6 ≤ j.val + 3 := (through_zero_iff (by decide) j).mp hf
      have hh := hd.resolve_left (fun h => hj0 (Fin.ext h))
      omega
    change (cycleEdge localExtensionSixOrder j).map lab ∈ cyclePage z (anchor hm 0) ∧
      lab 0 ∈ (cycleEdge localExtensionSixOrder j).map lab
    rw [← matching j hj]
    refine ⟨(mem_page_iff (by omega) _ _ _).mpr ⟨anchor hm j,
      fun h => hj0 ((anchor hm).injective h), rfl⟩, ?_⟩
    rw [matching j hj]
    exact mem_map.mpr ⟨0, hv, rfl⟩


/-- CHLZZ Lemma 4.10 in the labeled form needed for the manuscript's Lemma 2.6. -/
theorem chlzzLocalExtension : CHLZZLocalExtension := by
  classical
  intro k hk
  let m := cycleLength k
  have hm : 6 ≤ m := by dsimp [m, cycleLength]; omega
  refine ⟨(1 / 5 : ℝ)^(m-6), by positivity, max 20 (12*m), ?_⟩
  intro n hn G v X _ hv hX hY hold p f hf
  have hnl : 20 ≤ n := by omega
  have hnM : 12*m ≤ n := by omega
  have hxc : X.card + Xᶜ.card = n := by simp
  have fne : ∀ j, f j ≠ v := by
    intro j h
    have every : ∀ i : Fin 5, ∃ t ∈ linkPatternEdges, i ∈ t := by decide
    obtain ⟨t, ht, hj⟩ := every j
    have hmemb : t.map f ∈ copyEdges f linkPatternEdges :=
      mem_map.mpr ⟨t, ht, rfl⟩
    have hmem := (mem_vertexLink_iff.mp (hf.1 hmemb)).1
    exact hmem (mem_map.mpr ⟨j, hj, h⟩)
  let lab := linkLabels v f fne
  let a := anchor hm
  let slots := univ.map a
  let base : Fin m → Fin n :=
    fun i => lab (localExtensionSixOrder (Function.invFun a i))
  have hbase (j : Fin 6) : base (a j) = lab (localExtensionSixOrder j) := by
    unfold base
    rw [Function.leftInverse_invFun a.injective j]
  have la0 : lab 0 = v := rfl
  have inX (j : Fin 6) :
      lab j ∈ X ↔ j ∈ (linkPatternBlue p).map localExtensionSixLabels := by
    induction j using Fin.cases with
    | zero =>
      have hnone : ∀ q : Fin 4, (0 : Fin 6) ∉ (linkPatternBlue q).map localExtensionSixLabels := by
        decide
      simp [la0, hv, hnone p]
    | succ j =>
      change f j ∈ X ↔ localExtensionSixLabels j ∈
        (linkPatternBlue p).map localExtensionSixLabels
      simpa only [mem_map, Function.Embedding.apply_eq_iff_eq, exists_eq_right] using hf.2 j
  let allowed : Fin m → Finset (Fin n) := fun i =>
    if i = a 0 then univ else if oldBlue p i.val then X else Xᶜ
  have large (i : Fin m) : n/4 + Fintype.card (Fin m) ≤ (allowed i).card := by
    unfold allowed
    split_ifs <;> simp only [card_univ, Fintype.card_fin] <;> omega
  have fixedInj : Set.InjOn base (↑slots : Set (Fin m)) := by
    intro i hi j hj e
    change i ∈ slots at hi
    change j ∈ slots at hj
    obtain ⟨s, _, rfl⟩ := mem_map.mp hi
    obtain ⟨t, _, rfl⟩ := mem_map.mp hj
    rw [hbase, hbase] at e
    exact congrArg a (localExtensionSixOrder.injective (lab.injective e))
  have fixedAllowed : ∀ i ∈ slots, base i ∈ allowed i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    rw [hbase]
    by_cases hz : j = 0
    · simp [allowed, hz]
    · have hj : a j ≠ a 0 := fun e => hz (a.injective e)
      have he := (oldBlue_anchor k hk p j hz).trans (inX _).symm
      change oldBlue p (a j).val ↔ lab (localExtensionSixOrder j) ∈ X at he
      by_cases hb : oldBlue p (a j).val
      · simpa [allowed, hj, hb] using he.mp hb
      · rw [show allowed (a j) = Xᶜ by simp only [allowed, if_neg hj, if_neg hb]]
        exact mem_compl.mpr fun hx => hb (he.mpr hx)
  let candidates := extendingEmbeddings allowed slots base
  have candidates_card : (n/4)^(m-6) ≤ candidates.card := by
    have h := pow_le_card_extendingEmbeddings allowed (n/4) large slots base fixedInj fixedAllowed
    simpa [candidates, slots] using h
  let asPage : (Fin m ↪ Fin n) ↪ (Fin m ↪ Fin n) × Fin m :=
    ⟨fun z => (z, a 0), fun _ _ h => congrArg Prod.fst h⟩
  have sub : candidates.map asPage ⊆
      univ.filter (fun t : (Fin m ↪ Fin n) × Fin m =>
        cyclePage t.1 t.2 ⊆ G ∧ (cyclePage t.1 t.2).filter (fun e => v ∈ e) =
          (copyEdges f linkPatternEdges).image (insert v)) := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_map.mp ht
    obtain ⟨hzallowed, hzfixed⟩ := mem_extendingEmbeddings.mp hz
    have hzorder (j : Fin 6) : z (a j) = lab (localExtensionSixOrder j) := by
      exact (hzfixed (a j) (mem_map.mpr ⟨j, mem_univ _, rfl⟩)).trans (hbase j)
    have zv : z (a 0) = v := (hzorder 0).trans la0
    have hpage : (cyclePage z (a 0)).filter (fun e => v ∈ e) =
        (copyEdges f linkPatternEdges).image (insert v) := by
      rw [← la0, incidentPage_eq hm lab z hzorder, mapped_prescribed]
      rfl
    refine mem_filter.mpr ⟨mem_univ _, ?_, hpage⟩
    change cyclePage z (a 0) ⊆ G
    intro e he
    by_cases hvis : v ∈ e
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp (hpage ▸ mem_filter.mpr ⟨he, hvis⟩)
      exact (mem_vertexLink_iff.mp (hf.1 hs)).2
    · obtain ⟨i, _, rfl⟩ := (mem_page_iff (by omega) _ _ _).mp he
      have hOld : a 0 ∉ windowVertices i := by
        rwa [← zv, mem_through_anchor] at hvis
      have hw (j : Fin m) : decide (z j ∈ X) = oldWord p j := by
        by_cases hj : j = a 0
        · subst j
          simp [oldWord, a, anchor_zero, zv, hv]
        · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext (h.trans (anchor_zero hm).symm))
          have hl := hzallowed j
          by_cases hb : oldBlue p j.val
          · have hblue : z j ∈ X := by simpa only [allowed, if_neg hj, if_pos hb] using hl
            simp [oldWord, hjv, hb, hblue]
          · have hnblue : z j ∉ X := by simpa [allowed, hj, hb] using hl
            simp [oldWord, hjv, hb, hnblue]
      have ho : cycleEdge z i ∈ oddTemplate X := by
        by_contra hno
        exact oldWord_odd hm p i hOld
          ((cycleEdge_notMem_oddTemplate_iff_word_even (by omega) z X (oldWord p) hw i).mp hno)
      have hg : cycleEdge z i ∈ (oddTemplate X).filter (fun e => v ∉ e) :=
        mem_filter.mpr ⟨ho, hvis⟩
      rw [← hold] at hg
      exact (mem_filter.mp hg).1
  have hcompleted : (n/4)^(m-6) ≤ localPageCompletionCount m G v f := by
    have h := card_le_card sub
    rw [card_map] at h
    exact candidates_card.trans h
  have hnr : (n : ℝ) ≤ 5 * ((n/4 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 5 * (n/4) by omega)
  have hl : (n : ℝ)/5 ≤ ((n/4 : ℕ) : ℝ) := by linarith
  change (1/5 : ℝ)^(m-6) * (n : ℝ)^(m-6) ≤ (localPageCompletionCount m G v f : ℝ)
  calc
    (1/5 : ℝ)^(m-6) * (n : ℝ)^(m-6) = ((n : ℝ)/5)^(m-6) := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ (((n/4 : ℕ) : ℝ))^(m-6) := pow_le_pow_left₀ (by positivity) hl _
    _ ≤ (localPageCompletionCount m G v f : ℝ) := by exact_mod_cast hcompleted

end AntiRamsey
