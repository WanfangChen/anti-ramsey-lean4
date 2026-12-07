import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.ModEq

/-! Finite, labeled hypergraphs and the conventions of the manuscript. -/

namespace AntiRamsey

open Finset

abbrev Hypergraph (V : Type*) := Finset (Finset V)

/-- Colors on the edges of the complete hypergraph. Values at other sets are irrelevant. -/
abbrev Coloring (V C : Type*) := Finset V → C

variable {V W C : Type*} [DecidableEq V]

def Uniform (r : ℕ) (G : Hypergraph V) : Prop :=
  ∀ e ∈ G, e.card = r

def completeEdges (r : ℕ) [Fintype V] : Hypergraph V :=
  (univ : Finset V).powersetCard r

omit [DecidableEq V] in
@[simp] theorem mem_completeEdges [Fintype V] {r : ℕ} {e : Finset V} :
    e ∈ completeEdges r ↔ e.card = r := by
  simp [completeEdges]

def colorCount [Fintype V] [DecidableEq C] (r : ℕ) (c : Coloring V C) : ℕ :=
  ((completeEdges r).image c).card

def Represents [Fintype V] [DecidableEq C]
    (r : ℕ) (c : Coloring V C) (R : Hypergraph V) : Prop :=
  Uniform r R ∧ Set.InjOn c (↑R : Set (Finset V)) ∧
    R.image c = (completeEdges r).image c

omit [DecidableEq V] in
theorem card_of_represents [Fintype V] [DecidableEq C] {r : ℕ} {c : Coloring V C}
    {R : Hypergraph V} (h : Represents r c R) : R.card = colorCount r c := by
  rw [colorCount, ← h.2.2, Finset.card_image_of_injOn h.2.1]

theorem exists_representative_superset [Fintype V] [DecidableEq C]
    {r : ℕ} (c : Coloring V C) (S : Hypergraph V)
    (hS : Uniform r S) (hi : Set.InjOn c (↑S : Set (Finset V))) :
    ∃ R, Represents r c R ∧ S ⊆ R := by
  classical
  let available := (completeEdges r).image c
  let pick (d : C) : Finset V :=
    if hd : d ∈ S.image c then (Finset.mem_image.mp hd).choose
    else if ha : d ∈ available then (Finset.mem_image.mp ha).choose else ∅
  have spec : ∀ d ∈ available, (pick d).card = r ∧ c (pick d) = d := by
    intro d hd
    by_cases hs : d ∈ S.image c
    · dsimp only [pick]
      rw [dif_pos hs]
      exact ⟨hS _ (Finset.mem_image.mp hs).choose_spec.1,
        (Finset.mem_image.mp hs).choose_spec.2⟩
    · dsimp only [pick]
      rw [dif_neg hs, dif_pos hd]
      exact ⟨mem_completeEdges.mp (Finset.mem_image.mp hd).choose_spec.1,
        (Finset.mem_image.mp hd).choose_spec.2⟩
  refine ⟨available.image pick, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact (spec d hd).1
  · intro e he f hf heq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg pick ((spec d hd).2.symm.trans (heq.trans (spec d' hd').2))
  · ext d
    constructor
    · intro hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      simpa only [(spec k hk).2] using hk
    · intro hd
      exact Finset.mem_image.mpr ⟨pick d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, (spec d hd).2⟩
  · intro e he
    have hs : c e ∈ S.image c := Finset.mem_image.mpr ⟨e, he, rfl⟩
    have ha : c e ∈ available := Finset.mem_image.mpr ⟨e, mem_completeEdges.mpr (hS e he), rfl⟩
    refine Finset.mem_image.mpr ⟨c e, ha, ?_⟩
    dsimp only [pick]
    rw [dif_pos hs]
    exact hi (Finset.mem_image.mp hs).choose_spec.1 he (Finset.mem_image.mp hs).choose_spec.2

theorem exists_representative [Fintype V] [DecidableEq C] (r : ℕ) (c : Coloring V C) :
    ∃ R, Represents r c R := by
  obtain ⟨R, hR, _⟩ := exists_representative_superset (r := r) c (S := ∅)
    (by simp [Uniform]) (by simp)
  exact ⟨R, hR⟩

def degree (G : Hypergraph V) (s : Finset V) : ℕ :=
  (G.filter (fun e => s ⊆ e)).card

def partSize (X e : Finset V) : ℕ := (e ∩ X).card

def parityTemplate [Fintype V] (r : ℕ) (X : Finset V) : Hypergraph V :=
  (completeEdges r).filter (fun e => partSize X e % 2 = 1)

def oddTemplate [Fintype V] (X : Finset V) : Hypergraph V := parityTemplate 4 X

def templateBound (n : ℕ) : ℕ :=
  (univ : Finset (Finset (Fin n))).sup fun X => (oddTemplate X).card

/-- A complete odd-bipartite template with all its colors distinct, plus three
distinct new colors on the edge classes with intersection sizes 0, 2, and 4. -/
def ExtremalColoring (n : ℕ) (c : Coloring (Fin n) C) : Prop :=
  ∃ X : Finset (Fin n), (oddTemplate X).card = templateBound n ∧
    Set.InjOn c (↑(oddTemplate X) : Set (Finset (Fin n))) ∧
    ∃ gamma : Fin 3 → C, Function.Injective gamma ∧
      (∀ e ∈ oddTemplate X, ∀ i, c e ≠ gamma i) ∧
      ∀ (i : Fin 3) (e : Finset (Fin n)),
        e.card = 4 → partSize X e = 2 * i.val → c e = gamma i

def cyclicIndex {m : ℕ} (i : Fin m) (d : ℕ) : Fin m :=
  ⟨(i.val + d) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem cyclicIndex_zero {m : ℕ} (i : Fin m) : cyclicIndex i 0 = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem cyclicIndex_add {m : ℕ} (i : Fin m) (a b : ℕ) :
    cyclicIndex (cyclicIndex i a) b = cyclicIndex i (a + b) := by
  apply Fin.ext
  simp only [cyclicIndex]
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem offset_eq {m : ℕ} (i : Fin m) {a b : ℕ} (ha : a < m) (hb : b < m)
    (h : cyclicIndex i a = cyclicIndex i b) : a = b := by
  have hmod : i.val + a ≡ i.val + b [MOD m] := congrArg Fin.val h
  have hab : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' i.val hmod
  exact hab.eq_of_lt_of_lt ha hb

def windowVertices {m : ℕ} (i : Fin m) : Finset (Fin m) :=
  (range 4).image (cyclicIndex i)

@[simp] theorem mem_windowVertices {m : ℕ} {i j : Fin m} :
    j ∈ windowVertices i ↔ ∃ a : ℕ, a < 4 ∧ cyclicIndex i a = j := by
  simp [windowVertices]

def cycleEdge {m : ℕ} (z : Fin m ↪ V) (i : Fin m) : Finset V :=
  (windowVertices i).map z

omit [DecidableEq V] in
theorem card_cycleEdge {m : ℕ} (hm : 4 ≤ m) (z : Fin m ↪ V) (i : Fin m) :
    (cycleEdge z i).card = 4 := by
  rw [cycleEdge, Finset.card_map, windowVertices, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb h
    exact offset_eq i (lt_of_lt_of_le (Finset.mem_range.mp ha) hm)
      (lt_of_lt_of_le (Finset.mem_range.mp hb) hm) h

theorem windowVertices_injective {m : ℕ} (hm : 5 ≤ m) :
    Function.Injective (windowVertices (m := m)) := by
  intro i j h
  have hi : i ∈ windowVertices i := mem_windowVertices.mpr ⟨0, by decide, cyclicIndex_zero i⟩
  rw [h] at hi
  obtain ⟨a, ha, hja⟩ := mem_windowVertices.mp hi
  by_cases hz : a = 0
  · simpa [hz] using hja.symm
  · have hap : a - 1 < 4 := by omega
    have hprev : cyclicIndex j (a - 1) ∈ windowVertices j :=
      mem_windowVertices.mpr ⟨a - 1, hap, rfl⟩
    rw [← h] at hprev
    obtain ⟨b, hb, hprev⟩ := mem_windowVertices.mp hprev
    rw [← hja, cyclicIndex_add] at hprev
    have hadd := congrArg (fun x => cyclicIndex x (4 - a)) hprev
    simp only [cyclicIndex_add] at hadd
    have hl : a + b + (4 - a) = b + 4 := by omega
    have hr : a - 1 + (4 - a) = 3 := by omega
    rw [hl, hr] at hadd
    have hcast := congrArg (fun x => cyclicIndex x (m - 3)) hadd
    simp only [cyclicIndex_add] at hcast
    have h1 : b + 4 + (m - 3) = (b + 1) + m := by omega
    have h2 : 3 + (m - 3) = m := by omega
    rw [h1, h2] at hcast
    have hmshift (x : Fin m) (c : ℕ) : cyclicIndex x (c + m) = cyclicIndex x c := by
      apply Fin.ext
      simp only [cyclicIndex]
      rw [← Nat.add_assoc, Nat.add_mod_right]
    rw [hmshift] at hcast
    have hm0 : cyclicIndex j m = cyclicIndex j 0 := by
      simpa only [Nat.zero_add] using hmshift j 0
    have := offset_eq j (a := b + 1) (b := 0) (by omega) (by omega) (hcast.trans hm0)
    omega

omit [DecidableEq V] in
theorem cycleEdge_injective {m : ℕ} (hm : 5 ≤ m) (z : Fin m ↪ V) :
    Function.Injective (cycleEdge z) := by
  intro i j h
  apply windowVertices_injective hm
  exact Finset.map_injective z h

def cycleEdges {m : ℕ} (z : Fin m ↪ V) : Hypergraph V :=
  univ.image (cycleEdge z)

def cyclePage {m : ℕ} (z : Fin m ↪ V) (i : Fin m) : Hypergraph V :=
  (cycleEdges z).erase (cycleEdge z i)

def NoRainbowCycle (m : ℕ) (c : Coloring V C) : Prop :=
  ¬ ∃ z : Fin m ↪ V, Set.InjOn c (↑(cycleEdges z) : Set (Finset V))

/-- The stronger exclusion of two edge-disjoint pages with a common omitted edge. -/
def EdgeDisjointPageFree (m : ℕ) (R : Hypergraph V) : Prop :=
  ∀ (z₁ z₂ : Fin m ↪ V) (i₁ i₂ : Fin m),
    cycleEdge z₁ i₁ = cycleEdge z₂ i₂ →
    Disjoint (cyclePage z₁ i₁) (cyclePage z₂ i₂) →
    ¬ (cyclePage z₁ i₁ ⊆ R ∧ cyclePage z₂ i₂ ⊆ R)

theorem edgeDisjointPageFree_of_injOn {m : ℕ} {c : Coloring V C} {R : Hypergraph V}
    (hc : NoRainbowCycle m c) (hR : Set.InjOn c (↑R : Set (Finset V))) :
    EdgeDisjointPageFree m R := by
  classical
  intro z₁ z₂ i₁ i₂ he hd hsub
  let omitted := cycleEdge z₁ i₁
  have completeRainbow (z : Fin m ↪ V) (i : Fin m)
      (hs : cyclePage z i ⊆ R)
      (hnew : ∀ e ∈ cyclePage z i, c e ≠ c (cycleEdge z i)) : False := by
    apply hc
    refine ⟨z, ?_⟩
    intro x hx y hy hxy
    by_cases hxi : x = cycleEdge z i
    · by_contra hne
      have hyi : y ≠ cycleEdge z i := by
        intro hh
        exact hne (hxi.trans hh.symm)
      exact hnew y (Finset.mem_erase.mpr ⟨hyi, hy⟩) (hxy.symm.trans (congrArg c hxi))
    · have hxp : x ∈ cyclePage z i := Finset.mem_erase.mpr ⟨hxi, hx⟩
      by_cases hyi : y = cycleEdge z i
      · exact (hnew x hxp (hxy.trans (congrArg c hyi))).elim
      · exact hR (hs hxp) (hs (Finset.mem_erase.mpr ⟨hyi, hy⟩)) hxy
  by_cases hseen : ∃ e ∈ cyclePage z₁ i₁, c e = c omitted
  · obtain ⟨e, hep, hcolor⟩ := hseen
    apply completeRainbow z₂ i₂ hsub.2
    intro f hfp hfc
    have hfe : e = f := hR (hsub.1 hep) (hsub.2 hfp)
      (hcolor.trans ((congrArg c he).trans hfc.symm))
    exact Finset.disjoint_left.mp hd hep (hfe.symm ▸ hfp)
  · apply completeRainbow z₁ i₁ hsub.1
    exact fun e he' hc' => hseen ⟨e, he', hc'⟩

def pageOutside {m : ℕ} (z : Fin m ↪ V) (i : Fin m) : Finset V :=
  Finset.univ.map z \ cycleEdge z i

/-- D_m-freeness as used in the paper, with a common omitted edge and
disjoint sets of vertices outside that edge. -/
def TwoPageFree (m : ℕ) (R : Hypergraph V) : Prop :=
  ∀ (z₁ z₂ : Fin m ↪ V) (i₁ i₂ : Fin m),
    cycleEdge z₁ i₁ = cycleEdge z₂ i₂ →
    Disjoint (pageOutside z₁ i₁) (pageOutside z₂ i₂) →
    ¬ (cyclePage z₁ i₁ ⊆ R ∧ cyclePage z₂ i₂ ⊆ R)

theorem twoPageFree_of_injOn {m : ℕ} (hm : 4 ≤ m) {c : Coloring V C} {R : Hypergraph V}
    (hc : NoRainbowCycle m c) (hR : Set.InjOn c (↑R : Set (Finset V))) :
    TwoPageFree m R := by
  intro z₁ z₂ i₁ i₂ he hd
  apply edgeDisjointPageFree_of_injOn hc hR z₁ z₂ i₁ i₂ he
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  have subset_vertices {z : Fin m ↪ V} {i : Fin m} (h : e ∈ cyclePage z i) :
      e ⊆ Finset.univ.map z := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have sub : e ⊆ cycleEdge z₁ i₁ := by
    intro v hv
    by_contra hn
    exact Finset.disjoint_left.mp hd
      (Finset.mem_sdiff.mpr ⟨subset_vertices h₁ hv, hn⟩)
      (Finset.mem_sdiff.mpr ⟨subset_vertices h₂ hv, he ▸ hn⟩)
  have hfour : e.card = 4 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h₁).2
    exact card_cycleEdge hm z₁ j
  exact (Finset.mem_erase.mp h₁).1
    (Finset.eq_of_subset_of_card_le sub (by rw [hfour, card_cycleEdge hm]))

end AntiRamsey
