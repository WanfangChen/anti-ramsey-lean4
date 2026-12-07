import AntiRamsey.InteriorStatements
import AntiRamsey.LinkStability
import AntiRamsey.BestPartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Counting and estimates for Claim 4.4. -/

namespace AntiRamsey

open Finset

variable {V : Type*} [DecidableEq V]

theorem uniform_vertexLink {G : Hypergraph V} {r : ℕ} (hG : Uniform (r + 1) G)
    (v : V) : Uniform r (vertexLink G v) := by
  intro s hs
  obtain ⟨hv, hg⟩ := mem_vertexLink_iff.mp hs
  have h := hG _ hg
  rw [card_insert_of_notMem hv] at h
  omega

/-- The graph whose old edges have been filled in and whose link is unchanged. -/
def filledOldEdges [Fintype V] (R : Hypergraph V) (X : Finset V) (v : V) : Hypergraph V :=
  ((oddTemplate X).filter fun e => v ∉ e) ∪ (R.filter fun e => v ∈ e)

theorem filledOldEdges_away [Fintype V] (R : Hypergraph V) (X : Finset V) (v : V) :
    (filledOldEdges R X v).filter (fun e => v ∉ e) = (oddTemplate X).filter (fun e => v ∉ e) := by
  ext e
  simp only [filledOldEdges, mem_filter, mem_union]
  tauto

theorem vertexLink_filledOldEdges [Fintype V] (R : Hypergraph V) (X : Finset V) (v : V) :
    vertexLink (filledOldEdges R X v) v = vertexLink R v := by
  ext s
  simp [mem_vertexLink_iff, filledOldEdges]

theorem uniform_filledOldEdges [Fintype V] (R : Hypergraph V) (X : Finset V) (v : V)
    (hR : Uniform 4 R) : Uniform 4 (filledOldEdges R X v) := by
  intro e he
  simp only [filledOldEdges, mem_union, mem_filter] at he
  rcases he with ⟨he, _⟩ | ⟨he, _⟩
  · exact mem_completeEdges.mp (mem_filter.mp he).1
  · exact hR e he

theorem filledOldEdges_mem_old_of_missing [Fintype V] {R : Hypergraph V} {X : Finset V}
    {v : V} {e : Finset V} (he : e ∈ filledOldEdges R X v) (hR : e ∉ R) :
    e ∈ oddTemplate X ∧ v ∉ e := by
  rcases mem_union.mp he with h | h
  · exact mem_filter.mp h
  · exact (hR (mem_filter.mp h).1).elim

private theorem orbit_back {m : ℕ} (hm : 5 ≤ m) (i : Fin m) {d : ℕ} (hd : d < 4) :
    cyclicIndex (cyclicIndex i (m - d)) d = i := by
  rw [cyclicIndex_add, show m - d + d = m by omega]
  apply Fin.ext
  simp [cyclicIndex, Nat.mod_eq_of_lt i.isLt]

private theorem distinct_back {m : ℕ} (hm : 5 ≤ m) (i : Fin m) :
    Set.InjOn (fun d : ℕ => cyclicIndex i (m - d)) (↑(range 4) : Set ℕ) := by
  intro a ha b hb heq
  have hal := mem_range.mp ha
  have hbl := mem_range.mp hb
  have h : cyclicIndex i ((m - a) % m) = cyclicIndex i ((m - b) % m) := by
    simpa only [cyclicIndex, Nat.add_mod_mod] using heq
  have := offset_eq i (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
  by_cases haz : a = 0
  · rw [haz, Nat.sub_zero, Nat.mod_self] at this
    by_cases hbz : b = 0
    · omega
    · rw [Nat.mod_eq_of_lt (show m - b < m by omega)] at this
      omega
  · by_cases hbz : b = 0
    · rw [hbz, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (show m - a < m by omega)] at this
      omega
    · rw [Nat.mod_eq_of_lt (show m - a < m by omega),
        Nat.mod_eq_of_lt (show m - b < m by omega)] at this
      omega

/-- If v lies in the cycle, at least four cycle edges contain v. -/
theorem four_le_card_cycle_incident {m : ℕ} (hm : 5 ≤ m) (z : Fin m ↪ V)
    (i : Fin m) : 4 ≤ ((cycleEdges z).filter fun e => z i ∈ e).card := by
  let starts := (range 4).image fun d => cyclicIndex i (m - d)
  let edges := starts.image (cycleEdge z)
  have hStarts : starts.card = 4 := by
    rw [card_image_of_injOn (distinct_back hm i), card_range]
  have hEdges : edges.card = 4 := by
    rw [card_image_of_injective _ (cycleEdge_injective hm z), hStarts]
  rw [← hEdges]
  apply card_le_card
  intro e he
  obtain ⟨j, hj, rfl⟩ := mem_image.mp he
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hj
  refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
  refine mem_map.mpr ⟨i, mem_windowVertices.mpr ⟨d, mem_range.mp hd, orbit_back hm i (mem_range.mp hd)⟩, rfl⟩

/-- If exactly three page edges contain v, its omitted edge also contains v. -/
theorem mem_omitted_of_three_incident {m : ℕ} (hm : 5 ≤ m) (z : Fin m ↪ V)
    (i : Fin m) (v : V) (h : ((cyclePage z i).filter fun e => v ∈ e).card = 3) :
    v ∈ cycleEdge z i := by
  have hNE : ((cyclePage z i).filter fun e => v ∈ e).Nonempty := card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hNE
  obtain ⟨j, _, hej⟩ := mem_image.mp (mem_erase.mp (mem_filter.mp he).1).2
  obtain ⟨a, _, ha⟩ := mem_map.mp (hej ▸ (mem_filter.mp he).2)
  subst v
  have h4 := four_le_card_cycle_incident hm z a
  by_contra hn
  have hsub : ((cycleEdges z).filter fun e => z a ∈ e) ⊆ (cyclePage z i).filter (fun e => z a ∈ e) := by
    intro f hf
    obtain ⟨hf, ha⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun hEq => hn (hEq ▸ ha), hf⟩, ha⟩
  have hcard := card_le_card hsub
  omega

/-- A cover of a finite family by one exceptional set and uniformly bounded fibers. -/
private theorem card_le_add_mul_of_cover {A B : Type*} [DecidableEq A]
    (s base : Finset A) (keys : Finset B) (fiber : B → Finset A) (bound : ℕ)
    (hc : s ⊆ base ∪ keys.biUnion fiber)
    (hf : ∀ b ∈ keys, (fiber b).card ≤ bound) :
    s.card ≤ base.card + keys.card * bound := by
  exact (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ hf) _))

/-- Bound a set of potential pages through v by those with no missing edges and
by the fibers of the old template edges that are missing from R. -/
theorem card_potential_pages_through_vertex_le [Fintype V] {m : ℕ} (hm : 5 ≤ m)
    (v : V) (R T : Hypergraph V) (hfree : TwoPageFree m R) (hT : Uniform 4 T)
    (copies : Finset ((Fin m ↪ V) × Fin m))
    (homit : ∀ p ∈ copies, v ∈ cycleEdge p.1 p.2)
    (hbroken : ∀ p ∈ copies, ∀ e ∈ cyclePage p.1 p.2, e ∉ R → e ∈ T ∧ v ∉ e) :
    copies.card ≤ (m - 4) * (m ^ m * m) * Fintype.card V ^ (m - 2) +
      (T \ R).card * ((m ^ 5 * m) * Fintype.card V ^ (m - 5)) := by
  classical
  let clean := copies.filter fun p => cyclePage p.1 p.2 ⊆ R
  let missing := (T \ R).filter fun e => v ∉ e
  let through (e : Finset V) := copies.filter fun p => e ∈ cyclePage p.1 p.2
  let bound := (m ^ 5 * m) * Fintype.card V ^ (m - 5)
  have hClean : clean.card ≤ (m - 4) * (m ^ m * m) * Fintype.card V ^ (m - 2) := by
    have hspec : ∀ p ∈ clean, cyclePage p.1 p.2 ⊆ R ∧
        univ.map p.1 ⊆ (univ : Finset V) ∧ ({v} : Finset V) ⊆ cycleEdge p.1 p.2 := by
      intro p hp
      obtain ⟨hp, hpR⟩ := mem_filter.mp hp
      exact ⟨hpR, subset_univ _, singleton_subset_iff.mpr (homit p hp)⟩
    simpa only [card_univ, card_singleton, show m - 1 - 1 = m - 2 by omega] using
      card_page_labels_le_pow hm (univ : Finset V) {v} (by simp) R hfree clean hspec
  have hCover : copies ⊆ clean ∪ missing.biUnion through := by
    intro p hp
    by_cases h : cyclePage p.1 p.2 ⊆ R
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
    · obtain ⟨e, he, hn⟩ := not_subset.mp h
      obtain ⟨heT, heOld⟩ := hbroken p hp e he hn
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨heT, hn⟩, heOld⟩, mem_filter.mpr ⟨hp, he⟩⟩)
  have hFiber : ∀ e ∈ missing, (through e).card ≤ bound := by
    intro e he
    obtain ⟨heMiss, heOld⟩ := mem_filter.mp he
    apply card_labels_through_vertex_and_edge_le m v e (hT e (mem_sdiff.mp heMiss).1) heOld
    intro p hp
    obtain ⟨hp, hpPage⟩ := mem_filter.mp hp
    have hv := homit p hp
    exact ⟨map_subset_map.mpr (subset_univ (windowVertices p.2)) hv, hpPage⟩
  exact (card_le_add_mul_of_cover copies clean missing through bound hCover hFiber).trans
    (Nat.add_le_add hClean (Nat.mul_le_mul_right _ (card_filter_le (T \ R) (fun e => v ∉ e))))

private theorem linkPatternEdges_card : linkPatternEdges.card = 3 := by decide

private theorem linkPatternEdges_covers :
    ∀ i : Fin 5, ∃ e ∈ linkPatternEdges, i ∈ e := by decide

noncomputable def pageCompletions [Fintype V] (m : ℕ) (G : Hypergraph V)
    (v : V) (f : Fin 5 ↪ V) : Finset ((Fin m ↪ V) × Fin m) := by
  classical
  exact univ.filter fun p =>
    cyclePage p.1 p.2 ⊆ G ∧
      (cyclePage p.1 p.2).filter (fun e => v ∈ e) = (copyEdges f linkPatternEdges).image (insert v)

theorem mem_pageCompletions [Fintype V] {m : ℕ} {G : Hypergraph V} {v : V}
    {f : Fin 5 ↪ V} {p : (Fin m ↪ V) × Fin m} :
    p ∈ pageCompletions m G v f ↔ cyclePage p.1 p.2 ⊆ G ∧
      (cyclePage p.1 p.2).filter (fun e => v ∈ e) = (copyEdges f linkPatternEdges).image (insert v) := by
  classical
  simp [pageCompletions]

theorem card_pageCompletions [Fintype V] (m : ℕ) (G : Hypergraph V) (v : V)
    (f : Fin 5 ↪ V) :
    (pageCompletions m G v f).card = localPageCompletionCount m G v f := rfl

private theorem prescribed_incident_card {G : Hypergraph V} {v : V} {f : Fin 5 ↪ V}
    (hf : copyEdges f linkPatternEdges ⊆ vertexLink G v) :
    ((copyEdges f linkPatternEdges).image (insert v)).card = 3 := by
  have hinj : Set.InjOn (insert v) (↑(copyEdges f linkPatternEdges) : Set (Finset V)) := by
    intro s hs t ht h
    have hns := (mem_vertexLink_iff.mp (hf hs)).1
    have hnt := (mem_vertexLink_iff.mp (hf ht)).1
    simpa only [erase_insert hns, erase_insert hnt] using congrArg (fun e => e.erase v) h
  rw [card_image_of_injOn hinj]
  change (linkPatternEdges.map _).card = 3
  rw [card_map, linkPatternEdges_card]

/-- The five labeled points are exactly the vertices other than v in the three
retained edges through v. -/
private theorem prescribed_incident_support {G : Hypergraph V} {v : V} {f : Fin 5 ↪ V}
    (hf : copyEdges f linkPatternEdges ⊆ vertexLink G v) :
    (((copyEdges f linkPatternEdges).image (insert v)).biUnion fun e => e.erase v) =
      univ.map f := by
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    have hn := (mem_vertexLink_iff.mp (hf ht)).1
    rw [erase_insert hn] at hx
    obtain ⟨s, _, rfl⟩ := mem_map.mp ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨s, hs, hi⟩ := linkPatternEdges_covers i
    have hsm : s.map f ∈ copyEdges f linkPatternEdges := mem_map.mpr ⟨s, hs, rfl⟩
    have hn := (mem_vertexLink_iff.mp (hf hsm)).1
    exact mem_biUnion.mpr ⟨insert v (s.map f), mem_image_of_mem _ hsm, by
      rw [erase_insert hn]
      exact mem_map.mpr ⟨i, hi, rfl⟩⟩

private theorem card_embeddings_with_support_le {r : ℕ} (S : Finset V)
    (embeddings : Finset (Fin r ↪ V)) (h : ∀ f ∈ embeddings, univ.map f ⊆ S) :
    embeddings.card ≤ S.card ^ r := by
  let encode (f : ↥embeddings) (i : Fin r) : ↥S :=
    ⟨f.val i, h f.val f.property (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
  have hinj : Function.Injective encode := by
    intro f g heq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg (fun a : Fin r → ↥S => (a i).val) heq
  calc
    embeddings.card = (embeddings.attach.image encode).card := by
      rw [card_image_of_injective _ hinj, card_attach]
    _ ≤ S.card ^ r := by
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
        card_le_univ (embeddings.attach.image encode)

/-- At most (5^5) embeddings of the link configuration can be assigned to one
labeled page. -/
theorem card_page_completion_fiber_le [Fintype V] {m : ℕ} (G : Hypergraph V) (v : V)
    (patterns : Finset (Fin 5 ↪ V)) (p : (Fin m ↪ V) × Fin m)
    (hpatterns : ∀ f ∈ patterns, copyEdges f linkPatternEdges ⊆ vertexLink G v) :
    (patterns.filter fun f => p ∈ pageCompletions m G v f).card ≤ 5 ^ 5 := by
  classical
  let fiber := patterns.filter fun f => p ∈ pageCompletions m G v f
  let support := ((cyclePage p.1 p.2).filter (fun e => v ∈ e)).biUnion (fun e => e.erase v)
  have hsupport (f : Fin 5 ↪ V) (hf : f ∈ fiber) : support = univ.map f := by
    obtain ⟨hf, hp⟩ := mem_filter.mp hf
    exact (congrArg (fun H : Hypergraph V => H.biUnion (fun e => e.erase v))
      (mem_pageCompletions.mp hp).2).trans (prescribed_incident_support (hpatterns f hf))
  change fiber.card ≤ 5 ^ 5
  by_cases h : fiber.Nonempty
  · obtain ⟨f, hf⟩ := h
    have hcard : support.card = 5 := by rw [hsupport f hf, card_map, card_univ, Fintype.card_fin]
    simpa only [hcard] using
      card_embeddings_with_support_le support fiber (fun g hg => (hsupport g hg).ge)
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Sum the local completion counts, allowing the bounded multiplicity of
configurations on a single page. -/
theorem sum_pageCompletions_le [Fintype V] {m : ℕ} (G : Hypergraph V) (v : V)
    (patterns : Finset (Fin 5 ↪ V))
    (hpatterns : ∀ f ∈ patterns, copyEdges f linkPatternEdges ⊆ vertexLink G v) :
    (∑ f ∈ patterns, (pageCompletions m G v f).card) ≤
      (patterns.biUnion (pageCompletions m G v)).card * 5 ^ 5 := by
  classical
  let pairs := patterns.sigma (fun f => pageCompletions m G v f)
  let pages := patterns.biUnion (pageCompletions m G v)
  have hkey (a : (Σ _ : Fin 5 ↪ V, (Fin m ↪ V) × Fin m)) (ha : a ∈ pairs) : a.2 ∈ pages := by
    exact mem_biUnion.mpr ⟨a.1, (mem_sigma.mp ha).1, (mem_sigma.mp ha).2⟩
  have hfiber (p : (Fin m ↪ V) × Fin m) (_ : p ∈ pages) :
      (pairs.filter (fun a => a.2 = p)).card ≤ 5 ^ 5 := by
    let over := pairs.filter (fun a => a.2 = p)
    have himage : over.image Sigma.fst ⊆ patterns.filter (fun f => p ∈ pageCompletions m G v f) := by
      intro f hf
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
      obtain ⟨ha, hap⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_sigma.mp ha).1, hap ▸ (mem_sigma.mp ha).2⟩
    have hinj : Set.InjOn Sigma.fst (↑over : Set (Σ _ : Fin 5 ↪ V, (Fin m ↪ V) × Fin m)) := by
      intro a ha b hb heq
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      have h₂ := ha'.trans hb'.symm
      cases a
      cases b
      cases heq
      cases h₂
      rfl
    change over.card ≤ 5 ^ 5
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himage).trans (card_page_completion_fiber_le G v patterns p hpatterns)
  have h := card_le_mul_of_fibers_le pairs pages Sigma.snd (5 ^ 5) hkey hfiber
  simpa only [pairs, pages, card_sigma] using h

/-- Double-count the labeled pages in the graph formed by restoring the old
template edges. The local extension lower bound may then be compared with
the total number of available pages. -/
theorem coloredLinkCopyCount_mul_le {n m : ℕ} (hm : 5 ≤ m)
    (R : Hypergraph (Fin n)) (X : Finset (Fin n)) (v : Fin n) (p : Fin 4)
    (hfree : TwoPageFree m R) (lower : ℝ)
    (hlower : ∀ f : Fin 5 ↪ Fin n, TwoColoredLinkCopy p X (vertexLink R v) f →
      lower ≤ (localPageCompletionCount m (filledOldEdges R X v) v f : ℝ)) :
    (coloredLinkCopyCount p X (vertexLink R v) : ℝ) * lower ≤
      (5 : ℝ)^5 * (((m - 4 : ℕ) : ℝ) * (m ^ m * m : ℕ) * (n : ℝ) ^ (m - 2) +
        ((oddTemplate X \ R).card : ℝ) * (m ^ 5 * m : ℕ) * (n : ℝ) ^ (m - 5)) := by
  classical
  let G := filledOldEdges R X v
  let patterns := univ.filter (TwoColoredLinkCopy p X (vertexLink R v))
  let pages := patterns.biUnion (pageCompletions m G v)
  have hpatterns (f : Fin 5 ↪ Fin n) (hf : f ∈ patterns) :
      copyEdges f linkPatternEdges ⊆ vertexLink G v := by
    rw [vertexLink_filledOldEdges]
    exact (mem_filter.mp hf).2.1
  have hpageBound : pages.card ≤ (m - 4) * (m ^ m * m) * n ^ (m - 2) +
      (oddTemplate X \ R).card * ((m ^ 5 * m) * n ^ (m - 5)) := by
    have hT : Uniform 4 (oddTemplate X) := fun e he => mem_completeEdges.mp (mem_filter.mp he).1
    have homit (q : (Fin m ↪ Fin n) × Fin m) (hq : q ∈ pages) :
        v ∈ cycleEdge q.1 q.2 := by
      obtain ⟨f, hf, hq⟩ := mem_biUnion.mp hq
      have hcard := congrArg Finset.card (mem_pageCompletions.mp hq).2
      rw [prescribed_incident_card (hpatterns f hf)] at hcard
      exact mem_omitted_of_three_incident hm q.1 q.2 v hcard
    have hbroken (q : (Fin m ↪ Fin n) × Fin m) (hq : q ∈ pages) (e : Finset (Fin n))
        (he : e ∈ cyclePage q.1 q.2) (heR : e ∉ R) : e ∈ oddTemplate X ∧ v ∉ e := by
      obtain ⟨_, _, hq⟩ := mem_biUnion.mp hq
      exact filledOldEdges_mem_old_of_missing ((mem_pageCompletions.mp hq).1 he) heR
    simpa only [Fintype.card_fin] using
      card_potential_pages_through_vertex_le hm v R (oddTemplate X) hfree hT pages homit hbroken
  have hsum : (∑ f ∈ patterns, (pageCompletions m G v f).card) ≤ pages.card * 5 ^ 5 :=
    sum_pageCompletions_le G v patterns hpatterns
  have hl : (patterns.card : ℝ) * lower ≤
      ∑ f ∈ patterns, ((pageCompletions m G v f).card : ℝ) := by
    calc
      _ = ∑ _ ∈ patterns, lower := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun f hf => by
        rw [card_pageCompletions]
        exact hlower f (mem_filter.mp hf).2
  have htotal := hsum.trans (Nat.mul_le_mul_right (5 ^ 5) hpageBound)
  have htotalReal : (↑(∑ f ∈ patterns, (pageCompletions m G v f).card) : ℝ) ≤
      (((m - 4) * (m ^ m * m) * n ^ (m - 2) +
        (oddTemplate X \ R).card * ((m ^ 5 * m) * n ^ (m - 5))) * 5 ^ 5 : ℕ) := by
    exact_mod_cast htotal
  push_cast at htotalReal
  change (patterns.card : ℝ) * lower ≤ _
  exact hl.trans (htotalReal.trans_eq (by push_cast; ring))

private theorem sparse_of_count_bound {m : ℕ} (hm : 6 ≤ m) {n c ζ A B M N : ℝ}
    (hn : 0 < n) (hc : 0 < c)
    (hA : A ≤ (ζ * c / 2) * n) (hB : B * M ≤ (ζ * c / 2) * n ^ 4)
    (hcount : N * (c * n ^ (m - 6)) ≤ A * n ^ (m - 2) + B * M * n ^ (m - 5)) :
    N ≤ ζ * n ^ 5 := by
  have hn₀ := le_of_lt hn
  have h4 : m - 2 = (m - 6) + 4 := by omega
  have h1 : m - 5 = (m - 6) + 1 := by omega
  apply (mul_le_mul_iff_of_pos_right (show 0 < c * n ^ (m - 6) by positivity)).mp
  calc
    _ ≤ _ := hcount
    _ = (A * n ^ 4 + B * M * n) * n ^ (m - 6) := by
      rw [h4, h1, pow_add, pow_add]
      ring
    _ ≤ (((ζ * c / 2) * n) * n ^ 4 + ((ζ * c / 2) * n ^ 4) * n) * n ^ (m - 6) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
          (mul_le_mul_of_nonneg_right hB hn₀)) (by positivity)
    _ = _ := by ring

private theorem balanced_for_extension {n : ℕ} (hn : 12 ≤ n) (X : Finset (Fin n))
    (h : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ (n : ℝ) / 6) :
    n ≤ 3 * X.card ∧ n ≤ 3 * (n - X.card - 1) := by
  have hnℝ : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : X.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ X
  have hleft : (n : ℝ) ≤ 3 * (X.card : ℝ) := by linarith [(abs_le.mp h).1]
  have hright : (n : ℝ) ≤ 3 * ((n : ℝ) - (X.card : ℝ) - 1) := by
    linarith [(abs_le.mp h).2]
  have hsubR : (1 : ℝ) ≤ (n : ℝ) - (X.card : ℝ) := by linarith
  have hsub : 1 ≤ n - X.card := by
    rw [← Nat.cast_sub hx] at hsubR
    exact_mod_cast hsubR
  rw [← Nat.cast_sub hx, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hsub] at hright
  exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩

/-- A small number of old missing edges and two-page-freeness force few
copies of each of the four configurations in a vertex link. -/
theorem few_coloredLinkCopies_of_local_extension (hExt : CHLZZLocalExtension)
    {k : ℕ} (hk : 1 ≤ k) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (R : Hypergraph (Fin n)) (X : Finset (Fin n)) (v : Fin n), Uniform 4 R →
        TwoPageFree (cycleLength k) R → v ∉ X →
        |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ (n : ℝ) / 6 →
        ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ) ^ 4 →
        ∀ p, (coloredLinkCopyCount p X (vertexLink R v) : ℝ) ≤ ζ * (n : ℝ) ^ 5 := by
  obtain ⟨c, hc, N₀, h₀⟩ := hExt k hk
  let m := cycleLength k
  have hm : 6 ≤ m := by unfold m cycleLength; omega
  let A : ℝ := (5 : ℝ)^5 * ((m - 4 : ℕ) : ℝ) * (m ^ m * m : ℕ)
  let B : ℝ := (5 : ℝ)^5 * (m ^ 5 * m : ℕ)
  have hB : 0 < B := by
    unfold B
    have hm₀ : 0 < m := by omega
    positivity
  let θ := ζ * c / 2
  have hθ : 0 < θ := by unfold θ; positivity
  let δ := θ / B
  have hδ : 0 < δ := div_pos hθ hB
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (A / θ)
  refine ⟨δ, hδ, max 12 (max N₀ N₁), ?_⟩
  intro n hn R X v hR hfree hv hbalance hmissing p
  have hn₀ : N₀ ≤ n := by omega
  have hn₁ : N₁ ≤ n := by omega
  have hn12 : 12 ≤ n := by omega
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hx, hx'⟩ := balanced_for_extension hn12 X hbalance
  have hlocal (f : Fin 5 ↪ Fin n) (hf : TwoColoredLinkCopy p X (vertexLink R v) f) :
      c * (n : ℝ)^(m - 6) ≤ (localPageCompletionCount m (filledOldEdges R X v) v f : ℝ) := by
    apply h₀ n hn₀ (filledOldEdges R X v) v X (uniform_filledOldEdges R X v hR) hv hx hx'
      (filledOldEdges_away R X v) p f
    rwa [vertexLink_filledOldEdges]
  have hcount := coloredLinkCopyCount_mul_le (m := m) (by omega) R X v p hfree _ hlocal
  have ha : A ≤ θ * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (hN₁.trans (by exact_mod_cast hn₁))
  have hb : B * ((oddTemplate X \ R).card : ℝ) ≤ θ * (n : ℝ) ^ 4 := by
    calc
      _ ≤ B * (δ * (n : ℝ)^4) := mul_le_mul_of_nonneg_left hmissing (le_of_lt hB)
      _ = θ * (n : ℝ)^4 := by
        rw [← mul_assoc]
        congr 1
        exact mul_div_cancel₀ θ hB.ne'
  apply sparse_of_count_bound hm hnℝ hc ha hb
  simpa only [A, B, mul_add, mul_assoc, mul_left_comm] using hcount

private theorem oddTemplate_compl_eq [Fintype V] (X : Finset V) :
    oddTemplate Xᶜ = oddTemplate X := by
  ext e
  have hset : e ∩ Xᶜ = e \ X := by ext i; simp
  have hcard := card_sdiff_add_card_inter e X
  simp only [oddTemplate, parityTemplate, mem_filter, mem_completeEdges, partSize, hset]
  constructor <;> rintro ⟨hc, hp⟩ <;> exact ⟨hc, by omega⟩

private theorem symmDiffCard_filter_away_le (L Q : Hypergraph V) (v : V)
    (hL : ∀ e ∈ L, v ∉ e) :
    symmDiffCard L (Q.filter fun e => v ∉ e) ≤ symmDiffCard L Q := by
  have h₁ : L \ (Q.filter fun e => v ∉ e) ⊆ L \ Q := by
    intro e he
    obtain ⟨heL, hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨heL, fun heQ => hn (mem_filter.mpr ⟨heQ, hL e heL⟩)⟩
  have h₂ : (Q.filter fun e => v ∉ e) \ L ⊆ Q \ L := by
    intro e he
    obtain ⟨heQ, hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨(mem_filter.mp heQ).1, hn⟩
  exact Nat.add_le_add (card_le_card h₁) (card_le_card h₂)

private theorem pow_cube_le_mul_choose {n q : ℕ} (h : n ≤ 4 * (q + 1 - 3)) :
    (n : ℝ)^3 ≤ 384 * (q.choose 3 : ℝ) := by
  have hchoose := Nat.pow_le_choose (α := ℝ) 3 q
  norm_num [show Nat.factorial 3 = 6 by decide] at hchoose
  have hp : (n : ℝ) ≤ 4 * ((q + 1 - 3 : ℕ) : ℝ) := by exact_mod_cast h
  calc
    _ ≤ (4 * ((q + 1 - 3 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hp 3
    _ = 64 * ((q + 1 - 3 : ℕ) : ℝ) ^ 3 := by ring
    _ ≤ _ := by linarith

private theorem evenLinkClass_large {n : ℕ} (hn : 24 ≤ n) (X : Finset (Fin n))
    (v : Fin n) (hv : v ∉ X) (hb : n ≤ 3 * (n - X.card - 1)) :
    (n : ℝ)^3 ≤ 384 * ((evenLinkClass X v).card : ℝ) := by
  let outside := Xᶜ.erase v
  have hV : v ∈ Xᶜ := mem_compl.mpr hv
  have hcard : outside.card = n - X.card - 1 := by
    simp only [outside, card_erase_of_mem hV, card_compl, Fintype.card_fin]
  have hps : outside.powersetCard 3 ⊆ evenLinkClass X v := by
    intro e he
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp he
    have hi : e ∩ X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (mem_compl.mp (mem_erase.mp (hsub (mem_inter.mp hi).1)).2) (mem_inter.mp hi).2
    exact mem_evenLinkClass.mpr ⟨hc, by simp [partSize, hi],
      fun hn => (mem_erase.mp (hsub hn)).1 rfl⟩
  have hchoose : outside.card.choose 3 ≤ (evenLinkClass X v).card := by
    rw [← card_powersetCard]
    exact card_le_card hps
  have hpow := pow_cube_le_mul_choose (n := n) (q := outside.card) (by omega)
  exact hpow.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) (by norm_num))

private theorem link_density_at_large_n {n : ℕ} (hn : 4 ≤ n) (α : ℝ)
    (hα : 0 < α) (hnα : 384 / α ≤ (n : ℝ))
    {R : Hypergraph (Fin n)} {v : Fin n}
    (hmin : templateBound n - templateBound (n - 1) ≤ degree R {v}) :
    (1 / 2 - α) * (n.choose 3 : ℝ) ≤ ((vertexLink R v).card : ℝ) := by
  have hp := pow_cube_le_mul_choose (n := n) (q := n) (by omega)
  have hchoose : (((n - 1).choose 2 : ℕ) : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast ((Nat.choose_le_pow (n - 1) 2).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) 2))
  have hpascal : n.choose 3 = (n - 1).choose 2 + (n - 1).choose 3 := by
    cases n with
    | zero => omega
    | succ n => simpa only [Nat.succ_sub_one] using Nat.choose_succ_succ n 2
  have hpascalℝ : (n.choose 3 : ℝ) = ((n - 1).choose 2 : ℝ) + ((n - 1).choose 3 : ℝ) := by
    exact_mod_cast hpascal
  have hnα' : (384 : ℝ) ≤ (n : ℝ) * α := (div_le_iff₀ hα).mp hnα
  have hgap : (n : ℝ)^2 ≤ α * (n.choose 3 : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hnα' (show 0 ≤ (n : ℝ)^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hp (le_of_lt hα)
    nlinarith only [h₁, h₂]
  have hmindeg := BestPartition.vertexLink_density_of_min_degree hmin
  linarith [hgap, hchoose, hpascalℝ]

/-- Claim 4.4 follows from the local extension and three-graph link stability
inputs. We keep the vertex v as an isolated point in its link and account for
the difference between the two ambient binomial coefficients. -/
theorem vertexDegreeStability_of_link_inputs (hExt : CHLZZLocalExtension)
    (hLink : CHLZZLinkStability) {k : ℕ} (hk : 1 ≤ k) :
    VertexDegreeStability k := by
  intro ε hε
  let ξ : ℝ := min ε (1 / 1000)
  have hξ : 0 < ξ := lt_min hε (by norm_num)
  have hξε : ξ ≤ ε := min_le_left _ _
  have hξsmall : ξ ≤ (1 / 1000 : ℝ) := min_le_right _ _
  obtain ⟨α₀, ζ, hα₀, hζ, N₀, h₀⟩ := hLink ξ hξ
  obtain ⟨δ, hδ, N₁, h₁⟩ := few_coloredLinkCopies_of_local_extension hExt hk ζ hζ
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (384 / α₀)
  let α : ℝ := min α₀ (1 / 6)
  have hα : 0 < α := lt_min hα₀ (by norm_num)
  have hαsmall : α ≤ (1 / 6 : ℝ) := min_le_right _ _
  have hαle : α ≤ α₀ := min_le_left _ _
  refine ⟨α, δ, hα, hαsmall, hδ, max 24 (max N₀ (max N₁ N₂)), ?_⟩
  intro n hn R X hR _ hfree hmax hmin hbal hmissing v
  have hn24 : 24 ≤ n := by omega
  have hn₀ : N₀ ≤ n := by omega
  have hn₁ : N₁ ≤ n := by omega
  have hn₂ : N₂ ≤ n := by omega
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hvertex (Y : Finset (Fin n)) (hv : v ∉ Y) (hmaxY : BestPartition.MaximizesOverlap R Y)
      (hbalY : |(Y.card : ℝ) - ((n : ℝ) - (Y.card : ℝ))| ≤ (α / 2) * n)
      (hmissingY : ((oddTemplate Y \ R).card : ℝ) ≤ δ * (n : ℝ)^4) :
      (degree (oddTemplate Y \ R) {v} : ℝ) + (degree (R \ oddTemplate Y) {v} : ℝ) ≤
        ε * (n : ℝ)^3 := by
    have hbalance : |(Y.card : ℝ) - ((n : ℝ) - (Y.card : ℝ))| ≤ (n : ℝ) / 6 := by
      have hh := mul_le_mul_of_nonneg_right hαsmall hnℝ.le
      nlinarith only [hbalY, hh, mul_nonneg hα.le hnℝ.le]
    have hbalance' : |(Y.card : ℝ) - ((n : ℝ) - (Y.card : ℝ))| ≤ α₀ * n := by
      apply hbalY.trans
      exact mul_le_mul_of_nonneg_right (by linarith) hnℝ.le
    have hdense : (1 / 2 - α₀) * (n.choose 3 : ℝ) ≤ ((vertexLink R v).card : ℝ) :=
      link_density_at_large_n (by omega) α₀ hα₀ (hN₂.trans (by exact_mod_cast hn₂)) (hmin v)
    have hsparse := h₁ n hn₁ R Y v hR hfree hv hbalance hmissingY
    have hclose := h₀ n hn₀ (vertexLink R v) Y
      (uniform_vertexLink (r := 3) hR v) hbalance' hdense hsparse
    let bound := ⌊ξ * (n : ℝ)^3⌋₊
    have hbound : (bound : ℝ) ≤ ξ * (n : ℝ)^3 := Nat.floor_le (by positivity)
    have havoids (s : Finset (Fin n)) (hs : s ∈ vertexLink R v) : v ∉ s :=
      (mem_vertexLink_iff.mp hs).1
    have hproj :
        min (symmDiffCard (vertexLink R v) (oddLinkClass Y v))
          (symmDiffCard (vertexLink R v) (evenLinkClass Y v)) ≤ bound :=
      (min_le_min (symmDiffCard_filter_away_le _ _ v havoids)
        (symmDiffCard_filter_away_le _ _ v havoids)).trans (Nat.le_floor (by
          rw [Nat.cast_min]
          exact hclose))
    have hlarge := evenLinkClass_large hn24 Y v hv
      (balanced_for_extension (by omega) Y hbalance).2
    have hboundlt : bound < (evenLinkClass Y v).card := by
      have hreal : (bound : ℝ) < ((evenLinkClass Y v).card : ℝ) := calc
        _ ≤ ξ * (n : ℝ)^3 := hbound
        _ < (1 / 384 : ℝ) * (n : ℝ)^3 :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ ≤ _ := by linarith only [hlarge]
      exact_mod_cast hreal
    have hdegree := degree_stability_of_link_close R hv bound hmaxY hboundlt hproj
    calc
      _ ≤ (bound : ℝ) := by exact_mod_cast hdegree
      _ ≤ ξ * (n : ℝ)^3 := hbound
      _ ≤ _ := mul_le_mul_of_nonneg_right hξε (by positivity)
  by_cases hv : v ∈ X
  · have hX : X.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ X
    have hbal' : |(Xᶜ.card : ℝ) - ((n : ℝ) - (Xᶜ.card : ℝ))| ≤ (α / 2) * n := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub hX]
      rw [show (n : ℝ) - X.card - ((n : ℝ) - ((n : ℝ) - X.card)) =
        -((X.card : ℝ) - ((n : ℝ) - X.card)) by ring, abs_neg]
      exact hbal
    have hmax' : BestPartition.MaximizesOverlap R Xᶜ := by
      simpa only [BestPartition.MaximizesOverlap, oddTemplate_compl_eq] using hmax
    have hmissing' : ((oddTemplate Xᶜ \ R).card : ℝ) ≤ δ * (n : ℝ)^4 := by
      simpa only [oddTemplate_compl_eq] using hmissing
    simpa only [oddTemplate_compl_eq] using hvertex Xᶜ (by simpa using hv) hmax' hbal' hmissing'
  · exact hvertex X hv hmax hbal hmissing

end AntiRamsey
