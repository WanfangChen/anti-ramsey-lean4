import AntiRamsey.ExternalStatements
import AntiRamsey.Intersecting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite identities used in the vertex-degree stability argument (Claim 4.4). -/

namespace AntiRamsey

open Finset

variable {V : Type*} [DecidableEq V]

theorem sum_vertex_degrees_eq [Fintype V] (r : ℕ) (H : Hypergraph V)
    (hH : Uniform r H) : ∑ v : V, degree H {v} = H.card * r := by
  classical
  have degree_indicator (v : V) :
      degree H {v} = ∑ e ∈ H, if v ∈ e then 1 else 0 := by
    simp only [degree, singleton_subset_iff, card_filter]
  have edge_indicator (e : Finset V) :
      ∑ v : V, (if v ∈ e then 1 else 0) = e.card := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  simp only [degree_indicator]
  rw [sum_comm]
  simp only [edge_indicator]
  exact sum_const_nat hH

@[simp] theorem mem_vertexLink_iff {H : Hypergraph V} {v : V} {s : Finset V} :
    s ∈ vertexLink H v ↔ v ∉ s ∧ insert v s ∈ H := by
  constructor
  · intro hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    obtain ⟨heH, heV⟩ := mem_filter.mp he
    exact ⟨notMem_erase _ _, by simpa [insert_erase heV]⟩
  · rintro ⟨hv, hH⟩
    exact mem_image.mpr ⟨insert v s, mem_filter.mpr ⟨hH, mem_insert_self _ _⟩,
      erase_insert hv⟩

theorem vertexLink_sdiff (G H : Hypergraph V) (v : V) :
    vertexLink (G \ H) v = vertexLink G v \ vertexLink H v := by
  ext s
  simp only [mem_vertexLink_iff, mem_sdiff]
  tauto

theorem vertexLink_inter (G H : Hypergraph V) (v : V) :
    vertexLink (G ∩ H) v = vertexLink G v ∩ vertexLink H v := by
  ext s
  simp only [mem_vertexLink_iff, mem_inter]
  tauto

theorem card_vertexLink_eq_degree (G : Hypergraph V) (v : V) :
    (vertexLink G v).card = degree G {v} := by
  rw [vertexLink, degree, card_image_of_injOn]
  · simp only [singleton_subset_iff]
  · intro e he f hf heq
    have hv₁ : v ∈ e := (mem_filter.mp he).2
    have hv₂ : v ∈ f := (mem_filter.mp hf).2
    simpa only [insert_erase hv₁, insert_erase hv₂] using congrArg (insert v) heq

theorem degree_discrepancy_eq_link_diff (R T : Hypergraph V) (v : V) :
    degree (T \ R) {v} + degree (R \ T) {v} =
      symmDiffCard (vertexLink R v) (vertexLink T v) := by
  rw [← card_vertexLink_eq_degree, ← card_vertexLink_eq_degree,
    vertexLink_sdiff, vertexLink_sdiff, symmDiffCard, Nat.add_comm]

/-- The odd and even parity classes of triples in the host with v removed. -/
def oddLinkClass [Fintype V] (X : Finset V) (v : V) : Hypergraph V :=
  (parityTemplate 3 X).filter (fun s => v ∉ s)

def evenLinkClass [Fintype V] (X : Finset V) (v : V) : Hypergraph V :=
  (completeEdges 3 \ parityTemplate 3 X).filter (fun s => v ∉ s)

@[simp] theorem mem_oddLinkClass [Fintype V] {X s : Finset V} {v : V} :
    s ∈ oddLinkClass X v ↔ s.card = 3 ∧ partSize X s % 2 = 1 ∧ v ∉ s := by
  simp [oddLinkClass, parityTemplate, and_assoc]

@[simp] theorem mem_evenLinkClass [Fintype V] {X s : Finset V} {v : V} :
    s ∈ evenLinkClass X v ↔ s.card = 3 ∧ partSize X s % 2 = 0 ∧ v ∉ s := by
  simp only [evenLinkClass, parityTemplate, mem_filter, mem_sdiff, mem_completeEdges]
  constructor
  · rintro ⟨⟨hc, hnot⟩, hv⟩
    have hn : partSize X s % 2 ≠ 1 := fun hp => hnot ⟨hc, hp⟩
    exact ⟨hc, by omega, hv⟩
  · rintro ⟨hc, hp, hv⟩
    exact ⟨⟨hc, fun hn => by omega⟩, hv⟩

theorem oddLinkClass_disjoint_evenLinkClass [Fintype V] (X : Finset V) (v : V) :
    Disjoint (oddLinkClass X v) (evenLinkClass X v) := by
  apply disjoint_left.mpr
  intro s ho he
  have h₁ := (mem_oddLinkClass.mp ho).2.1
  have h₂ := (mem_evenLinkClass.mp he).2.1
  omega

@[simp] private theorem mem_oddTemplate_iff [Fintype V] {X e : Finset V} :
    e ∈ oddTemplate X ↔ e.card = 4 ∧ partSize X e % 2 = 1 := by
  simp [oddTemplate, parityTemplate]

theorem vertexLink_oddTemplate_eq_odd [Fintype V] {X : Finset V} {v : V} (hv : v ∉ X) :
    vertexLink (oddTemplate X) v = oddLinkClass X v := by
  ext s
  simp only [mem_vertexLink_iff, mem_oddLinkClass, mem_oddTemplate_iff]
  by_cases hvs : v ∈ s
  · simp [hvs]
  · unfold partSize
    rw [insert_inter_of_notMem hv, card_insert_of_notMem hvs]
    have hCard : s.card + 1 = 4 ↔ s.card = 3 := by omega
    simp [hvs, hCard]

theorem vertexLink_oddTemplate_insert_eq_even [Fintype V] (X : Finset V) (v : V) :
    vertexLink (oddTemplate (insert v X)) v = evenLinkClass X v := by
  ext s
  simp only [mem_vertexLink_iff, mem_evenLinkClass, mem_oddTemplate_iff]
  by_cases hvs : v ∈ s
  · simp [hvs]
  · have hn : v ∉ s ∩ X := fun h => hvs (mem_inter.mp h).1
    unfold partSize
    rw [insert_inter_of_mem (mem_insert_self _ _), inter_insert_of_notMem hvs,
      card_insert_of_notMem hvs, card_insert_of_notMem hn]
    have hCard : s.card + 1 = 4 ↔ s.card = 3 := by omega
    have hParity : ((s ∩ X).card + 1) % 2 = 1 ↔ (s ∩ X).card % 2 = 0 := by omega
    simp [hvs, hCard, hParity]

theorem oddTemplate_away_insert [Fintype V] (X : Finset V) (v : V) :
    (oddTemplate (insert v X)).filter (fun e => v ∉ e) =
      (oddTemplate X).filter (fun e => v ∉ e) := by
  ext e
  simp only [mem_filter, mem_oddTemplate_iff]
  by_cases hv : v ∈ e
  · simp [hv]
  · simp [hv, partSize, inter_insert_of_notMem hv]

/-- If the partition is chosen to maximize the overlap with R, moving one
vertex cannot increase the overlap of its link with the template. -/
theorem link_overlap_ge_of_max [Fintype V] (R : Hypergraph V) {X : Finset V} {v : V}
    (hv : v ∉ X) (hmax : ∀ Y : Finset V, (R ∩ oddTemplate Y).card ≤ (R ∩ oddTemplate X).card) :
    (vertexLink R v ∩ evenLinkClass X v).card ≤ (vertexLink R v ∩ oddLinkClass X v).card := by
  have split (T : Hypergraph V) :
      (R ∩ T).card = (vertexLink R v ∩ vertexLink T v).card +
        ((R ∩ T).filter (fun e => v ∉ e)).card := by
    rw [← vertexLink_inter, card_vertexLink_eq_degree]
    simp only [degree, singleton_subset_iff]
    exact (card_filter_add_card_filter_not (s := R ∩ T) (fun e => v ∈ e)).symm
  have sameAway : ((R ∩ oddTemplate (insert v X)).filter (fun e => v ∉ e)) =
      ((R ∩ oddTemplate X).filter (fun e => v ∉ e)) := by
    ext e
    have hAway := congrArg (fun s : Hypergraph V => e ∈ s) (oddTemplate_away_insert X v)
    simp only [mem_filter, mem_inter] at *
    tauto
  have h := hmax (insert v X)
  rw [split, split, vertexLink_oddTemplate_eq_odd hv,
    vertexLink_oddTemplate_insert_eq_even, sameAway] at h
  exact Nat.le_of_add_le_add_right h

/-- Select the correct parity class from link stability using maximal overlap.
The bound does not require any lower bound on the size of the preferred class. -/
theorem near_preferred_of_overlap {W : Type*} [DecidableEq W]
    (L O E : Finset (Finset W)) (bound : ℕ)
    (hdisj : Disjoint O E) (hprefer : (L ∩ E).card ≤ (L ∩ O).card)
    (hlarge : bound < E.card) (hnear : min (symmDiffCard L O) (symmDiffCard L E) ≤ bound) :
    symmDiffCard L O ≤ bound := by
  have hsub : L ∩ O ⊆ L \ E := by
    intro e he
    obtain ⟨heL, heO⟩ := mem_inter.mp he
    exact mem_sdiff.mpr ⟨heL, fun heE => disjoint_left.mp hdisj heO heE⟩
  have hcard := card_le_card hsub
  have hsplit := card_sdiff_add_card_inter E L
  rw [inter_comm E L] at hsplit
  have hfar : bound < symmDiffCard L E := by
    unfold symmDiffCard
    omega
  exact (min_le_iff.mp hnear).resolve_right (not_le_of_gt hfar)

/-- Once the link stability conclusion is obtained, choose the original parity
class and turn the link discrepancy into the bound on missing and bad degrees. -/
theorem degree_stability_of_link_close [Fintype V] (R : Hypergraph V)
    {X : Finset V} {v : V} (hv : v ∉ X) (bound : ℕ)
    (hmax : ∀ Y : Finset V, (R ∩ oddTemplate Y).card ≤ (R ∩ oddTemplate X).card)
    (hlarge : bound < (evenLinkClass X v).card)
    (hclose : min (symmDiffCard (vertexLink R v) (oddLinkClass X v))
      (symmDiffCard (vertexLink R v) (evenLinkClass X v)) ≤ bound) :
    degree (oddTemplate X \ R) {v} + degree (R \ oddTemplate X) {v} ≤ bound := by
  rw [degree_discrepancy_eq_link_diff, vertexLink_oddTemplate_eq_odd hv]
  exact near_preferred_of_overlap _ _ _ bound (oddLinkClass_disjoint_evenLinkClass X v)
    (link_overlap_ge_of_max R hv hmax) hlarge hclose

/-- Bound the number of cyclic labels containing prescribed vertices. First
record the slots of the prescribed vertices, then record only the free slots. -/
theorem card_labels_containing_fixed_vertices_le [Fintype V] (m : ℕ) (S : Finset V)
    (copies : Finset ((Fin m ↪ V) × Fin m))
    (hS : ∀ p ∈ copies, S ⊆ univ.map p.1) :
    copies.card ≤ m ^ S.card * (Fintype.card V ^ (m - S.card) * m) := by
  classical
  have hlocExists (p : ↥copies) (x : ↥S) : ∃ j : Fin m, p.val.1 j = x.val := by
    obtain ⟨j, _, hj⟩ := mem_map.mp (hS p.val p.property x.property)
    exact ⟨j, hj⟩
  let loc (p : ↥copies) (x : ↥S) : Fin m := (hlocExists p x).choose
  have hloc (p : ↥copies) (x : ↥S) : p.val.1 (loc p x) = x.val :=
    (hlocExists p x).choose_spec
  let key (p : ↥copies) : ↥S ↪ Fin m :=
    ⟨loc p, fun x y h =>
      Subtype.ext ((hloc p x).symm.trans ((congrArg p.val.1 h).trans (hloc p y)))⟩
  have hkeys : (univ : Finset (↥S ↪ Fin m)).card ≤ m ^ S.card := by
    rw [card_univ]
    have h := Fintype.card_le_of_injective (fun g : ↥S ↪ Fin m => (g : ↥S → Fin m))
      (fun _ _ h => Function.Embedding.ext (fun x => congrFun h x))
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h
  have hfiber (g : ↥S ↪ Fin m) (_ : g ∈ univ) :
      (copies.attach.filter fun p => key p = g).card ≤ Fintype.card V ^ (m - S.card) * m := by
    let fiber := copies.attach.filter fun p => key p = g
    let fixedSlots := (univ : Finset ↥S).map g
    let freeSlots := fixedSlotsᶜ
    have hfreeCard : freeSlots.card = m - S.card := by
      simp only [freeSlots, fixedSlots, card_compl, card_map, card_univ,
        Fintype.card_fin, Fintype.card_coe]
    let encode (p : ↥fiber) : (↥freeSlots → V) × Fin m :=
      (fun j => p.val.val.1 j.val, p.val.val.2)
    have hencode : Function.Injective encode := by
      intro p q heq
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · apply Function.Embedding.ext
        intro j
        by_cases hj : j ∈ fixedSlots
        · obtain ⟨x, _, rfl⟩ := mem_map.mp hj
          have hpKey := (mem_filter.mp p.property).2
          have hqKey := (mem_filter.mp q.property).2
          have hpLoc : loc p.val x = g x := congrArg (fun f : ↥S ↪ Fin m => f x) hpKey
          have hqLoc : loc q.val x = g x := congrArg (fun f : ↥S ↪ Fin m => f x) hqKey
          exact ((hpLoc ▸ hloc p.val x) : p.val.val.1 (g x) = x.val).trans
            (((hqLoc ▸ hloc q.val x) : q.val.val.1 (g x) = x.val).symm)
        · exact congrArg (fun a : (↥freeSlots → V) × Fin m =>
            a.1 ⟨j, mem_compl.mpr hj⟩) heq
      · exact congrArg (fun a : (↥freeSlots → V) × Fin m => a.2) heq
    calc
      fiber.card = (fiber.attach.image encode).card := by
        rw [card_image_of_injective _ hencode, card_attach]
      _ ≤ Fintype.card V ^ (m - S.card) * m := by
        simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          hfreeCard] using card_le_univ (fiber.attach.image encode)
  have h := card_le_mul_of_fibers_le copies.attach univ key _ (fun _ _ => mem_univ _) hfiber
  rw [card_attach] at h
  exact h.trans (Nat.mul_le_mul_right _ hkeys)

/-- Bound the contribution of any fixed missing old edge to completions through
a given vertex. When the edge avoids v, the five vertices are prescribed. -/
theorem card_labels_through_vertex_and_edge_le [Fintype V] (m : ℕ) (v : V) (e : Finset V)
    (he : e.card = 4) (hv : v ∉ e) (copies : Finset ((Fin m ↪ V) × Fin m))
    (hCopies : ∀ p ∈ copies, v ∈ univ.map p.1 ∧ e ∈ cyclePage p.1 p.2) :
    copies.card ≤ (m ^ 5 * m) * Fintype.card V ^ (m - 5) := by
  have hS := card_labels_containing_fixed_vertices_le m (insert v e) copies (by
    intro p hp
    obtain ⟨hv', he'⟩ := hCopies p hp
    obtain ⟨i, _, hi⟩ := mem_image.mp (mem_erase.mp he').2
    apply insert_subset hv'
    rw [← hi]
    exact map_subset_map.mpr (subset_univ _))
  rw [card_insert_of_notMem hv, he] at hS
  simpa only [show (4 : ℕ) + 1 = 5 by decide, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hS

end AntiRamsey
