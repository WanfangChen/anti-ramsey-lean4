import AntiRamsey.SixVertexStability

/-! Relabeling six-vertex restrictions and their exceptional configurations. -/

namespace AntiRamsey

open Finset

/-- Pull back the four-edges along a labeled six-tuple. -/
def localFourGraph {n : ℕ} (H : Hypergraph (Fin n)) (f : Fin 6 → Fin n) :
    Hypergraph (Fin 6) :=
  (completeEdges 4).filter (fun e => e.image f ∈ H)

noncomputable def orderedBadSix {n : ℕ} (H : Hypergraph (Fin n)) :
    Finset (Fin 6 → Fin n) := by
  classical
  exact univ.filter fun f => Function.Injective f ∧
    ¬ HasParityOn (edgeIndicator (localFourGraph H f)) univ

noncomputable def orderedSixPages {n : ℕ} (H : Hypergraph (Fin n)) :
    Finset (Fin 6 → Fin n) := by
  classical
  exact univ.filter fun f => Function.Injective f ∧
    ¬ Free (tightCycleMinus 6 0) (localFourGraph H f)

private theorem parity_image_six {n : ℕ} (H : Hypergraph (Fin n))
    (f : Fin 6 ↪ Fin n) (h : HasParityOn (edgeIndicator (localFourGraph H f)) univ) :
    HasParityOn (edgeIndicator H) (univ.image f) := by
  classical
  obtain ⟨b,hb⟩ := h
  refine ⟨fun v => b (Function.invFun f v), fun e he hcard => ?_⟩
  let e' := univ.filter fun i => f i ∈ e
  have heq : e'.map f = e := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp (he hv)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  have he' : e'.card = 4 := by rw [← hcard, ← heq, card_map]
  have hmem : e' ∈ localFourGraph H f ↔ e ∈ H := by
    rw [localFourGraph, mem_filter, mem_completeEdges, he', eq_self, true_and,
      ← map_eq_image, heq]
  have hvalue : edgeIndicator (localFourGraph H f) e' = edgeIndicator H e := by
    simp only [edgeIndicator, hmem]
  have hsum : ∑ v ∈ e, b (Function.invFun f v) = ∑ i ∈ e', b i := by
    rw [← heq, sum_map]
    exact sum_congr rfl fun i _ => congrArg b (Function.leftInverse_invFun f.injective i)
  rw [hsum, ← hvalue]
  exact hb e' (subset_univ _) he'

theorem card_badSixSets_le_ordered {n : ℕ} (H : Hypergraph (Fin n)) :
    (badSixSets H).card ≤ (orderedBadSix H).card := by
  classical
  have bad (S : ↥(badSixSets H)) : S.val.card = 6 ∧ ¬ HasParityOn (edgeIndicator H) S.val := by
    have h := mem_filter.mp S.property
    exact ⟨mem_completeEdges.mp h.1,h.2⟩
  let label (S : ↥(badSixSets H)) : Fin 6 ≃ ↥S.val :=
    (Finset.equivFinOfCardEq (bad S).1).symm
  let f (S : ↥(badSixSets H)) : Fin 6 ↪ Fin n :=
    ⟨fun i => (label S i).val, fun _ _ e => (label S).injective (Subtype.ext e)⟩
  have range_f (S : ↥(badSixSets H)) : univ.image (f S) = S.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact (label S i).property
    · intro hv
      obtain ⟨i,hi⟩ := (label S).surjective ⟨v,hv⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  let encode (S : ↥(badSixSets H)) : ↥(orderedBadSix H) :=
    ⟨f S, mem_filter.mpr ⟨mem_univ _, (f S).injective, fun hp => (bad S).2
      (range_f S ▸ parity_image_six H (f S) hp)⟩⟩
  have hinj : Function.Injective encode := by
    intro A B he
    have he' : (f A : Fin 6 → Fin n) = f B := congrArg Subtype.val he
    apply Subtype.ext
    rw [← range_f A, ← range_f B, he']
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode hinj

theorem card_orderedSixPages_le {n : ℕ} (H : Hypergraph (Fin n)) :
    (orderedSixPages H).card ≤ 6^6 * copyCount (tightCycleMinus 6 0) H := by
  classical
  let F₆ := tightCycleMinus 6 0
  let copies : Finset (Fin 6 ↪ Fin n) := univ.filter fun z => copyEdges z F₆ ⊆ H
  have info (f : ↥(orderedSixPages H)) :
      Function.Injective f.val ∧ ∃ g : Fin 6 ↪ Fin 6,
        copyEdges g F₆ ⊆ localFourGraph H f.val := by
    have hf := (mem_filter.mp f.property).2
    exact ⟨hf.1, not_not.mp hf.2⟩
  let emb (f : ↥(orderedSixPages H)) : Fin 6 ↪ Fin n := ⟨f.val, (info f).1⟩
  let witness (f : ↥(orderedSixPages H)) : Fin 6 ↪ Fin 6 := (info f).2.choose
  let copy (f : ↥(orderedSixPages H)) : Fin 6 ↪ Fin n := (witness f).trans (emb f)
  have isCopy (f : ↥(orderedSixPages H)) : copy f ∈ copies := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro e he
    obtain ⟨t,ht,rfl⟩ := mem_map.mp he
    change t.map (copy f) ∈ H
    have hl : t.map (witness f) ∈ localFourGraph H f.val :=
      (info f).2.choose_spec (mem_map.mpr ⟨t,ht,rfl⟩)
    have hh := (mem_filter.mp hl).2
    change (t.map (witness f)).image (emb f) ∈ H at hh
    rw [← map_eq_image, map_map] at hh
    exact hh
  let order (f : ↥(orderedSixPages H)) : Fin 6 → Fin 6 :=
    fun i => Function.invFun (copy f) (f.val i)
  have recovers (f : ↥(orderedSixPages H)) (i : Fin 6) : copy f (order f i) = f.val i := by
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (witness f).injective i
    have he : copy f j = f.val i := congrArg (emb f) hj
    change copy f (Function.invFun (copy f) (f.val i)) = f.val i
    rw [← he, Function.leftInverse_invFun (copy f).injective]
  let encode (f : ↥(orderedSixPages H)) : ↥copies × (Fin 6 → Fin 6) :=
    (⟨copy f,isCopy f⟩,order f)
  have hinj : Function.Injective encode := by
    intro f g he
    have hc : copy f = copy g :=
      congrArg (fun p : ↥copies × (Fin 6 → Fin 6) => p.1.val) he
    have ho : order f = order g := congrArg Prod.snd he
    apply Subtype.ext
    funext i
    rw [← recovers f i, ← recovers g i, hc, ho]
  have hc := Fintype.card_le_of_injective encode hinj
  have hc' : (orderedSixPages H).card ≤ copies.card * 6^6 := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hc
  simpa only [Nat.mul_comm] using hc'

end AntiRamsey
