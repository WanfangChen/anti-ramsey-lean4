import AntiRamsey.SixVertexParity
import AntiRamsey.GlobalStability

/-! A quantitative reconstruction from six-vertex tests. -/

namespace AntiRamsey

open Finset

/-- Six-vertex sets on which the edge indicator lacks a parity representation. -/
noncomputable def badSixSets {n : ℕ} (H : Hypergraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (completeEdges 6).filter fun S => ¬ HasParityOn (edgeIndicator H) S

private noncomputable def badAnchorPairs {n : ℕ} (H : Hypergraph (Fin n)) :
    Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical
  exact ((completeEdges 4).product (completeEdges 4)).filter
    fun p => Disjoint p.1 p.2 ∧ ∃ S ∈ badSixSets H, S ⊆ p.1 ∪ p.2

private theorem badAnchorPairs_card_le {n : ℕ} (H : Hypergraph (Fin n)) :
    (badAnchorPairs H).card ≤ (badSixSets H).card * (65536 * n^2) := by
  classical
  let extend (S : Finset (Fin n)) :=
    (completeEdges 2).biUnion fun T => ((S ∪ T).powerset).product ((S ∪ T).powerset)
  have covered : badAnchorPairs H ⊆ (badSixSets H).biUnion extend := by
    intro p hp
    obtain ⟨hp12, hdis, S, hS, hsub⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp12
    have h1' := mem_completeEdges.mp h1
    have h2' := mem_completeEdges.mp h2
    have hSc := mem_completeEdges.mp (mem_filter.mp hS).1
    have hunion : (p.1 ∪ p.2).card = 8 := by rw [card_union_of_disjoint hdis, h1', h2']
    let T := (p.1 ∪ p.2) \ S
    have hTc : T.card = 2 := by rw [card_sdiff_of_subset hsub, hunion, hSc]
    have hST : S ∪ T = p.1 ∪ p.2 := union_sdiff_of_subset hsub
    refine mem_biUnion.mpr ⟨S, hS, mem_biUnion.mpr ⟨T, mem_completeEdges.mpr hTc, ?_⟩⟩
    exact mem_product.mpr ⟨mem_powerset.mpr (by rw [hST]; exact subset_union_left),
      mem_powerset.mpr (by rw [hST]; exact subset_union_right)⟩
  have bound (S : Finset (Fin n)) (hS : S ∈ badSixSets H) :
      (extend S).card ≤ 65536 * n^2 := by
    have hSc := mem_completeEdges.mp (mem_filter.mp hS).1
    have one (T : Finset (Fin n)) (hT : T ∈ completeEdges 2) :
        (((S ∪ T).powerset).product ((S ∪ T).powerset)).card ≤ 65536 := by
      have hc := card_union_le S T
      have hTc := mem_completeEdges.mp hT
      have hb : 2 ^ (S ∪ T).card ≤ 256 := pow_le_pow_right'
        (show 1 ≤ (2 : ℕ) by decide) (show (S ∪ T).card ≤ 8 by omega)
      change (((S ∪ T).powerset) ×ˢ ((S ∪ T).powerset)).card ≤ 65536
      rw [Finset.card_product, card_powerset]
      exact (Nat.mul_le_mul hb hb).trans (by decide)
    have htwo : (completeEdges 2 : Hypergraph (Fin n)).card ≤ n^2 := by
      simpa [completeEdges] using Nat.choose_le_pow n 2
    calc
      (extend S).card ≤ (completeEdges 2 : Hypergraph (Fin n)).card * 65536 :=
        card_biUnion_le_card_mul _ _ _ one
      _ ≤ n^2 * 65536 := Nat.mul_le_mul_right _ htwo
      _ = _ := Nat.mul_comm _ _
  exact (card_le_card covered).trans (card_biUnion_le_card_mul _ _ _ bound)

private noncomputable def failuresAt {n : ℕ} (H : Hypergraph (Fin n))
    (A : Finset (Fin n)) : Hypergraph (Fin n) := by
  classical
  exact (completeEdges 4).filter fun e => Disjoint A e ∧
    ∃ S ∈ badSixSets H, S ⊆ A ∪ e

private theorem sum_failures {n : ℕ} (H : Hypergraph (Fin n)) :
    ∑ A ∈ (completeEdges 4 : Hypergraph (Fin n)), (failuresAt H A).card =
      (badAnchorPairs H).card := by
  classical
  let asPair (A : Finset (Fin n)) : Finset (Fin n) ↪ Finset (Fin n) × Finset (Fin n) :=
    ⟨fun e => (A,e), fun _ _ h => congrArg Prod.snd h⟩
  let row (A : Finset (Fin n)) := (failuresAt H A).map (asPair A)
  have hdis : (↑(completeEdges 4 : Hypergraph (Fin n)) : Set (Finset (Fin n))).PairwiseDisjoint row := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro p ha hb
    obtain ⟨u, _, rfl⟩ := mem_map.mp ha
    obtain ⟨v, _, h⟩ := mem_map.mp hb
    exact hne (congrArg Prod.fst h).symm
  have heq : (completeEdges 4 : Hypergraph (Fin n)).biUnion row = badAnchorPairs H := by
    ext p
    constructor
    · intro hp
      obtain ⟨A, hA, hr⟩ := mem_biUnion.mp hp
      obtain ⟨e, he, rfl⟩ := mem_map.mp hr
      obtain ⟨he, hcond⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hA, he⟩, hcond⟩
    · intro hp
      obtain ⟨h, hc⟩ := mem_filter.mp hp
      obtain ⟨hA, he⟩ := mem_product.mp h
      exact mem_biUnion.mpr ⟨p.1, hA, mem_map.mpr ⟨p.2, mem_filter.mpr ⟨he, hc⟩, rfl⟩⟩
  rw [← heq, card_biUnion hdis]
  exact sum_congr rfl fun _ _ => (card_map _).symm

private theorem exists_anchor {n : ℕ} (hn : 8 ≤ n) (H : Hypergraph (Fin n)) (η : ℝ)
    (hη : 0 ≤ η) (hbad : ((badSixSets H).card : ℝ) ≤ η * (n : ℝ)^6) :
    ∃ A : Finset (Fin n), A.card = 4 ∧
      ((failuresAt H A).card : ℝ) ≤ (384 * 65536 * η) * (n : ℝ)^4 := by
  classical
  let C : Hypergraph (Fin n) := completeEdges 4
  let K : ℝ := (384 * 65536 * η) * (n : ℝ)^4
  have hC : C.card = n.choose 4 := by simp [C, completeEdges]
  have hp : 0 < C.card := by rw [hC]; exact Nat.choose_pos (by omega)
  have hge : (n : ℝ)^4 ≤ 384 * (C.card : ℝ) := by
    rw [hC]
    exact pow_four_le_mul_choose n (by omega)
  have hsum : ∑ A ∈ C, ((failuresAt H A).card : ℝ) ≤ (C.card : ℝ) * K := calc
    _ = ((badAnchorPairs H).card : ℝ) := by
      rw [← Nat.cast_sum, sum_failures]
    _ ≤ ((badSixSets H).card : ℝ) * (65536 * (n : ℝ)^2) := by
      exact_mod_cast badAnchorPairs_card_le H
    _ ≤ (η * (n : ℝ)^6) * (65536 * (n : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hbad (by positivity)
    _ = (n : ℝ)^4 * (65536 * η * (n : ℝ)^4) := by ring
    _ ≤ (384 * (C.card : ℝ)) * (65536 * η * (n : ℝ)^4) :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    _ = (C.card : ℝ) * K := by unfold K; ring
  by_contra! h
  have hlt : (C.card : ℝ) * K < ∑ A ∈ C, ((failuresAt H A).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty (card_pos.mp hp)
      (fun A hA => h A (mem_completeEdges.mp hA))
  exact (not_lt_of_ge hsum) hlt


private theorem labels_of_anchor {V : Type*} [DecidableEq V]
    {f : Finset V → ZMod 2} {A e : Finset V} {a : V} (ha : a ∈ A)
    (hA : A.card = 4) (he : e.card = 4) (hd : Disjoint A e)
    (hPar : HasParityOn f (A ∪ e)) :
    f e = ∑ x ∈ e, (f (insert x (A.erase a)) + f A) := by
  obtain ⟨b,hb⟩ := hPar
  have hP : (A.erase a).card = 3 := by rw [card_erase_of_mem ha, hA]
  have hbp (x : V) (hx : x ∈ e) :
      f (insert x (A.erase a)) + f A = b x + b a := by
    have nx : x ∉ A.erase a := fun hn => disjoint_left.mp hd (erase_subset _ _ hn) hx
    have hsub : insert x (A.erase a) ⊆ A ∪ e :=
      insert_subset (mem_union_right _ hx) ((erase_subset _ _).trans subset_union_left)
    rw [hb _ hsub (by rw [card_insert_of_notMem nx, hP]), hb A subset_union_left hA]
    have sumA : (∑ v ∈ A, b v) = b a + ∑ v ∈ A.erase a, b v := by
      conv_lhs => rw [← insert_erase ha]
      exact sum_insert (notMem_erase a A)
    rw [sumA, sum_insert nx]
    have hsum : (∑ v ∈ A.erase a, b v) + (∑ v ∈ A.erase a, b v) = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    rw [show b x + (∑ v ∈ A.erase a, b v) +
        (b a + (∑ v ∈ A.erase a, b v)) = (b x + b a) +
          ((∑ v ∈ A.erase a, b v) + (∑ v ∈ A.erase a, b v)) by abel, hsum, add_zero]
  calc
    f e = ∑ x ∈ e, b x := hb e subset_union_right he
    _ = (∑ x ∈ e, b x) + (∑ _ ∈ e, b a) := by
      rw [sum_const, he, nsmul_eq_mul, show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul, add_zero]
    _ = ∑ x ∈ e, (b x + b a) := sum_add_distrib.symm
    _ = _ := sum_congr rfl fun x hx => (hbp x hx).symm

/-- Few failures of the six-vertex test imply closeness to a single odd
bipartition. The term of order n cubed comes from edges meeting the anchor. -/
theorem oddTemplate_dist_le_of_badSix_count {n : ℕ} (hn : 8 ≤ n)
    (H : Hypergraph (Fin n)) (hH : Uniform 4 H) {η : ℝ} (hη : 0 ≤ η)
    (hbad : ((badSixSets H).card : ℝ) ≤ η * (n : ℝ)^6) :
    ∃ X : Finset (Fin n), (symmDiffCard H (oddTemplate X) : ℝ) ≤
      (384 * 65536 * η) * (n : ℝ)^4 + 4 * (n : ℝ)^3 := by
  classical
  obtain ⟨A,hA,hAcount⟩ := exists_anchor hn H η hη hbad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  let f := edgeIndicator H
  let b (x : Fin n) := f (insert x (A.erase a)) + f A
  let X := labelPart b
  let touching := (completeEdges 4 : Hypergraph (Fin n)).filter fun e => (A ∩ e).Nonempty
  have htouch : touching.card ≤ 4 * n^3 := by
    have h := card_le_cover_mul_choose univ A touching 4 (fun _ _ => subset_univ _)
      (fun e he => mem_completeEdges.mp (mem_filter.mp he).1)
      (fun e he => (mem_filter.mp he).2)
    rw [hA, card_univ, Fintype.card_fin] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
  have correct (e : Finset (Fin n)) (he : e.card = 4)
      (hno : e ∉ failuresAt H A ∪ touching) :
      e ∈ H ↔ e ∈ oddTemplate X := by
    have hdis : Disjoint A e := disjoint_left.mpr fun x hx hx' =>
      hno (mem_union_right _ (mem_filter.mpr ⟨mem_completeEdges.mpr he, ⟨x, mem_inter.mpr ⟨hx,hx'⟩⟩⟩))
    have hU : 6 ≤ (A ∪ e).card := by rw [card_union_of_disjoint hdis, hA, he]; decide
    have hp : HasParityOn f (A ∪ e) := by
      apply parityOn_of_six_restrictions hU
      intro S hS hSc
      by_contra hneg
      have hb : S ∈ badSixSets H := mem_filter.mpr ⟨mem_completeEdges.mpr hSc, hneg⟩
      exact hno (mem_union_left _ (mem_filter.mpr
        ⟨mem_completeEdges.mpr he, hdis, S, hb, hS⟩))
    exact (edgeIndicator_eq_iff_mem_template H b he).mp (labels_of_anchor ha hA he hdis hp)
  have hdis : Disjoint (H \ oddTemplate X) (oddTemplate X \ H) := by
    apply disjoint_left.mpr
    intro e he hf
    exact (mem_sdiff.mp hf).2 (mem_sdiff.mp he).1
  have hsub : (H \ oddTemplate X) ∪ (oddTemplate X \ H) ⊆ failuresAt H A ∪ touching := by
    intro e he
    by_contra hne
    rcases mem_union.mp he with he | he
    · exact (mem_sdiff.mp he).2 ((correct e (hH e (mem_sdiff.mp he).1) hne).mp (mem_sdiff.mp he).1)
    · have hc := (mem_oddTemplate_iff.mp (mem_sdiff.mp he).1).1
      exact (mem_sdiff.mp he).2 ((correct e hc hne).mpr (mem_sdiff.mp he).1)
  have hle : symmDiffCard H (oddTemplate X) ≤ (failuresAt H A).card + touching.card := by
    unfold symmDiffCard
    rw [← card_union_of_disjoint hdis]
    exact (card_le_card hsub).trans (card_union_le _ _)
  refine ⟨X, ?_⟩
  have hle' : (symmDiffCard H (oddTemplate X) : ℝ) ≤
      ((failuresAt H A).card : ℝ) + (touching.card : ℝ) := by exact_mod_cast hle
  have htouch' : (touching.card : ℝ) ≤ 4 * (n : ℝ)^3 := by exact_mod_cast htouch
  linarith


/-- Threshold form of the quantitative six-vertex reconstruction. -/
theorem eventually_close_of_badSix_count {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : Hypergraph (Fin n), Uniform 4 H →
      ((badSixSets H).card : ℝ) ≤ (δ / (2 * 384 * 65536)) * (n : ℝ)^6 →
      ∃ X : Finset (Fin n), (symmDiffCard H (oddTemplate X) : ℝ) ≤ δ * (n : ℝ)^4 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (8 / δ)
  refine ⟨max N 8, ?_⟩
  intro n hn H hH hbad
  have hn₈ : 8 ≤ n := by omega
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hδn : 8 ≤ δ * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp (hN.trans hnN)
  obtain ⟨X,hX⟩ := oddTemplate_dist_le_of_badSix_count hn₈ H hH
    (by positivity : (0 : ℝ) ≤ δ / (2 * 384 * 65536)) hbad
  have hcubic : 4 * (n : ℝ)^3 ≤ δ/2 * (n : ℝ)^4 := calc
    _ ≤ (δ / 2 * n) * (n : ℝ)^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  have hscale : 384 * 65536 * (δ / (2 * 384 * 65536)) = δ/2 := by ring
  rw [hscale] at hX
  exact ⟨X, by linarith⟩

end AntiRamsey
