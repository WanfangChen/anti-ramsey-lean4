import AntiRamsey.GlobalStability
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The passage from a partite removal statement to the version for
unlabeled host edges. -/

namespace AntiRamsey

open Finset

abbrev PartiteEdges (q n : ℕ) :=
  (e : Finset (Fin q)) → Finset (e → Fin n)

noncomputable def transversalCount {q n : ℕ} (F : Hypergraph (Fin q))
    (A : PartiteEdges q n) : ℕ := by
  classical
  exact (univ.filter fun f : Fin q → Fin n => ∀ e ∈ F, (fun i : e => f i) ∈ A e).card

/-- Partite removal, with one coordinate for each vertex of the pattern and
one family of allowed tuples for each pattern edge. -/
def PartiteHypergraphRemoval (r : ℕ) : Prop :=
  ∀ q (F : Hypergraph (Fin q)), Uniform r F → ∀ γ : ℝ, 0 < γ →
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ A : PartiteEdges q n,
      (transversalCount F A : ℝ) ≤ η * (n : ℝ)^q →
      ∃ B : PartiteEdges q n, transversalCount F B = 0 ∧
        ∀ e ∈ F, B e ⊆ A e ∧ ((A e \ B e).card : ℝ) ≤ γ * (n : ℝ)^r

/-- Non-injective ordered tuples are covered by their equal-coordinate pairs. -/
theorem card_not_injective_le (q n : ℕ) :
    (univ.filter fun f : Fin q → Fin n => ¬ Function.Injective f).card ≤ q^2 * n^(q-1) := by
  classical
  let keys : Finset (Fin q × Fin q) := univ.filter fun p => p.1 ≠ p.2
  let fiber (p : Fin q × Fin q) : Finset (Fin q → Fin n) :=
    univ.filter fun f => f p.1 = f p.2
  have hsub : (univ.filter fun f : Fin q → Fin n => ¬ Function.Injective f) ⊆ keys.biUnion fiber := by
    intro f hf
    have hnin := (mem_filter.mp hf).2
    rw [Function.Injective] at hnin
    push_neg at hnin
    obtain ⟨i, j, he, hn⟩ := hnin
    exact mem_biUnion.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hn⟩,
      mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hcard (p : Fin q × Fin q) (hp : p ∈ keys) : (fiber p).card ≤ n^(q-1) := by
    have hp' : p.1 ≠ p.2 := (mem_filter.mp hp).2
    let remaining := (univ : Finset (Fin q)).erase p.1
    let encode (f : ↥(fiber p)) : remaining → Fin n := fun i => f.val i
    have hin : Function.Injective encode := by
      intro f g heq
      apply Subtype.ext
      funext i
      have same (j : Fin q) (hj : j ≠ p.1) : f.val j = g.val j :=
        congrFun heq ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
      by_cases hi : i = p.1
      · subst i
        exact (mem_filter.mp f.property).2.trans
          ((same p.2 hp'.symm).trans (mem_filter.mp g.property).2.symm)
      · exact same i hi
    have h := Fintype.card_le_of_injective encode hin
    have hrem : remaining.card = q - 1 := by
      simp [remaining]
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hrem] using h
  have hkeys : keys.card ≤ q^2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using card_le_univ keys
  exact ((card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hcard)).trans
    (Nat.mul_le_mul_right _ hkeys)

private noncomputable def hostTuples {q n : ℕ} (G : Hypergraph (Fin n)) : PartiteEdges q n := by
  classical
  exact fun e => univ.filter fun t => univ.image t ∈ G

private theorem image_restriction {q n : ℕ} (z : Fin q ↪ Fin n) (e : Finset (Fin q)) :
    (univ.image fun i : e => z i) = e.map z := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, h⟩

private theorem transversalCount_host_le {q n : ℕ} (F : Hypergraph (Fin q))
    (G : Hypergraph (Fin n)) :
    transversalCount F (hostTuples (q := q) G) ≤ copyCount F G + q^2 * n^(q-1) := by
  classical
  let all := (univ : Finset (Fin q → Fin n)).filter
    fun f => ∀ e ∈ F, (fun i : e => f i) ∈ hostTuples G e
  let valid := all.filter (Function.Injective ·)
  let bad := all.filter (fun f => ¬ Function.Injective f)
  let copies : Finset (Fin q ↪ Fin n) := univ.filter fun z => copyEdges z F ⊆ G
  let encode (f : ↥valid) : ↥copies := by
    have hf := mem_filter.mp f.property
    let z : Fin q ↪ Fin n := ⟨f.val, hf.2⟩
    refine ⟨z, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_map.mp ht
    have hg := (mem_filter.mp ((mem_filter.mp hf.1).2 e he)).2
    change e.map z ∈ G
    rw [← image_restriction z e]
    exact hg
  have hinj : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    exact congrArg (fun ζ : ↥copies => (ζ.val : Fin q → Fin n)) h
  have hvalid : valid.card ≤ copyCount F G := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode hinj
  have hbad : bad.card ≤ q^2 * n^(q-1) := (card_le_card
    (show bad ⊆ univ.filter (fun f : Fin q → Fin n => ¬ Function.Injective f) from
      fun f hf => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩)).trans
        (card_not_injective_le q n)
  have hsplit : all.card = valid.card + bad.card := (card_filter_add_card_filter_not _).symm
  change all.card ≤ _
  omega


/-- Derive the ordinary (not necessarily partite) deletion conclusion. Each
deleted tuple accounts for at most one unordered host edge. -/
theorem hypergraphRemoval_of_partite {r : ℕ} (hPartite : PartiteHypergraphRemoval r) :
    HypergraphRemoval r := by
  classical
  intro q F hF γ hγ
  let δ := γ / ((F.card : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η, hη, N, hN⟩ := hPartite q F hF δ hδ
  obtain ⟨M, hM⟩ := exists_nat_ge (((q^2 : ℕ) : ℝ) / (η/2))
  refine ⟨η/2, by positivity, max N M, ?_⟩
  intro n hn G _ hcopies
  have hnM : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have hC : ((q^2 : ℕ) : ℝ) ≤ (η/2) * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (show 0 < η/2 by positivity)).mp (hM.trans hnM)
  have herr : ((q^2 : ℕ) : ℝ) * (n : ℝ)^(q-1) ≤ (η/2) * (n : ℝ)^q := by
    by_cases hq : q = 0
    · subst q
      norm_num
      positivity
    · calc
        _ ≤ ((η/2) * (n : ℝ)) * (n : ℝ)^(q-1) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
        _ = _ := by rw [mul_assoc, ← pow_succ', show q-1+1 = q by omega]
  have hcount : (transversalCount F (hostTuples G) : ℝ) ≤ η * (n : ℝ)^q := by
    have h : (transversalCount F (hostTuples G) : ℝ) ≤ (copyCount F G : ℝ) +
        ((q^2 : ℕ) : ℝ) * (n : ℝ)^(q-1) := by
      exact_mod_cast transversalCount_host_le F G
    linarith
  obtain ⟨B, hzero, hB⟩ := hN n (by omega) (hostTuples G) hcount
  let projected (e : ↥F) : Hypergraph (Fin n) :=
    (hostTuples G e.val \ B e.val).image fun t => univ.image t
  let deletion := F.attach.biUnion projected
  let H := G \ deletion
  have removed : (G \ H).card ≤ deletion.card := by
    apply card_le_card
    intro e he
    obtain ⟨heG, heH⟩ := mem_sdiff.mp he
    by_contra h
    exact heH (mem_sdiff.mpr ⟨heG, h⟩)
  refine ⟨H, sdiff_subset, ?_, ?_⟩
  · intro ⟨z, hz⟩
    have all : ∀ e ∈ F, (fun i : e => z i) ∈ B e := by
      intro e he
      have hmem := hz (mem_map.mpr ⟨e, he, rfl⟩)
      obtain ⟨hG', hnDel⟩ := mem_sdiff.mp hmem
      by_contra hnB
      apply hnDel
      apply mem_biUnion.mpr
      refine ⟨⟨e, he⟩, mem_attach _ _, ?_⟩
      apply mem_image.mpr
      refine ⟨fun i : e => z i, mem_sdiff.mpr ⟨?_, hnB⟩, image_restriction z e⟩
      exact mem_filter.mpr ⟨mem_univ _, (image_restriction z e).symm ▸ hG'⟩
    have hp : 0 < transversalCount F B := by
      unfold transversalCount
      exact card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, all⟩⟩
    omega
  · have hsum : (deletion.card : ℝ) ≤ ∑ e ∈ F.attach, ((projected e).card : ℝ) := by
      have h := card_biUnion_le (s := F.attach) (t := projected)
      rw [← Nat.cast_sum]
      exact_mod_cast h
    have hprojected (e : ↥F) : ((projected e).card : ℝ) ≤ δ * (n : ℝ)^r := by
      have h : ((projected e).card : ℝ) ≤ ((hostTuples G e.val \ B e.val).card : ℝ) := by
        exact_mod_cast (card_image_le : (projected e).card ≤ (hostTuples G e.val \ B e.val).card)
      exact h.trans (hB e.val e.property).2
    have hδCard : (F.card : ℝ) * δ ≤ γ := by
      have hγ' : δ * ((F.card : ℝ) + 1) = γ := by
        dsimp [δ]
        exact div_mul_cancel₀ _ (by positivity)
      nlinarith [hδ.le]
    calc
      ((G \ H).card : ℝ) ≤ (deletion.card : ℝ) := by exact_mod_cast removed
      _ ≤ ∑ e ∈ F.attach, ((projected e).card : ℝ) := hsum
      _ ≤ ∑ _ ∈ F.attach, δ * (n : ℝ)^r := Finset.sum_le_sum (fun e _ => hprojected e)
      _ = ((F.card : ℝ) * δ) * (n : ℝ)^r := by simp [mul_assoc]
      _ ≤ γ * (n : ℝ)^r := mul_le_mul_of_nonneg_right hδCard (by positivity)

end AntiRamsey
