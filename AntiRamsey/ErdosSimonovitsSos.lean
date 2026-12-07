import AntiRamsey.EmbeddingCompletion
import AntiRamsey.RamseyNumber
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The introduction's asymptotic anti-Ramsey theorem, reduced to removal. -/

namespace AntiRamsey

open Finset

private theorem copyEdges_insert_deleted {q n : ℕ} (f : Fin q ↪ Fin n)
    {F : Hypergraph (Fin q)} {e : Finset (Fin q)} (he : e ∈ F) :
    insert (e.map f) (copyEdges f (F.erase e)) = copyEdges f F := by
  unfold copyEdges
  change insert ((Finset.mapEmbedding f).toEmbedding e)
    ((F.erase e).map _) = F.map _
  rw [← map_insert, insert_erase he]

private theorem outside_pages_meet {q n r : ℕ} {F : Hypergraph (Fin q)}
    (hF : Uniform r F) {e : Finset (Fin q)} (he : e ∈ F)
    {c : Coloring (Fin n) ℕ} (hc : NoRainbowCopy F c) {R : Hypergraph (Fin n)}
    (hR : Set.InjOn c (↑R : Set (Finset (Fin n)))) {f g : Fin q ↪ Fin n}
    (hf : copyEdges f (F.erase e) ⊆ R) (hg : copyEdges g (F.erase e) ⊆ R)
    (hfg : e.map f = e.map g) :
    (((univ.map f) \ e.map f) ∩ ((univ.map g) \ e.map g)).Nonempty := by
  by_contra hn
  have hfresh {z : Fin q ↪ Fin n} {s : Finset (Fin n)}
      (hs : s ∈ copyEdges z (F.erase e)) :
      ∃ v ∈ s, v ∈ (univ.map z) \ e.map z := by
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
    change ∃ v ∈ t.map z, v ∈ (univ.map z) \ e.map z
    have htR := hF t (mem_erase.mp ht).2
    have hne : ¬ t ⊆ e := fun hs => (mem_erase.mp ht).1
      (eq_of_subset_of_card_le hs ((hF e he).trans htR.symm).le)
    have hv : ∃ v ∈ t, v ∉ e := by
      by_contra! h
      exact hne h
    obtain ⟨v, hvt, hve⟩ := hv
    exact ⟨z v, mem_map.mpr ⟨v, hvt, rfl⟩,
      mem_sdiff.mpr ⟨mem_map.mpr ⟨v, mem_univ _, rfl⟩, by simpa using hve⟩⟩
  have hd : Disjoint (copyEdges f (F.erase e)) (copyEdges g (F.erase e)) := by
    apply disjoint_left.mpr
    intro s hsf hsg
    obtain ⟨v, hv, hfout⟩ := hfresh hsf
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hsg
    change v ∈ t.map g at hv
    obtain ⟨u, _, rfl⟩ := mem_map.mp hv
    have hout : g u ∉ e.map g := by
      rw [← hfg]
      exact (mem_sdiff.mp hfout).2
    exact hn ⟨g u, mem_inter.mpr ⟨hfout, mem_sdiff.mpr
      ⟨mem_map.mpr ⟨u, mem_univ _, rfl⟩, hout⟩⟩⟩
  have collision {z : Fin q ↪ Fin n} (hz : copyEdges z (F.erase e) ⊆ R) :
      ∃ s ∈ copyEdges z (F.erase e), c (e.map z) = c s := by
    by_contra! h
    apply hc
    refine ⟨z, ?_⟩
    rw [← copyEdges_insert_deleted z he]
    intro s hs t ht eq
    change s ∈ insert (e.map z) (copyEdges z (F.erase e)) at hs
    change t ∈ insert (e.map z) (copyEdges z (F.erase e)) at ht
    rcases mem_insert.mp hs with rfl | hs <;> rcases mem_insert.mp ht with rfl | ht
    · rfl
    · exact (h _ ht eq).elim
    · exact (h _ hs eq.symm).elim
    · exact hR (hz hs) (hz ht) eq
  obtain ⟨s, hs, hcs⟩ := collision hf
  obtain ⟨t, ht, hct⟩ := collision hg
  have hst := hR (hf hs) (hg ht) (hcs.symm.trans ((congrArg c hfg).trans hct))
  exact disjoint_left.mp hd hs (hst.symm ▸ ht)

/-- The number of labeled copies of one deleted-edge pattern is of lower
order than the total number of labeled injections. -/
theorem copyCount_deleted_le {q n r : ℕ} (hr : r < q) {F : Hypergraph (Fin q)}
    (hF : Uniform r F) {e : Finset (Fin q)} (he : e ∈ F)
    {c : Coloring (Fin n) ℕ} (hc : NoRainbowCopy F c) (R : Hypergraph (Fin n))
    (hR : Set.InjOn c (↑R : Set (Finset (Fin n)))) :
    copyCount (F.erase e) R ≤ (q * q^(r+2)) * n^(q-1) := by
  classical
  let choices : Finset (Fin q ↪ Fin n) :=
    univ.filter fun z => copyEdges z (F.erase e) ⊆ R
  let omitEdge (z : Fin q ↪ Fin n) := e.map z
  let bound := q^(r+2) * n^(q-(r+1))
  have key (z : Fin q ↪ Fin n) : omitEdge z ∈ (completeEdges r : Hypergraph (Fin n)) :=
    mem_completeEdges.mpr ((card_map _).trans (hF e he))
  have fiber (s : Finset (Fin n)) (hs : s ∈ (completeEdges r : Hypergraph (Fin n))) :
      (choices.filter fun z => omitEdge z = s).card ≤ q * bound := by
    let above := choices.filter fun z => omitEdge z = s
    change above.card ≤ q * bound
    by_cases hex : above.Nonempty
    · obtain ⟨f, hf⟩ := hex
      let cover := (univ.map f) \ s
      let through (x : Fin n) := above.filter fun g => x ∈ univ.map g
      have hf' := mem_filter.mp hf
      have sub : above ⊆ cover.biUnion through := by
        intro g hg
        have hg' := mem_filter.mp hg
        have meet := outside_pages_meet hF he hc hR
          (mem_filter.mp hf'.1).2 (mem_filter.mp hg'.1).2 (hf'.2.trans hg'.2.symm)
        obtain ⟨x, hx⟩ := meet
        obtain ⟨hxF, hxG⟩ := mem_inter.mp hx
        refine mem_biUnion.mpr ⟨x, ?_, mem_filter.mpr ⟨hg, (mem_sdiff.mp hxG).1⟩⟩
        change x ∈ (univ.map f) \ s
        have hfkey : e.map f = s := hf'.2
        rwa [← hfkey]
      have ht (x : Fin n) (hx : x ∈ cover) : (through x).card ≤ bound := by
        have hnx := (mem_sdiff.mp hx).2
        have hcard : (insert x s).card = r+1 := by
          rw [card_insert_of_notMem hnx, mem_completeEdges.mp hs]
        have h := card_embeddings_containing_le (by omega : 0 < q) (insert x s)
          (through x) (by
            intro g hg
            obtain ⟨ha, hxg⟩ := mem_filter.mp hg
            have hs' := (mem_filter.mp ha).2
            have hh : s ⊆ univ.map g := by
              change e.map g = s at hs'
              rw [← hs']
              exact map_subset_map.mpr (subset_univ _)
            exact insert_subset hxg hh)
        simpa only [hcard, Fintype.card_fin, bound, Nat.add_assoc] using h
      have hcvr : cover.card ≤ q := by
        simpa [cover] using (card_le_card (sdiff_subset : (univ.map f \ s) ⊆ univ.map f))
      exact ((card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ ht)).trans
        (Nat.mul_le_mul_right _ hcvr)
    · rw [not_nonempty_iff_eq_empty.mp hex, card_empty]
      exact Nat.zero_le _
  have hc := card_le_mul_of_fibers_le choices (completeEdges r) omitEdge (q * bound)
    (fun z _ => key z) fiber
  have hk : (completeEdges r : Hypergraph (Fin n)).card ≤ n^r := by
    simpa [completeEdges] using Nat.choose_le_pow n r
  calc
    copyCount (F.erase e) R = choices.card := rfl
    _ ≤ (completeEdges r : Hypergraph (Fin n)).card * (q * bound) := hc
    _ ≤ n^r * (q * bound) := Nat.mul_le_mul_right _ hk
    _ = (q * q^(r+2)) * n^(q-1) := by
      unfold bound
      rw [← show r + (q-(r+1)) = q-1 by omega, pow_add n]
      ac_rfl


private theorem few_deleted_copies_eventually {q r : ℕ} (hr : r < q)
    {F : Hypergraph (Fin q)} (hF : Uniform r F) {e : Finset (Fin q)} (he : e ∈ F)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c : Coloring (Fin n) ℕ, NoRainbowCopy F c →
      ∀ R : Hypergraph (Fin n), Set.InjOn c (↑R : Set (Finset (Fin n))) →
        (copyCount (F.erase e) R : ℝ) ≤ η * (n : ℝ)^q := by
  let C : ℕ := q * q^(r+2)
  obtain ⟨N, hN⟩ := exists_nat_ge ((C : ℝ)/η)
  refine ⟨N, fun n hn c hc R hR => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hCn : (C : ℝ) ≤ η * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp (hN.trans hn')
  calc
    (copyCount (F.erase e) R : ℝ) ≤ (C : ℝ) * (n : ℝ)^(q-1) := by
      exact_mod_cast copyCount_deleted_le hr hF he hc R hR
    _ ≤ (η * (n : ℝ)) * (n : ℝ)^(q-1) :=
      mul_le_mul_of_nonneg_right hCn (by positivity)
    _ = η * (n : ℝ)^q := by rw [mul_assoc, ← pow_succ', show q-1+1=q by omega]

private theorem remove_deleted_family {q r : ℕ} (hr : r < q)
    (hRemoval : HypergraphRemoval r) {F : Hypergraph (Fin q)} (hF : Uniform r F)
    (targets : Finset (Finset (Fin q))) :
    targets ⊆ F → ∀ γ : ℝ, 0 < γ → ∃ N, ∀ n ≥ N,
      ∀ c : Coloring (Fin n) ℕ, NoRainbowCopy F c → ∀ R : Hypergraph (Fin n),
      Uniform r R → Set.InjOn c (↑R : Set (Finset (Fin n))) →
      ∃ H : Hypergraph (Fin n), H ⊆ R ∧ (∀ e ∈ targets, Free (F.erase e) H) ∧
        ((R \ H).card : ℝ) ≤ γ * (n : ℝ)^r := by
  classical
  induction targets using Finset.induction_on with
  | empty =>
    intro _ γ hγ
    refine ⟨0, fun n _ _ _ R _ _ => ⟨R, Subset.rfl, by simp, ?_⟩⟩
    rw [sdiff_self]
    change (((∅ : Hypergraph (Fin n)).card : ℕ) : ℝ) ≤ _
    rw [card_empty, Nat.cast_zero]
    positivity
  | @insert e targets hnot ih =>
    intro hsub γ hγ
    have he : e ∈ F := hsub (mem_insert_self _ _)
    have hf' : Uniform r (F.erase e) := fun t ht => hF t (mem_erase.mp ht).2
    have hγ' : 0 < γ/2 := by positivity
    obtain ⟨η, hη, Nremove, hremove⟩ := hRemoval q (F.erase e) hf' (γ/2) hγ'
    obtain ⟨Ncount, hcount⟩ := few_deleted_copies_eventually hr hF he η hη
    obtain ⟨Nrest, hrest⟩ := ih (fun _ ht => hsub (mem_insert_of_mem ht)) (γ/2) hγ'
    refine ⟨max Nrest (max Nremove Ncount), ?_⟩
    intro n hn c hc R hR hinj
    obtain ⟨G, hGR, hfreeG, hdelG⟩ := hrest n (by omega) c hc R hR hinj
    have hGin : Set.InjOn c (↑G : Set (Finset (Fin n))) :=
      fun a ha b hb eq => hinj (hGR ha) (hGR hb) eq
    obtain ⟨H, hHG, hfree, hdel⟩ := hremove n (by omega) G
      (fun t ht => hR t (hGR ht)) (hcount n (by omega) c hc G hGin)
    refine ⟨H, hHG.trans hGR, fun t ht => ?_, ?_⟩
    · rcases mem_insert.mp ht with rfl | ht
      · exact hfree
      · intro ⟨z, hz⟩
        exact hfreeG t ht ⟨z, hz.trans hHG⟩
    · have hcard : (R \ H).card = (G \ H).card + (R \ G).card := by
        rw [card_sdiff_of_subset hHG, card_sdiff_of_subset hGR,
          card_sdiff_of_subset (hHG.trans hGR)]
        have h₁ := card_le_card hHG
        have h₂ := card_le_card hGR
        omega
      rw [hcard, Nat.cast_add]
      linarith

private theorem turanDeletionFamily_lower_of_free {r n q : ℕ}
    {F : Hypergraph (Fin q)} {H : Hypergraph (Fin n)} (hH : Uniform r H)
    (hfree : ∀ e ∈ F, Free (F.erase e) H) : H.card ≤ turanDeletionFamily r n F := by
  classical
  unfold turanDeletionFamily
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr
    ⟨mem_powerset.mpr (fun e he => mem_completeEdges.mpr (hH e he)), hfree⟩)

/-- The introductory Erdős–Simonovits–Sós theorem follows from the
non-induced hypergraph removal lemma in the corresponding uniformity. -/
theorem erdosSimonovitsSos_of_removal
    (hRemoval : ∀ r ≥ 2, HypergraphRemoval r) : ErdosSimonovitsSos := by
  classical
  intro r hr q F hF hnonempty ε hε
  by_cases hq : r < q
  · obtain ⟨N, hN⟩ := remove_deleted_family hq (hRemoval r hr) hF F Subset.rfl ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hlo : turanDeletionFamily r n F ≤ antiRamsey r n F :=
      turanDeletionFamily_le_antiRamsey hnonempty
    have hlo' : (turanDeletionFamily r n F : ℝ) ≤ (antiRamsey r n F : ℝ) := by
      exact_mod_cast hlo
    rw [abs_of_nonneg (sub_nonneg.mpr hlo')]
    let bound : ℕ := turanDeletionFamily r n F + ⌊ε * (n : ℝ)^r⌋₊
    have hup : antiRamsey r n F ≤ bound := by
      apply maxColorCount_le
      intro c hc
      obtain ⟨R, hR⟩ := exists_representative r c
      obtain ⟨H, hHR, hfree, hdel⟩ := hN n hn c hc R hR.1 hR.2.1
      have hH : H.card ≤ turanDeletionFamily r n F :=
        turanDeletionFamily_lower_of_free (fun e he => hR.1 e (hHR he)) hfree
      have hNat : (R \ H).card ≤ ⌊ε * (n : ℝ)^r⌋₊ := Nat.le_floor hdel
      rw [← card_of_represents hR, ← card_sdiff_add_card_eq_card hHR]
      dsimp [bound]
      omega
    have hup' : (antiRamsey r n F : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hup
    have hfloor := Nat.floor_le (show 0 ≤ ε * (n : ℝ)^r by positivity)
    dsimp [bound] at hup'
    rw [Nat.cast_add] at hup'
    linarith
  · obtain ⟨e, he⟩ := hnonempty
    have hec := hF e he
    have hel := card_le_univ e
    simp only [Fintype.card_fin] at hel
    have hqr : q = r := by omega
    have hsingle : F = {e} := by
      ext t
      simp only [mem_singleton]
      constructor
      · intro ht
        have htc := hF t ht
        have htU : t = univ := eq_of_subset_of_card_le (subset_univ _)
          (by rw [card_univ, Fintype.card_fin, htc, hqr])
        have heU : e = univ := eq_of_subset_of_card_le (subset_univ _)
          (by rw [card_univ, Fintype.card_fin, hec, hqr])
        exact htU.trans heU.symm
      · rintro rfl
        exact he
    refine ⟨q, fun n hn => ?_⟩
    have ha : antiRamsey r n F = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply maxColorCount_le
      intro c hc
      exfalso
      apply hc
      refine ⟨Fin.castLEEmb hn, ?_⟩
      rw [hsingle, copyEdges, map_singleton]
      intro a ha b hb _
      exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
    have ht := turanDeletionFamily_le_antiRamsey (r := r) (n := n) (F := F) ⟨e, he⟩
    rw [ha] at ht
    rw [ha, Nat.eq_zero_of_le_zero ht]
    simp only [Nat.cast_zero, sub_self, abs_zero]
    positivity

end AntiRamsey
