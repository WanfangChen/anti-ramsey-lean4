import AntiRamsey.Reduction
import AntiRamsey.ExternalStatements

namespace AntiRamsey

open Finset

/-- Maximal color count in the paper's convention. Natural-valued colors
represent arbitrary finite color palettes by relabeling the used colors. -/
noncomputable def maxColorCount (r n : ℕ) (P : Coloring (Fin n) ℕ → Prop) : ℕ := by
  classical
  exact ((range ((completeEdges r : Hypergraph (Fin n)).card + 1)).filter
    (fun k => ∃ c, P c ∧ colorCount r c = k)).sup id

theorem colorCount_le_maxColorCount {r n : ℕ} {P : Coloring (Fin n) ℕ → Prop}
    {c : Coloring (Fin n) ℕ} (hc : P c) : colorCount r c ≤ maxColorCount r n P := by
  classical
  have hcard : colorCount r c ≤ (completeEdges r : Hypergraph (Fin n)).card :=
    Finset.card_image_le
  unfold maxColorCount
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), c, hc, rfl⟩)

theorem maxColorCount_le {r n b : ℕ} {P : Coloring (Fin n) ℕ → Prop}
    (h : ∀ c, P c → colorCount r c ≤ b) : maxColorCount r n P ≤ b := by
  classical
  unfold maxColorCount
  apply Finset.sup_le
  intro d hd
  obtain ⟨c, hc, rfl⟩ := (Finset.mem_filter.mp hd).2
  exact h c hc

noncomputable def antiRamseyTightCycle (n m : ℕ) : ℕ :=
  maxColorCount 4 n (NoRainbowCycle m)

def NoRainbowCopy {q n : ℕ} (F : Hypergraph (Fin q)) (c : Coloring (Fin n) ℕ) : Prop :=
  ¬ ∃ f : Fin q ↪ Fin n, Set.InjOn c (↑(copyEdges f F) : Set (Finset (Fin n)))

noncomputable def antiRamsey (r n : ℕ) {q : ℕ} (F : Hypergraph (Fin q)) : ℕ :=
  maxColorCount r n (NoRainbowCopy F)

noncomputable def turanDeletionFamily (r n : ℕ) {q : ℕ} (F : Hypergraph (Fin q)) : ℕ := by
  classical
  exact (((completeEdges r : Hypergraph (Fin n)).powerset).filter
    (fun H => ∀ e ∈ F, Free (F.erase e) H)).sup Finset.card

/-- The elementary lower inequality for the introductory ESS theorem. -/
theorem turanDeletionFamily_le_antiRamsey {r n q : ℕ} {F : Hypergraph (Fin q)}
    (hnonempty : F.Nonempty) : turanDeletionFamily r n F ≤ antiRamsey r n F := by
  classical
  unfold turanDeletionFamily
  apply Finset.sup_le
  intro G hG
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.mp hG
  let index := Fintype.equivFin (Finset (Fin n))
  let c : Coloring (Fin n) ℕ := fun e => if e ∈ G then (index e).val + 1 else 0
  have inj : Set.InjOn c (↑G : Set (Finset (Fin n))) := by
    intro e he f hf h
    change e ∈ G at he
    change f ∈ G at hf
    apply index.injective
    apply Fin.ext
    simp only [c, if_pos he, if_pos hf, Nat.add_right_cancel_iff] at h
    exact h
  have rainbowFree : NoRainbowCopy F c := by
    intro ⟨f, hf⟩
    let emb := (Finset.mapEmbedding f).toEmbedding
    have atMostOne (e e' : Finset (Fin q))
        (he : e ∈ F) (he' : e' ∈ F) (ho : emb e ∉ G) (ho' : emb e' ∉ G) :
        e = e' := by
      apply emb.injective
      apply hf
      · exact Finset.mem_map.mpr ⟨e, he, rfl⟩
      · exact Finset.mem_map.mpr ⟨e', he', rfl⟩
      · simp only [c, if_neg ho, if_neg ho']
    by_cases he : ∃ e ∈ F, emb e ∉ G
    · obtain ⟨e, heF, ho⟩ := he
      apply hfree e heF
      refine ⟨f, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      have ⟨hne, hbF⟩ := Finset.mem_erase.mp hb
      by_contra hn
      exact hne (atMostOne b e hbF heF hn ho)
    · obtain ⟨e, heF⟩ := hnonempty
      apply hfree e heF
      refine ⟨f, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      by_contra hn
      exact he ⟨b, (Finset.mem_erase.mp hb).2, hn⟩
  have hcolors : G.card ≤ colorCount r c := by
    rw [← Finset.card_image_of_injOn inj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.mem_powerset.mp hsub))
  exact hcolors.trans (colorCount_le_maxColorCount rainbowFree)

/-- The Erdős–Simonovits–Sós asymptotic theorem quoted in the introduction.
The two quantities use the same maximum convention as the paper. -/
def ErdosSimonovitsSos : Prop :=
  ∀ r ≥ 2, ∀ q (F : Hypergraph (Fin q)), Uniform r F → F.Nonempty →
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
      |(antiRamsey r n F : ℝ) - (turanDeletionFamily r n F : ℝ)| ≤ ε * (n : ℝ)^r

/-- Theorem 1.3, including the characterization of equality. -/
def MainTheorem (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    antiRamseyTightCycle n (4 * k + 2) = templateBound n + 3 ∧
    ∀ c : Coloring (Fin n) ℕ,
      (NoRainbowCycle (4 * k + 2) c ∧ colorCount 4 c = templateBound n + 3) ↔
        ExtremalColoring n c

/-- The construction and its verification in Lemma 4.1. -/
def LowerConstruction (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    (∃ c : Coloring (Fin n) ℕ, ExtremalColoring n c) ∧
    ∀ c : Coloring (Fin n) ℕ, ExtremalColoring n c →
      NoRainbowCycle (4 * k + 2) c ∧ colorCount 4 c = templateBound n + 3

/-- Assembly of the exact result from the lower construction and the
minimum-degree case. The removal and stability inputs are not assumed here. -/
theorem main_of_reduced_and_construction (k : ℕ)
    (hreduced : ReducedUpperBound k) (hlower : LowerConstruction k) : MainTheorem k := by
  obtain ⟨N, hN⟩ := upper_of_reduced k hreduced
  obtain ⟨L, hL⟩ := hlower
  refine ⟨max N L, fun n hn => ?_⟩
  have hupper := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨⟨c, hc⟩, hconstruction⟩ := hL n (le_trans (le_max_right _ _) hn)
  have hcl := hconstruction c hc
  refine ⟨le_antisymm (maxColorCount_le (fun d hd => (hupper d hd).1)) ?_, ?_⟩
  · exact hcl.2 ▸ colorCount_le_maxColorCount hcl.1
  · intro d
    exact ⟨fun hd => (hupper d hd.1).2 hd.2, hconstruction d⟩

end AntiRamsey
