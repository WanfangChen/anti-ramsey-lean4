import AntiRamsey.ExternalStatements
import AntiRamsey.Intersecting
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the external stability theorem to representative hypergraphs,
as in Lemma 2.5 of the manuscript. -/

namespace AntiRamsey

open Finset

variable {V : Type*} [DecidableEq V]

theorem copyEdges_tightCycleMinus {m : ℕ} (z : Fin m ↪ V) (i : Fin m) :
    copyEdges z (tightCycleMinus m i) = cyclePage z i := by
  unfold copyEdges tightCycleMinus cyclePage
  rw [Finset.map_erase]
  congr 1
  · simp only [cycleEdges, map_eq_image, image_image]
    congr 1
    funext j
    change ((windowVertices j).map (Function.Embedding.refl _)).map z = (windowVertices j).map z
    rw [map_refl]
  · change ((windowVertices i).map (Function.Embedding.refl _)).map z = (windowVertices i).map z
    rw [map_refl]

theorem uniform_tightCycleMinus {m : ℕ} (hm : 4 ≤ m) (i : Fin m) :
    Uniform 4 (tightCycleMinus m i) := by
  intro e he
  obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_erase.mp he).2
  exact card_cycleEdge hm _ j

theorem copyCount_tightCycleMinus_le {m : ℕ} [Fintype V] (hm : 5 ≤ m)
    (i : Fin m) (R : Hypergraph V) (hfree : TwoPageFree m R) :
    copyCount (tightCycleMinus m i) R ≤ (m - 4) * (m ^ m * m) * Fintype.card V ^ (m - 1) := by
  classical
  unfold copyCount
  simpa only [card_empty, Nat.sub_zero] using
    card_page_embeddings_le_pow hm (∅ : Finset V) (by simp) R hfree i
      (univ.filter fun z => copyEdges z (tightCycleMinus m i) ⊆ R)
      (fun z hz => ⟨by simpa only [copyEdges_tightCycleMinus] using (mem_filter.mp hz).2,
        empty_subset _⟩)

theorem pow_four_le_mul_choose (n : ℕ) (hn : 6 ≤ n) :
    (n : ℝ) ^ 4 ≤ 384 * (n.choose 4 : ℝ) := by
  have hchoose := Nat.pow_le_choose (α := ℝ) 4 n
  norm_num [show Nat.factorial 4 = 24 by decide] at hchoose
  have hhalf : (n : ℝ) ≤ 2 * ((n + 1 - 4 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n + 1 - 4) by omega)
  calc
    (n : ℝ) ^ 4 ≤ (2 * ((n + 1 - 4 : ℕ) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hhalf 4
    _ = 16 * ((n + 1 - 4 : ℕ) : ℝ) ^ 4 := by ring
    _ ≤ 384 * (n.choose 4 : ℝ) := by linarith

private theorem symmDiffCard_le_of_subset (R H T : Hypergraph V) (hsub : H ⊆ R) :
    symmDiffCard R T ≤ (R \ H).card + symmDiffCard H T := by
  have h₁ : R \ T ⊆ (R \ H) ∪ (H \ T) := by
    intro v hv
    obtain ⟨hR, hT⟩ := mem_sdiff.mp hv
    by_cases hH : v ∈ H
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hH, hT⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hR, hH⟩)
  have h₂ : T \ R ⊆ T \ H := by
    intro v hv
    obtain ⟨hT, hR⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨hT, fun hH => hR (hsub hH)⟩
  have hc₁ := (card_le_card h₁).trans (card_union_le _ _)
  have hc₂ := card_le_card h₂
  unfold symmDiffCard
  omega

/-- Lemma 2.5. Both external theorems are explicit proof arguments. -/
theorem denseTwoPageStability_of_removal
    (hStability : CHLZZStability) (hRemoval : HypergraphRemoval 4) :
    DenseTwoPageStability := by
  intro k hk δ hδ
  let m := cycleLength k
  have hm : 5 ≤ m := by
    change 5 ≤ 4 * k + 2
    omega
  let i : Fin m := ⟨0, by omega⟩
  obtain ⟨εₛ, hεₛ, Nₛ, hₛ⟩ := hStability k hk i (δ / 2) (by positivity)
  let γ : ℝ := min (δ / 2) (εₛ / 768)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγδ : γ ≤ δ / 2 := min_le_left _ _
  have hγε : 384 * γ ≤ εₛ / 2 := by
    have h : γ ≤ εₛ / 768 := min_le_right _ _
    linarith
  obtain ⟨η, hη, Nᵣ, hᵣ⟩ :=
    hRemoval m (tightCycleMinus m i) (uniform_tightCycleMinus (by omega) i) γ hγ
  let C := (m - 4) * (m ^ m * m)
  obtain ⟨Ncount, hcount⟩ := exists_nat_gt ((C : ℝ) / η)
  refine ⟨εₛ / 2, by positivity, max (max Nₛ Nᵣ) (max 6 Ncount), ?_⟩
  intro n hn R hUniform hFree hDensity
  have hnₛ : Nₛ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnᵣ : Nᵣ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₆ : 6 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hncount : Ncount ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hC : (C : ℝ) ≤ η * (n : ℝ) := by
    have hratio : (C : ℝ) / η ≤ (n : ℝ) := hcount.le.trans (by exact_mod_cast hncount)
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hratio
  have hCopies : (copyCount (tightCycleMinus m i) R : ℝ) ≤ η * (n : ℝ) ^ m := by
    have hnz : m - 1 + 1 = m := by omega
    have hb := copyCount_tightCycleMinus_le hm i R hFree
    simp only [Fintype.card_fin] at hb
    calc
      _ ≤ (C : ℝ) * (n : ℝ) ^ (m - 1) := by exact_mod_cast hb
      _ ≤ (η * (n : ℝ)) * (n : ℝ) ^ (m - 1) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = η * (n : ℝ) ^ m := by
        rw [mul_assoc, ← pow_succ', hnz]
  obtain ⟨H, hHR, hHFree, hDeleted⟩ := hᵣ n hnᵣ R hUniform hCopies
  have hHUniform : Uniform 4 H := fun e he => hUniform e (hHR he)
  have hDeleteDensity : γ * (n : ℝ) ^ 4 ≤ (εₛ / 2) * (n.choose 4 : ℝ) := by
    calc
      _ ≤ γ * (384 * (n.choose 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (pow_four_le_mul_choose n hn₆) hγ.le
      _ = (384 * γ) * (n.choose 4 : ℝ) := by ring
      _ ≤ (εₛ / 2) * (n.choose 4 : ℝ) := mul_le_mul_of_nonneg_right hγε (by positivity)
  have hCard : (H.card : ℝ) + ((R \ H).card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast (Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card hHR)
  have hHDensity : (1 / 2 - εₛ) * (n.choose 4 : ℝ) ≤ (H.card : ℝ) := by
    have hDel := hDeleted.trans hDeleteDensity
    nlinarith
  obtain ⟨X, hXT⟩ := hₛ n hnₛ H hHUniform hHFree hHDensity
  refine ⟨X, ?_⟩
  have hDist : (symmDiffCard R (oddTemplate X) : ℝ) ≤
      ((R \ H).card : ℝ) + (symmDiffCard H (oddTemplate X) : ℝ) := by
    exact_mod_cast symmDiffCard_le_of_subset R H (oddTemplate X) hHR
  have hDel := hDeleted.trans (mul_le_mul_of_nonneg_right hγδ (by positivity : 0 ≤ (n : ℝ) ^ 4))
  nlinarith

end AntiRamsey
