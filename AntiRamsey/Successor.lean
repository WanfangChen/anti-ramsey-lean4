import AntiRamsey.Propagation
import AntiRamsey.ReplacementCounting
import AntiRamsey.EmbeddingCompletion
import AntiRamsey.WindowPatterns
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local extension argument for one-vertex replacement. -/

namespace AntiRamsey

open Finset
open scoped BigOperators

variable {n : ℕ}

/-- The color-rigidity part of Lemma 3.1. The replacement vertex has already
passed the missing-degree tests. -/
def SuccessorColorRigidity (k : ℕ) : Prop :=
  ForSmallParameters (fun ε ρ₀ ρ₁ =>
    ∃ N : ℕ, ∀ n ≥ N, ∀ (χ : Coloring (Fin n) ℕ)
      (R : Hypergraph (Fin n)) (X : Finset (Fin n)),
      NoRainbowCycle (4*k+2) χ → Represents 4 χ R → MissingVertexBounds X R ε →
      ∀ a b c d w : Fin n,
        let M := oddTemplate X \ R
        let e : Finset (Fin n) := {a,b,c,d}
        let e' := insert w (e.erase d)
        AdmissibleOrder X M a b c d (ρ₁ * (n : ℝ)) →
        smallPairs M e (ρ₀ * (n : ℝ)^2) →
        w ∉ e → (w ∈ X ↔ d ∈ X) →
        smallPairs M e' (ρ₀ * (n : ℝ)^2) →
        (∀ p : Finset (Fin n), p ⊆ e → p.card = 2 →
          (degree M (insert w p) : ℝ) ≤ ρ₁ * (n : ℝ)) →
        χ e' = χ e)

private noncomputable def degreeTestFailures (M : Hypergraph (Fin n)) (e : Finset (Fin n))
    (r : ℕ) (threshold : ℝ) : Finset (Fin n) := by
  classical
  exact (e.powersetCard r).biUnion
    fun s => (sᶜ).filter fun w => threshold < (degree M (insert w s) : ℝ)

private theorem passes_degreeTest {M : Hypergraph (Fin n)} {e s : Finset (Fin n)}
    {r : ℕ} {threshold : ℝ} {w : Fin n}
    (passes : w ∉ degreeTestFailures M e r threshold)
    (sub : s ⊆ e) (card : s.card = r) (fresh : w ∉ s) :
    (degree M (insert w s) : ℝ) ≤ threshold := by
  classical
  by_contra h
  apply passes
  exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨sub,card⟩,
    mem_filter.mpr ⟨mem_compl.mpr fresh, lt_of_not_ge h⟩⟩

private theorem missing_uniform (X : Finset (Fin n)) (R : Hypergraph (Fin n)) :
    Uniform 4 (oddTemplate X \ R) := by
  intro e he
  exact (mem_oddTemplate_iff.mp (mem_sdiff.mp he).1).1

/-- The degree estimates discard at most \(12[(ρ₀/ρ₁+ε/ρ₀)n+1]\) vertices.
Thus proving color rigidity for vertices passing these tests suffices. -/
theorem successor_of_color_rigidity (k : ℕ) (rigid : SuccessorColorRigidity k) :
    SuccessorBound k := by
  classical
  refine ⟨12, by norm_num, ?_⟩
  obtain ⟨a₁,ha₁,h₁⟩ := rigid
  refine ⟨a₁,ha₁,?_⟩
  intro ρ₁ p₁
  obtain ⟨a₀,ha₀,h₀⟩ := h₁ ρ₁ p₁
  refine ⟨a₀,ha₀,?_⟩
  intro ρ₀ p₀
  obtain ⟨aε,haε,hε⟩ := h₀ ρ₀ p₀
  refine ⟨aε,haε,?_⟩
  intro ε pε
  obtain ⟨N,hN⟩ := hε ε pε
  refine ⟨max N 1,?_⟩
  intro n hn χ R X noRainbow representative missing a b c d
  dsimp only
  intro order pair
  let M := oddTemplate X \ R
  let e : Finset (Fin n) := {a,b,c,d}
  let P := ρ₀ * (n : ℝ)^2
  let T := ρ₁ * (n : ℝ)
  let S := degreeTestFailures M e 1 P
  let Q := degreeTestFailures M e 2 T
  have hr₀ : 0 < ρ₀ := p₀.1
  have hr₁ : 0 < ρ₁ := p₁.1
  have hεpos : 0 < ε := pε.1
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
  have hp : 0 < P := by dsimp [P]; positivity
  have ht : 0 < T := by dsimp [T]; positivity
  have uniform := missing_uniform X R
  have he : e.card = 4 := order.1
  have upperS : (S.card : ℝ) ≤ 12 * (ε/ρ₀) * n := by
    have test := card_high_degree_union_le M uniform (e.powersetCard 1) 1 P
      (ε * (n : ℝ)^3) hp (fun s hs => (mem_powersetCard.mp hs).2) (by
        intro s hs
        obtain ⟨v,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
        exact missing.2.2 v)
    change (S.card : ℝ) ≤ _ at test
    refine test.trans_eq ?_
    rw [card_powersetCard, he]
    dsimp [P]
    norm_num
    field_simp
    ring
  have upperQ : (Q.card : ℝ) ≤ 12 * (ρ₀/ρ₁) * n := by
    have test := card_high_degree_union_le M uniform (e.powersetCard 2) 2 T
      P ht (fun s hs => (mem_powersetCard.mp hs).2) (by
        intro s hs
        exact pair s (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2)
    change (Q.card : ℝ) ≤ _ at test
    refine test.trans_eq ?_
    rw [card_powersetCard, he, show Nat.choose 4 2 = 6 by decide]
    dsimp [P,T]
    field_simp
    ring
  have cover : failedReplacements X χ M e d P T ⊆ (e ∪ S) ∪ Q := by
    intro w hw
    obtain ⟨same,failed⟩ := (mem_filter.mp hw).2
    by_contra missingUnion
    have hE : w ∉ e := fun h => missingUnion (mem_union_left _ (mem_union_left _ h))
    have hS : w ∉ S := fun h => missingUnion (mem_union_left _ (mem_union_right _ h))
    have hQ : w ∉ Q := fun h => missingUnion (mem_union_right _ h)
    let e' := insert w (e.erase d)
    have newPairs : smallPairs M e' P := by
      intro p hp' hc
      by_cases hwp : w ∈ p
      · let s := p.erase w
        have hs : s ⊆ e := by
          intro x hx
          obtain ⟨hneq,hx⟩ := mem_erase.mp hx
          rcases mem_insert.mp (hp' hx) with same | hx
          · exact (hneq same).elim
          · exact (mem_erase.mp hx).2
        have hcs : s.card = 1 := by
          change (p.erase w).card = 1
          rw [card_erase_of_mem hwp,hc]
        have hnew := passes_degreeTest hS hs hcs (notMem_erase _ _)
        rwa [insert_erase hwp] at hnew
      · apply pair p _ hc
        intro v hv
        have hne : v ≠ w := fun h => hwp (h ▸ hv)
        exact (mem_erase.mp ((mem_insert.mp (hp' hv)).resolve_left hne)).2
    have newTriples (p : Finset (Fin n)) (sub : p ⊆ e) (card : p.card = 2) :
        (degree M (insert w p) : ℝ) ≤ T :=
      passes_degreeTest hQ sub card (fun h => hE (sub h))
    have hcolor := hN n ((le_max_left _ _).trans hn) χ R X noRainbow representative missing
      a b c d w order pair hE same newPairs newTriples
    exact failed ⟨hE,newPairs,newTriples,hcolor⟩
  have naturalCount := (card_le_card cover).trans
    ((card_union_le (e ∪ S) Q).trans (Nat.add_le_add_right (card_union_le e S) _))
  have total : ((failedReplacements X χ M e d P T).card : ℝ) ≤
      (e.card : ℝ) + (S.card : ℝ) + (Q.card : ℝ) := by exact_mod_cast naturalCount
  change ((failedReplacements X χ M e d P T).card : ℝ) ≤ _
  calc
    _ ≤ (e.card : ℝ) + (S.card : ℝ) + (Q.card : ℝ) := total
    _ ≤ 4 + 12 * (ε/ρ₀) * n + 12 * (ρ₀/ρ₁) * n := by
      rw [he]
      exact add_le_add (add_le_add (show (4 : ℝ) ≤ 4 from le_rfl) upperS) upperQ
    _ ≤ 12 * (ρ₀/ρ₁ + ε/ρ₀ + 1/(n : ℝ)) * (n : ℝ) := by
      have one : 1/(n : ℝ) * n = 1 := by field_simp
      nlinarith

private def windowCopies {m : ℕ} (C : Finset (Fin m ↪ Fin n)) (i : Fin m)
    (e : Finset (Fin n)) : Finset (Fin m ↪ Fin n) :=
  C.filter fun z => cycleEdge z i = e

private theorem window_within_range {m : ℕ} (z : Fin m ↪ Fin n) (i : Fin m) :
    cycleEdge z i ⊆ univ.map z := by
  exact map_subset_map.mpr (subset_univ _)

private theorem fixedWindow_count {m : ℕ} (hm : 0 < m) (seed : Finset (Fin n))
    (hseed : seed.card = 5) (C : Finset (Fin m ↪ Fin n))
    (seedCovered : ∀ z ∈ C, seed ⊆ univ.map z) (i : Fin m) (e : Finset (Fin n))
    (he : e.card = 4) :
    (windowCopies C i e).card ≤ m^10 * n^(m - (seed ∪ e).card) := by
  classical
  have hsize := card_union_le seed e
  rw [hseed, he] at hsize
  have hcount := card_embeddings_containing_le hm (seed ∪ e) (windowCopies C i e) (by
    intro z hz
    have ⟨hC,hw⟩ := mem_filter.mp hz
    exact union_subset (seedCovered z hC) (hw ▸ window_within_range z i))
  simp only [Fintype.card_fin] at hcount
  apply hcount.trans
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem equal_window_union_card {m : ℕ} (hm : 4 ≤ m)
    (seed : Finset (Fin n)) (hseed : seed.card = 5)
    (z : Fin m ↪ Fin n) (i : Fin m) (F : Finset (Fin n))
    (hi : cycleEdge z i ∩ seed = F) :
    (seed ∪ cycleEdge z i).card = 9 - F.card := by
  have h := card_union_add_card_inter seed (cycleEdge z i)
  rw [inter_comm, hi, hseed, card_cycleEdge hm] at h
  omega

private theorem bound_missing_completions {m : ℕ} (hm : 6 ≤ m)
    (seed : Finset (Fin n)) (hseed : seed.card = 5) (C : Finset (Fin m ↪ Fin n))
    (nonempty : C.Nonempty) (seedCovered : ∀ z ∈ C, seed ⊆ univ.map z) (i : Fin m)
    (F : Finset (Fin n)) (overlap : ∀ z ∈ C, cycleEdge z i ∩ seed = F)
    (small : F.card ≤ 3) (M : Hypergraph (Fin n)) (hM : Uniform 4 M)
    (δ : ℝ) (degreeBound : (degree M F : ℝ) ≤ δ * (n : ℝ)^(4-F.card)) :
    ((C.filter fun z => cycleEdge z i ∈ M).card : ℝ) ≤
      (m : ℝ)^10 * δ * (n : ℝ)^(m-5) := by
  classical
  let bad := C.filter (fun z => cycleEdge z i ∈ M)
  let B := M.filter (fun E => F ⊆ E)
  let L := m^10 * n^(m-(9-F.card))
  obtain ⟨z₀,hz₀⟩ := nonempty
  have hsub := union_subset (seedCovered z₀ hz₀) (window_within_range z₀ i)
  have hsize := card_le_card hsub
  rw [equal_window_union_card (by omega) seed hseed z₀ i F (overlap z₀ hz₀),
    card_map, card_univ, Fintype.card_fin] at hsize
  have count : bad.card ≤ B.card * L := by
    apply card_le_mul_of_fibers_le bad B (fun z => cycleEdge z i) L
    · intro z hz
      obtain ⟨hzC,hzM⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hzM,?_⟩
      rw [← overlap z hzC]
      exact inter_subset_left
    · intro e he
      let fiber := bad.filter (fun z => cycleEdge z i = e)
      change fiber.card ≤ L
      by_cases hnon : fiber.Nonempty
      · obtain ⟨z,hz⟩ := hnon
        obtain ⟨hzbad,hze⟩ := mem_filter.mp hz
        have hzC := (mem_filter.mp hzbad).1
        have hE : (seed ∪ e).card = 9 - F.card := by
          rw [← hze]
          exact equal_window_union_card (by omega) seed hseed z i F (overlap z hzC)
        have hsub : fiber ⊆ windowCopies C i e := by
          intro y hy
          obtain ⟨hyB,hye⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨(mem_filter.mp hyB).1,hye⟩
        apply (card_le_card hsub).trans
        have cap := fixedWindow_count (by omega) seed hseed C seedCovered i e (hM e (mem_filter.mp he).1)
        rw [hE] at cap
        exact cap
      · simp [not_nonempty_iff_eq_empty.mp hnon]
  change (bad.card : ℝ) ≤ _
  have power : 4 - F.card + (m - (9 - F.card)) = m - 5 := by omega
  calc
    _ ≤ (B.card : ℝ) * ((m : ℝ)^10 * (n : ℝ)^(m-(9-F.card))) := by
      exact_mod_cast count
    _ ≤ (δ * (n : ℝ)^(4-F.card)) * ((m : ℝ)^10 * (n : ℝ)^(m-(9-F.card))) := by
      exact mul_le_mul_of_nonneg_right degreeBound (by positivity)
    _ = (m : ℝ)^10 * δ * (n : ℝ)^(m-5) := by
      rw [← power, pow_add]
      ring

private theorem bound_color_completions {m : ℕ} (hm : 6 ≤ m) (hn : 1 ≤ n)
    (seed : Finset (Fin n)) (hseed : seed.card = 5) (C : Finset (Fin m ↪ Fin n))
    (seedCovered : ∀ z ∈ C, seed ⊆ univ.map z) (i : Fin m)
    (small : ∀ z ∈ C, (cycleEdge z i ∩ seed).card ≤ 3)
    (χ : Coloring (Fin n) ℕ) (R : Hypergraph (Fin n)) (hR : Represents 4 χ R)
    (x y : ℕ) :
    (C.filter fun z => cycleEdge z i ∈ R ∧ χ (cycleEdge z i) ∈ ({x,y} : Finset ℕ)).card ≤
      2 * (m^10 * n^(m-6)) := by
  classical
  let B := R.filter (fun e => χ e ∈ ({x,y} : Finset ℕ))
  let bad := C.filter (fun z => cycleEdge z i ∈ R ∧ χ (cycleEdge z i) ∈ ({x,y} : Finset ℕ))
  have hB : B.card ≤ 2 := by
    have hB' : B.card ≤ ({x,y} : Finset ℕ).card := by
      apply card_le_card_of_injOn χ
      · intro e he
        exact (mem_filter.mp he).2
      · intro e he f hf eq
        change e ∈ B at he
        change f ∈ B at hf
        exact hR.2.1 (mem_filter.mp he).1 (mem_filter.mp hf).1 eq
    exact hB'.trans ((card_insert_le x {y}).trans (by simp))
  change bad.card ≤ _
  have count : bad.card ≤ B.card * (m^10 * n^(m-6)) := by
    apply card_le_mul_of_fibers_le bad B (fun z => cycleEdge z i) (m^10 * n^(m-6))
    · intro z hz
      exact mem_filter.mpr (mem_filter.mp hz).2
    · intro e he
      let fiber := bad.filter (fun z => cycleEdge z i = e)
      change fiber.card ≤ _
      by_cases hnon : fiber.Nonempty
      · obtain ⟨z,hz⟩ := hnon
        obtain ⟨hzbad,hze⟩ := mem_filter.mp hz
        have hzC := (mem_filter.mp hzbad).1
        have hsmall := small z hzC
        have hsize : 6 ≤ (seed ∪ e).card := by
          rw [← hze, equal_window_union_card (by omega) seed hseed z i _ rfl]
          omega
        have hsub : fiber ⊆ windowCopies C i e := by
          intro y hy
          obtain ⟨hyB,hye⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨(mem_filter.mp hyB).1,hye⟩
        have hcap := fixedWindow_count (by omega) seed hseed C seedCovered i e (hR.1 e (mem_filter.mp he).1)
        apply (card_le_card hsub).trans (hcap.trans _)
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right hn (by omega)
      · simp [not_nonempty_iff_eq_empty.mp hnon]
  exact count.trans (Nat.mul_le_mul_right _ hB)

/-- A candidate family with enough members forces the two designated colors
to agree. The assumptions on each window concern only its fixed vertices,
so the same argument applies to both part-word constructions. -/
theorem sameColor_of_abundant_successor_embeddings {m : ℕ} (hm : 6 ≤ m) (hn : 1 ≤ n)
    (χ : Coloring (Fin n) ℕ) (R : Hypergraph (Fin n)) (X : Finset (Fin n))
    (noRainbow : NoRainbowCycle m χ) (representative : Represents 4 χ R)
    (e e' seed : Finset (Fin n)) (hseed : seed.card = 5)
    (C : Finset (Fin m ↪ Fin n)) (nonempty : C.Nonempty)
    (seedCovered : ∀ z ∈ C, seed ⊆ univ.map z)
    (firstWindows : ∀ z ∈ C, cycleEdge z ⟨0,by omega⟩ = e' ∧ cycleEdge z ⟨1,by omega⟩ = e)
    (templateWindows : ∀ z ∈ C, ∀ i : Fin m, 2 ≤ i.val → cycleEdge z i ∈ oddTemplate X)
    (support : Fin m → Finset (Fin n)) (δ : ℝ)
    (overlap : ∀ z ∈ C, ∀ i : Fin m, 2 ≤ i.val → cycleEdge z i ∩ seed = support i)
    (smallSupport : ∀ i : Fin m, 2 ≤ i.val → (support i).card ≤ 3)
    (degreeBound : ∀ i : Fin m, 2 ≤ i.val →
      (degree (oddTemplate X \ R) (support i) : ℝ) ≤
        δ * (n : ℝ)^(4-(support i).card))
    (large : (m : ℝ) * ((m : ℝ)^10 * δ * (n : ℝ)^(m-5) +
        2 * ((m : ℝ)^10 * (n : ℝ)^(m-6))) < (C.card : ℝ)) :
    χ e' = χ e := by
  classical
  let M := oddTemplate X \ R
  let I := (univ : Finset (Fin m)).filter fun i => 2 ≤ i.val
  let absent (i : Fin m) := C.filter (fun z => cycleEdge z i ∈ M)
  let conflicts (i : Fin m) := C.filter
    (fun z => cycleEdge z i ∈ R ∧ χ (cycleEdge z i) ∈ ({χ e', χ e} : Finset ℕ))
  let bad := I.biUnion (fun i => absent i ∪ conflicts i)
  let budget := (m : ℝ)^10 * δ * (n : ℝ)^(m-5) + 2 * ((m : ℝ)^10 * (n : ℝ)^(m-6))
  have absentBound (i : Fin m) (hi : 2 ≤ i.val) :
      ((absent i).card : ℝ) ≤ (m : ℝ)^10 * δ * (n : ℝ)^(m-5) :=
    bound_missing_completions hm seed hseed C nonempty seedCovered i (support i)
      (fun z hz => overlap z hz i hi) (smallSupport i hi) M (missing_uniform X R)
      δ (degreeBound i hi)
  have conflictBound (i : Fin m) (hi : 2 ≤ i.val) :
      ((conflicts i).card : ℝ) ≤ 2 * ((m : ℝ)^10 * (n : ℝ)^(m-6)) := by
    have h := bound_color_completions hm hn seed hseed C seedCovered i (by
      intro z hz
      rw [overlap z hz i hi]
      exact smallSupport i hi) χ R representative (χ e') (χ e)
    exact_mod_cast h
  have perPosition (i : Fin m) (hi : i ∈ I) : (((absent i ∪ conflicts i).card : ℕ) : ℝ) ≤ budget := by
    have slot := (mem_filter.mp hi).2
    have hu : ((absent i ∪ conflicts i).card : ℝ) ≤
        ((absent i).card : ℝ) + ((conflicts i).card : ℝ) := by
      exact_mod_cast card_union_le (absent i) (conflicts i)
    exact hu.trans (add_le_add (absentBound i slot) (conflictBound i slot))
  have budget_nonneg : 0 ≤ budget := by
    let i : Fin m := ⟨2, by omega⟩
    exact (Nat.cast_nonneg _).trans (perPosition i (mem_filter.mpr ⟨mem_univ _, by simp [i]⟩))
  have hI : (I.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show I.card ≤ m from (card_le_univ I).trans_eq (Fintype.card_fin _))
  have bound : (bad.card : ℝ) ≤ (m : ℝ) * budget := by
    calc
      _ ≤ ∑ i ∈ I, ((absent i ∪ conflicts i).card : ℝ) := by
        exact_mod_cast card_biUnion_le (s := I) (t := fun i => absent i ∪ conflicts i)
      _ ≤ ∑ _i ∈ I, budget := sum_le_sum perPosition
      _ = (I.card : ℝ) * budget := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hI budget_nonneg
  have cardLess : bad.card < C.card := by exact_mod_cast (bound.trans_lt large)
  obtain ⟨z,hz,hgood⟩ : ∃ z ∈ C, z ∉ bad := by
    by_contra no
    apply (not_le_of_gt cardLess)
    apply card_le_card
    intro z hz
    by_contra hz'
    exact no ⟨z,hz,hz'⟩
  apply sameColor_of_rainbowCompletion noRainbow representative.2.1 z
  intro a ha hne' hne
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  have hi : 2 ≤ i.val := by
    by_contra h
    have small : i.val = 0 ∨ i.val = 1 := by omega
    rcases small with h0 | h1
    · have hi0 : i = ⟨0,by omega⟩ := Fin.ext h0
      exact hne' (hi0.symm ▸ (firstWindows z hz).1)
    · have hi1 : i = ⟨1,by omega⟩ := Fin.ext h1
      exact hne (hi1.symm ▸ (firstWindows z hz).2)
  have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hR : cycleEdge z i ∈ R := by
    by_contra outside
    have hM : cycleEdge z i ∈ M := mem_sdiff.mpr ⟨templateWindows z hz i hi,outside⟩
    exact hgood (mem_biUnion.mpr ⟨i,hiI,mem_union_left _ (mem_filter.mpr ⟨hz,hM⟩)⟩)
  have hχ : χ (cycleEdge z i) ∉ ({χ e', χ e} : Finset ℕ) := by
    intro h
    exact hgood (mem_biUnion.mpr ⟨i,hiI,mem_union_right _ (mem_filter.mpr ⟨hz,hR,h⟩)⟩)
  exact ⟨hR, by intro h; apply hχ; simp [h], by intro h; apply hχ; simp [h]⟩


variable {m : ℕ}

/-- The prescribed positions of the two even windows and their union. -/
private def seedSlot (hm : 5 ≤ m) (j : Fin 5) : Fin m :=
  ⟨j.val, j.isLt.trans_le hm⟩

private def seedSlots (hm : 5 ≤ m) : Finset (Fin m) := univ.image (seedSlot hm)

private theorem seedSlot_inj (hm : 5 ≤ m) : Function.Injective (seedSlot hm) :=
  fun _ _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h)

private theorem card_seedSlots (hm : 5 ≤ m) : (seedSlots hm).card = 5 := by
  rw [seedSlots, card_image_of_injective _ (seedSlot_inj hm)]
  simp

private def seedOverlap (hm : 5 ≤ m) (i : Fin m) : Finset (Fin 5) :=
  univ.filter fun j => seedSlot hm j ∈ windowVertices i

private theorem window_interval (hm : 6 ≤ m) (i j : Fin m) :
    j ∈ windowVertices i ↔
      (i.val ≤ j.val ∧ j.val < i.val + 4) ∨ j.val + m < i.val + 4 := by
  rw [mem_windowVertices]
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · rintro ⟨d,hd,eq⟩
    have hv : (i.val + d) % m = j.val := congrArg Fin.val eq
    by_cases low : i.val + d < m
    · rw [Nat.mod_eq_of_lt low] at hv
      omega
    · rw [Nat.mod_eq_sub_mod (show m ≤ i.val + d by omega),
        Nat.mod_eq_of_lt (show i.val + d - m < m by omega)] at hv
      omega
  · rintro (⟨hle,hlt⟩ | wrap)
    · refine ⟨j.val - i.val,by omega,Fin.ext ?_⟩
      change (i.val + (j.val - i.val)) % m = _
      rw [show i.val + (j.val - i.val) = j.val by omega,Nat.mod_eq_of_lt hj]
    · refine ⟨j.val + m - i.val,by omega,Fin.ext ?_⟩
      change (i.val + (j.val + m - i.val)) % m = _
      rw [show i.val + (j.val + m - i.val) = j.val + m by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt hj]

/-- Intersections of the remaining four-windows with the five prescribed positions. -/
private def seedTable (m i : ℕ) : Finset (Fin 5) :=
  if i = 2 then {2,3,4}
  else if i + 1 = m then {0,1,2}
  else if m = 6 then
    if i = 3 then {0,3,4} else {0,1,4}
  else if i = 3 then {3,4}
  else if i = 4 then {4}
  else if i + 2 = m then {0,1}
  else if i + 3 = m then {0}
  else ∅

private theorem seedOverlap_eq_table (hm : 6 ≤ m) (gap : m = 6 ∨ 10 ≤ m)
    (i : Fin m) (hi : 2 ≤ i.val) :
    seedOverlap (by omega) i = seedTable m i.val := by
  have hi' := i.isLt
  ext j
  simp only [seedOverlap, mem_filter, mem_univ, true_and, window_interval hm]
  change ((i.val ≤ j.val ∧ j.val < i.val + 4) ∨ j.val + m < i.val + 4) ↔ _
  unfold seedTable
  split_ifs <;> fin_cases j <;> simp only [mem_insert, mem_singleton, notMem_empty, Fin.ext_iff] <;>
    norm_num [Fin.val_natCast] <;> omega

private theorem seedOverlap_first (hm : 6 ≤ m) (i : Fin m) (hi : i.val ≤ 1) :
    seedOverlap (by omega) i = if i.val = 0 then {0,1,2,3} else {1,2,3,4} := by
  ext j
  simp only [seedOverlap, mem_filter, mem_univ, true_and, window_interval hm]
  change ((i.val ≤ j.val ∧ j.val < i.val + 4) ∨ j.val + m < i.val + 4) ↔ _
  split_ifs <;> fin_cases j <;> simp only [mem_insert, mem_singleton, Fin.ext_iff] <;>
    norm_num [Fin.val_natCast] <;> omega

private theorem seed_window_inter (hm : 5 ≤ m) (z : Fin m ↪ Fin n)
    (labels : Fin 5 → Fin n) (hz : ∀ j, z (seedSlot hm j) = labels j)
    (i : Fin m) :
    cycleEdge z i ∩ univ.image labels = (seedOverlap hm i).image labels := by
  ext v
  simp only [mem_inter, cycleEdge, mem_map, mem_image, mem_univ, true_and,
    seedOverlap, mem_filter]
  constructor
  · rintro ⟨⟨p,hp,hpv⟩,⟨s,hsv⟩⟩
    have eq : seedSlot hm s = p := z.injective ((hz s).trans (hsv.trans hpv.symm))
    exact ⟨s, eq ▸ hp, hsv⟩
  · rintro ⟨s,hs,hsv⟩
    exact ⟨⟨seedSlot hm s,hs,(hz s).trans hsv⟩,⟨s,hsv⟩⟩

private theorem first_window_image (hm : 6 ≤ m) (z : Fin m ↪ Fin n)
    (labels : Fin 5 → Fin n) (hz : ∀ j, z (seedSlot (by omega) j) = labels j)
    (i : Fin m) (hi : i.val ≤ 1) :
    cycleEdge z i =
      if i.val = 0 then {labels 0,labels 1,labels 2,labels 3}
      else {labels 1,labels 2,labels 3,labels 4} := by
  have sub : cycleEdge z i ⊆ univ.image labels := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    have hJ : j.val < 5 := by
      have h := (window_interval hm i j).mp hj
      omega
    refine mem_image.mpr ⟨⟨j.val,hJ⟩,mem_univ _,?_⟩
    exact (hz ⟨j.val,hJ⟩).symm
  rw [← inter_eq_left.mpr sub, seed_window_inter (by omega) z labels hz,
    seedOverlap_first hm i hi]
  split_ifs <;> simp

private theorem labels_image (w a b c d : Fin n) :
    (univ : Finset (Fin 5)).image ![w,a,b,c,d] = {w,a,b,c,d} := by
  ext x
  simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

private theorem labels_injective {w a b c d : Fin n}
    (he : ({a,b,c,d} : Finset (Fin n)).card = 4)
    (hw : w ∉ ({a,b,c,d} : Finset (Fin n))) :
    Function.Injective (![w,a,b,c,d] : Fin 5 → Fin n) := by
  have card : ((univ : Finset (Fin 5)).image ![w,a,b,c,d]).card =
      (univ : Finset (Fin 5)).card := by
    rw [labels_image, card_insert_of_notMem hw, he]
    simp
  simpa only [coe_univ, Set.injOn_univ] using card_image_iff.mp card

private theorem total_missing_bound (M : Hypergraph (Fin n)) (hM : Uniform 4 M) (δ : ℝ)
    (hv : ∀ v : Fin n, (degree M {v} : ℝ) ≤ δ * (n : ℝ)^3) (hn : 0 ≤ δ) :
    (M.card : ℝ) ≤ δ * (n : ℝ)^4 := by
  have count : ∑ v : Fin n, (degree M {v} : ℝ) = (M.card : ℝ) * 4 := by
    exact_mod_cast sum_vertex_degrees_eq 4 M hM
  have le := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n))) => hv v
  rw [count, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at le
  have h : 0 ≤ δ * (n : ℝ)^4 := by positivity
  nlinarith

private theorem seed_support_bounds (hm : 6 ≤ m) (gap : m = 6 ∨ 10 ≤ m)
    (i : Fin m) (hi : 2 ≤ i.val) (a b c d w : Fin n) (M : Hypergraph (Fin n)) (δ : ℝ)
    (card : ({a,b,c,d} : Finset (Fin n)).card = 4)
    (hw : w ∉ ({a,b,c,d} : Finset (Fin n)))
    (mark : (degree M {b,c,d} : ℝ) ≤ δ * (n : ℝ))
    (pairs : smallPairs M {a,b,c,d} (δ * (n : ℝ)^2))
    (newPairs : smallPairs M (insert w (({a,b,c,d} : Finset (Fin n)).erase d)) (δ * (n : ℝ)^2))
    (newTriples : ∀ p : Finset (Fin n), p ⊆ {a,b,c,d} → p.card = 2 →
      (degree M (insert w p) : ℝ) ≤ δ * (n : ℝ))
    (vertex : ∀ v : Fin n, (degree M {v} : ℝ) ≤ δ * (n : ℝ)^3)
    (total : (M.card : ℝ) ≤ δ * (n : ℝ)^4) :
    let F := (seedOverlap (by omega : 5 ≤ m) i).image ![w,a,b,c,d]
    F.card ≤ 3 ∧ (degree M F : ℝ) ≤ δ * (n : ℝ)^(4-F.card) := by
  let labels : Fin 5 → Fin n := ![w,a,b,c,d]
  have inj := labels_injective card hw
  have ne (i j : Fin 5) (h : i ≠ j) : labels i ≠ labels j :=
    fun eq => h (inj eq)
  change ((seedOverlap _ i).image labels).card ≤ 3 ∧ _
  rw [seedOverlap_eq_table hm gap i hi, card_image_of_injective _ inj]
  unfold seedTable
  split_ifs
  · have h : ({2,3,4} : Finset (Fin 5)).card = 3 := by decide
    norm_num [h]
    exact mark
  · have h : ({0,1,2} : Finset (Fin 5)).card = 3 := by decide
    norm_num [h]
    exact newTriples {a,b} (by simp [insert_subset_iff]) (by
      have neq : a ≠ b := ne 1 2 (by decide)
      rw [card_insert_of_notMem (by simpa using neq), card_singleton])
  · have h : ({0,3,4} : Finset (Fin 5)).card = 3 := by decide
    norm_num [h]
    exact newTriples {c,d} (by simp [insert_subset_iff]) (by
      have neq : c ≠ d := ne 3 4 (by decide)
      rw [card_insert_of_notMem (by simpa using neq), card_singleton])
  · have h : ({0,1,4} : Finset (Fin 5)).card = 3 := by decide
    norm_num [h]
    exact newTriples {a,d} (by simp [insert_subset_iff]) (by
      have neq : a ≠ d := ne 1 4 (by decide)
      rw [card_insert_of_notMem (by simpa using neq), card_singleton])
  · have h : ({3,4} : Finset (Fin 5)).card = 2 := by decide
    norm_num [h]
    exact pairs {c,d} (by simp [insert_subset_iff]) (by
      have neq : c ≠ d := ne 3 4 (by decide)
      rw [card_insert_of_notMem (by simpa using neq), card_singleton])
  · have h : ({4} : Finset (Fin 5)).card = 1 := by decide
    norm_num [h]
    exact vertex d
  · have h : ({0,1} : Finset (Fin 5)).card = 2 := by decide
    norm_num [h]
    exact newPairs {w,a} (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert_self _ _
      · have h : x = a := mem_singleton.mp hx
        subst x
        exact mem_insert_of_mem (mem_erase.mpr ⟨ne 1 4 (by decide), by simp⟩))
      (by
        have neq : w ≠ a := ne 0 1 (by decide)
        rw [card_insert_of_notMem (by simpa using neq), card_singleton])
  · have h : ({0} : Finset (Fin 5)).card = 1 := by decide
    norm_num [h]
    exact vertex w
  · simpa [degree] using total

private theorem samePartLabel_erase {w a b c d : Fin n}
    (labelsInj : Function.Injective (![w,a,b,c,d] : Fin 5 → Fin n)) :
    ({a,b,c,d} : Finset (Fin n)).erase d = {a,b,c} := by
  have h (i j : Fin 5) (hij : i ≠ j) :
      (![w,a,b,c,d] : Fin 5 → Fin n) i ≠ ![w,a,b,c,d] j :=
    fun eq => hij (labelsInj eq)
  have h₁ : a ≠ d := h 1 4 (by decide)
  have h₂ : b ≠ d := h 2 4 (by decide)
  have h₃ : c ≠ d := h 3 4 (by decide)
  ext x
  simp only [mem_erase,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hne,rfl | rfl | rfl | rfl⟩ <;> simp_all
  · rintro (rfl | rfl | rfl) <;> simp_all

private theorem oddTemplate_compl (X : Finset (Fin n)) :
    oddTemplate Xᶜ = oddTemplate X := by
  ext e
  have disj : Disjoint (e ∩ X) (e ∩ Xᶜ) := by
    apply disjoint_left.mpr
    intro v h₁ h₂
    exact (mem_compl.mp (mem_inter.mp h₂).2) (mem_inter.mp h₁).2
  have whole : (e ∩ X) ∪ (e ∩ Xᶜ) = e := by
    ext v
    simp only [mem_union,mem_inter,mem_compl]
    tauto
  have count : partSize X e + partSize Xᶜ e = e.card := by
    rw [partSize, partSize, ← card_union_of_disjoint disj, whole]
  rw [mem_oddTemplate_iff,mem_oddTemplate_iff]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,hp⟩
    exact ⟨h,by omega⟩

private noncomputable def rigidityThreshold (m : ℕ) : ℝ :=
  1 / (4 * (m : ℝ)^11 * (7 : ℝ)^(m-5))

private def rigiditySize (m : ℕ) : ℕ := max (42 + 6*m) (8*m^11*7^(m-5))

private theorem rigidity_abundance (hm : 6 ≤ m) (hn : rigiditySize m ≤ n) (δ : ℝ)
    (hδ : δ < rigidityThreshold m) :
    (m : ℝ) * ((m : ℝ)^10 * δ * (n : ℝ)^(m-5) +
        2 * ((m : ℝ)^10 * (n : ℝ)^(m-6))) < ((n/6 : ℕ) : ℝ)^(m-5) := by
  let A := (m : ℝ)^11
  let D := (7 : ℝ)^(m-5)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have n42 : 42 + 6*m ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : D*A*δ < (1 : ℝ)/4 := by
    have h' : δ < 1 / (4*A*D) := hδ
    have h := (lt_div_iff₀ (show 0 < 4*A*D by positivity)).mp h'
    nlinarith
  have hlarge : 8*A*D ≤ (n : ℝ) := by
    dsimp [A,D]
    exact_mod_cast (show 8*m^11*7^(m-5) ≤ n from (le_max_right _ _).trans hn)
  have hn6 : (n : ℝ) ≤ 7*((n/6 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 7*(n/6) by omega)
  have hpow : (n : ℝ)^(m-5) ≤ D*((n/6 : ℕ) : ℝ)^(m-5) := by
    simpa [D,mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg n) hn6 (m-5)
  have hpart₁ : D*A*δ * (n : ℝ)^(m-5) < (n : ℝ)^(m-5) / 4 := by
    have h := mul_lt_mul_of_pos_right hsmall (pow_pos hnpos (m-5))
    nlinarith
  have hpart₂ : D*A*2 * (n : ℝ)^(m-6) ≤ (n : ℝ)^(m-5) / 4 := by
    have hnA : D*A*2 ≤ (n : ℝ)/4 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hnA (pow_nonneg hnpos.le (m-6))
    rw [show m-5 = (m-6)+1 by omega,pow_succ]
    nlinarith
  have hp : 0 < (n : ℝ)^(m-5) := pow_pos hnpos _
  apply (mul_lt_mul_iff_right₀ hD).mp
  calc
    _ = D*A*δ*(n : ℝ)^(m-5) + D*A*2*(n : ℝ)^(m-6) := by
      dsimp [A]
      ring
    _ < (n : ℝ)^(m-5) / 4 + (n : ℝ)^(m-5) / 4 :=
      add_lt_add_of_lt_of_le hpart₁ hpart₂
    _ ≤ (n : ℝ)^(m-5) := by linarith
    _ ≤ _ := by simpa [mul_comm] using hpow

/-- Instantiate the completion argument using an injective assignment of the five prescribed vertices. -/
private theorem successor_from_part_word {m : ℕ} (hm : 6 ≤ m) (gap : m = 6 ∨ 10 ≤ m)
    (hn : rigiditySize m ≤ n) (χ : Coloring (Fin n) ℕ)
    (R : Hypergraph (Fin n)) (X Y : Finset (Fin n)) (hY : oddTemplate Y = oddTemplate X)
    (balanced : n ≤ 3 * Y.card ∧ n ≤ 3 * Yᶜ.card)
    (noRainbow : NoRainbowCycle m χ) (representative : Represents 4 χ R)
    (δ : ℝ) (hδpos : 0 ≤ δ) (hδ : δ < rigidityThreshold m)
    (a b c d w : Fin n) (word : Fin m → Bool)
    (wordParity : ∀ i, 2 ≤ i.val → ¬ Even (windowCount word i))
    (wordSeed : ∀ j : Fin 5, decide ((![w,a,b,c,d] : Fin 5 → Fin n) j ∈ Y) =
      word (seedSlot (by omega : 5 ≤ m) j))
    (card : ({a,b,c,d} : Finset (Fin n)).card = 4)
    (hw : w ∉ ({a,b,c,d} : Finset (Fin n)))
    (mark : (degree (oddTemplate X \ R) {b,c,d} : ℝ) ≤ δ * (n : ℝ))
    (pairs : smallPairs (oddTemplate X \ R) {a,b,c,d} (δ * (n : ℝ)^2))
    (newPairs : smallPairs (oddTemplate X \ R)
      (insert w (({a,b,c,d} : Finset (Fin n)).erase d)) (δ * (n : ℝ)^2))
    (newTriples : ∀ p : Finset (Fin n), p ⊆ {a,b,c,d} → p.card = 2 →
      (degree (oddTemplate X \ R) (insert w p) : ℝ) ≤ δ * (n : ℝ))
    (vertex : ∀ v : Fin n, (degree (oddTemplate X \ R) {v} : ℝ) ≤ δ * (n : ℝ)^3) :
    χ (insert w (({a,b,c,d} : Finset (Fin n)).erase d)) = χ {a,b,c,d} := by
  classical
  let M := oddTemplate X \ R
  let labels : Fin 5 → Fin n := ![w,a,b,c,d]
  let allowed : Fin m → Finset (Fin n) := fun i => if word i then Y else Yᶜ
  let base : Fin m → Fin n := fun i => if h : i.val < 5 then labels ⟨i.val,h⟩ else d
  let fixed := seedSlots (by omega : 5 ≤ m)
  let C := extendingEmbeddings allowed fixed base
  let support (i : Fin m) := (seedOverlap (by omega : 5 ≤ m) i).image labels
  have labelsInj := labels_injective card hw
  have hbase (j : Fin 5) : base (seedSlot (by omega) j) = labels j := by
    simp only [base,seedSlot,dif_pos j.isLt]
  have slotsCover (j : Fin 5) : seedSlot (by omega) j ∈ fixed :=
    mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have fixedInj : Set.InjOn base (↑fixed : Set (Fin m)) := by
    intro i hi j hj eq
    change i ∈ univ.image (seedSlot (by omega)) at hi
    change j ∈ univ.image (seedSlot (by omega)) at hj
    obtain ⟨s,_,hs⟩ := mem_image.mp hi
    obtain ⟨t,_,ht⟩ := mem_image.mp hj
    have eqLabels : labels s = labels t :=
      (hbase s).symm.trans ((congrArg base hs).trans (eq.trans
        ((congrArg base ht).symm.trans (hbase t))))
    exact hs.symm.trans ((congrArg _ (labelsInj eqLabels)).trans ht)
  have allowedMatch (i : Fin m) (v : Fin n) :
      v ∈ allowed i ↔ decide (v ∈ Y) = word i := by
    cases h : word i <;> simp [allowed,h]
  have fixedAllowed : ∀ i ∈ fixed, base i ∈ allowed i := by
    intro i hi
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    rw [allowedMatch, hbase]
    exact wordSeed s
  have hmin : 42 + 6*m ≤ n := (le_max_left _ _).trans hn
  have hnpos : 1 ≤ n := by omega
  have cardAllowed (i : Fin m) : n/6 + Fintype.card (Fin m) ≤ (allowed i).card := by
    have h₁ := balanced.1
    have h₂ := balanced.2
    simp only [Fintype.card_fin,allowed]
    split_ifs <;> omega
  have manyN : (n/6)^(m-5) ≤ C.card := by
    simpa only [Fintype.card_fin,card_seedSlots] using
      pow_le_card_extendingEmbeddings allowed (n/6) cardAllowed fixed base fixedInj fixedAllowed
  have many : ((n/6 : ℕ) : ℝ)^(m-5) ≤ (C.card : ℝ) := by exact_mod_cast manyN
  have large := (rigidity_abundance hm hn δ hδ).trans_le many
  have cNonempty : C.Nonempty :=
    card_pos.mp (lt_of_lt_of_le (pow_pos (show 0 < n/6 by omega) _) manyN)
  have labelsFixed (z : Fin m ↪ Fin n) (hz : z ∈ C) (j : Fin 5) :
      z (seedSlot (by omega) j) = labels j :=
    ((mem_extendingEmbeddings.mp hz).2 _ (slotsCover j)).trans (hbase j)
  have seedCovered (z : Fin m ↪ Fin n) (hz : z ∈ C) :
      univ.image labels ⊆ univ.map z := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact mem_map.mpr ⟨seedSlot (by omega) j,mem_univ _,labelsFixed z hz j⟩
  have firstWindows (z : Fin m ↪ Fin n) (hz : z ∈ C) :
      cycleEdge z ⟨0,by omega⟩ = insert w (({a,b,c,d} : Finset (Fin n)).erase d) ∧
      cycleEdge z ⟨1,by omega⟩ = {a,b,c,d} := by
    constructor
    · rw [first_window_image hm z labels (labelsFixed z hz) ⟨0,by omega⟩ (by change (0:ℕ) ≤ 1; decide),
        samePartLabel_erase labelsInj]
      rfl
    · rw [first_window_image hm z labels (labelsFixed z hz) ⟨1,by omega⟩ (by change (1:ℕ) ≤ 1; decide)]
      rfl
  have templateWindows (z : Fin m ↪ Fin n) (hz : z ∈ C) (i : Fin m) (hi : 2 ≤ i.val) :
      cycleEdge z i ∈ oddTemplate X := by
    have hpattern (i : Fin m) : decide (z i ∈ Y) = word i :=
      (allowedMatch i (z i)).mp ((mem_extendingEmbeddings.mp hz).1 i)
    rw [← hY]
    by_contra outside
    exact wordParity i hi
      ((cycleEdge_notMem_oddTemplate_iff_word_even (by omega) z Y word hpattern i).mp outside)
  have hCard : (univ.image labels).card = 5 := by
    rw [card_image_of_injective _ labelsInj]
    simp
  have bounds (i : Fin m) (hi : 2 ≤ i.val) :
      (support i).card ≤ 3 ∧ (degree M (support i) : ℝ) ≤ δ * (n : ℝ)^(4-(support i).card) :=
    seed_support_bounds hm gap i hi a b c d w M δ card hw mark pairs newPairs newTriples vertex
      (total_missing_bound M (missing_uniform X R) δ vertex hδpos)
  exact sameColor_of_abundant_successor_embeddings hm hnpos χ R X noRainbow representative
    {a,b,c,d} (insert w (({a,b,c,d} : Finset (Fin n)).erase d)) (univ.image labels) hCard
    C cNonempty seedCovered firstWindows templateWindows support δ
    (fun z hz i _ => seed_window_inter (by omega) z labels (labelsFixed z hz) i)
    (fun i hi => (bounds i hi).1) (fun i hi => (bounds i hi).2) large


private theorem samePart_seed_bit (hm : 5 ≤ m) (j : Fin 5) :
    successorSamePartWord m (seedSlot hm j) = false := by
  have h := j.isLt
  simp [successorSamePartWord,seedSlot,not_le.mpr h]

private theorem splitPart_seed_bit (hm : 5 ≤ m) (j : Fin 5) :
    successorSplitPartWord m (seedSlot hm j) = decide (j.val % 2 = 0) := by
  have h := j.isLt
  simp [successorSplitPartWord,seedSlot,not_le.mpr h]

set_option maxHeartbeats 400000 in
private theorem successor_color_rigidity (k : ℕ) (hk : 1 ≤ k) :
    SuccessorColorRigidity k := by
  classical
  let m := 4*k+2
  have hm : 6 ≤ m := by dsimp [m]; omega
  have gap : m = 6 ∨ 10 ≤ m := by dsimp [m]; omega
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨rigidityThreshold m, by unfold rigidityThreshold; positivity, ?_⟩
  intro ρ₁ p₁
  refine ⟨ρ₁, p₁.1, ?_⟩
  intro ρ₀ p₀
  refine ⟨ρ₀, p₀.1, ?_⟩
  intro ε pε
  refine ⟨rigiditySize m, ?_⟩
  intro n hn χ R X noRainbow representative missing a b c d w
  dsimp only
  intro order pair hw same newPair newTriple
  let e : Finset (Fin n) := {a,b,c,d}
  let M := oddTemplate X \ R
  have card : e.card = 4 := order.1
  have widen (S : Finset (Fin n)) (hp : smallPairs M S (ρ₀ * (n : ℝ)^2)) :
      smallPairs M S (ρ₁ * (n : ℝ)^2) := by
    intro P hP hcard
    exact (hp P hP hcard).trans
      (mul_le_mul_of_nonneg_right p₀.2.le (by positivity))
  have widenVertex (v : Fin n) :
      (degree M {v} : ℝ) ≤ ρ₁ * (n : ℝ)^3 :=
    (missing.2.2 v).trans
      (mul_le_mul_of_nonneg_right (pε.2.trans p₀.2).le (by positivity))
  have xpart : n ≤ 3*X.card ∧ n ≤ 3*Xᶜ.card := by
    simpa only [card_compl,Fintype.card_fin] using
      And.intro missing.1 missing.2.1
  have ypart : n ≤ 3*Xᶜ.card ∧ n ≤ 3*(Xᶜ)ᶜ.card := by
    simpa only [compl_compl] using And.intro xpart.2 xpart.1
  have mark : (degree M {b,c,d} : ℝ) ≤ ρ₁ * (n : ℝ) := order.2.1
  have dv : d ∈ e := by simp [e]
  have av : a ∈ e := by simp [e]
  have bv : b ∈ e := by simp [e]
  have cv : c ∈ e := by simp [e]
  have monochromaticParts (mono : partSize X e = 0 ∨ partSize X e = 4) :
      ∀ v ∈ e, v ∈ X ↔ d ∈ X := by
    rcases mono with empty | full
    · have hempty : e ∩ X = ∅ := card_eq_zero.mp empty
      have outside (v : Fin n) (hv : v ∈ e) : v ∉ X := by
        intro hvx
        have hint : v ∈ e ∩ X := mem_inter.mpr ⟨hv,hvx⟩
        simp [hempty] at hint
      exact fun v hv => ⟨fun h => (outside v hv h).elim, fun h => (outside d dv h).elim⟩
    · have hfull : e ∩ X = e :=
        eq_of_subset_of_card_le inter_subset_left (card.trans_le full.ge)
      have inside (v : Fin n) (hv : v ∈ e) : v ∈ X :=
        (mem_inter.mp (hfull.symm ▸ hv)).2
      exact fun v hv => ⟨fun _ => inside d dv,fun _ => inside v hv⟩
  have proveMono (mono : partSize X e = 0 ∨ partSize X e = 4) :
      χ (insert w (e.erase d)) = χ e := by
    let Y := if d ∈ X then Xᶜ else X
    have template : oddTemplate Y = oddTemplate X := by
      by_cases hd : d ∈ X <;> simp [Y,hd,oddTemplate_compl]
    have balance : n ≤ 3*Y.card ∧ n ≤ 3*Yᶜ.card := by
      by_cases hd : d ∈ X
      · simpa [Y,hd] using ypart
      · simpa [Y,hd] using xpart
    have outside (v : Fin n) (eq : v ∈ X ↔ d ∈ X) : v ∉ Y := by
      by_cases hd : d ∈ X
      · simpa [Y,hd] using eq.mpr hd
      · simpa [Y,hd] using fun h => hd (eq.mp h)
    have outsideA := outside a (monochromaticParts mono a av)
    have outsideB := outside b (monochromaticParts mono b bv)
    have outsideC := outside c (monochromaticParts mono c cv)
    have outsideD := outside d Iff.rfl
    have outsideW := outside w same
    apply successor_from_part_word hm gap hn χ R X Y template balance noRainbow representative
      ρ₁ p₁.1.le p₁.2 a b c d w (successorSamePartWord m)
    · intro i hi even
      have h := (successorSamePartWord_even k hk i).mp even
      omega
    · intro j
      rw [samePart_seed_bit]
      fin_cases j <;> simp [outsideA,outsideB,outsideC,outsideD,outsideW]
    · exact card
    · exact hw
    · exact mark
    · exact widen e pair
    · exact widen _ newPair
    · exact newTriple
    · exact widenVertex
  rcases order.2.2 with empty | full | ⟨_,ab,cd,separate⟩
  · exact proveMono (Or.inl empty)
  · exact proveMono (Or.inr full)
  let Y := if d ∈ X then X else Xᶜ
  have template : oddTemplate Y = oddTemplate X := by
    by_cases hd : d ∈ X <;> simp [Y,hd,oddTemplate_compl]
  have balance : n ≤ 3*Y.card ∧ n ≤ 3*Yᶜ.card := by
    by_cases hd : d ∈ X
    · simpa [Y,hd] using xpart
    · simpa [Y,hd] using ypart
  have equiv (v : Fin n) : v ∈ Y ↔ (v ∈ X ↔ d ∈ X) := by
    by_cases hd : d ∈ X <;> simp [Y,hd]
  have insideW : w ∈ Y := (equiv w).mpr same
  have insideC : c ∈ Y := (equiv c).mpr cd
  have insideD : d ∈ Y := (equiv d).mpr Iff.rfl
  have outsideA : a ∉ Y := by
    intro ha
    have eq := (equiv a).mp ha
    by_cases hd : d ∈ X
    · exact (separate.mp (eq.mpr hd)) (cd.mpr hd)
    · exact hd (eq.mp (separate.mpr (fun hc => hd (cd.mp hc))))
  have outsideB : b ∉ Y := fun h =>
    outsideA ((equiv a).mpr (ab.trans ((equiv b).mp h)))
  have eqE : ({a,c,b,d} : Finset (Fin n)) = e := by
    ext v
    simp only [e,mem_insert,mem_singleton,or_left_comm]
  have eqMark : ({c,b,d} : Finset (Fin n)) = {b,c,d} := by
    ext v
    simp only [mem_insert,mem_singleton,or_left_comm]
  have h := successor_from_part_word hm gap hn χ R X Y template balance noRainbow representative
    ρ₁ p₁.1.le p₁.2 a c b d w (successorSplitPartWord m) (by
      intro i hi even
      have h := (successorSplitPartWord_even k hk i).mp even
      omega) (by
      intro j
      rw [splitPart_seed_bit]
      fin_cases j <;> simp [insideW,insideC,insideD,outsideA,outsideB])
    (by rwa [eqE]) (by rwa [eqE]) (by rwa [eqMark])
    (by rw [eqE]; exact widen e pair)
    (by rw [eqE]; exact widen _ newPair)
    (by rw [eqE]; exact newTriple)
    widenVertex
  simpa only [eqE] using h

/-- Lemma 3.1, including both color preservation and the degree tests needed
to iterate the replacement. -/
theorem successor_bound (k : ℕ) (hk : 1 ≤ k) : SuccessorBound k :=
  successor_of_color_rigidity k (successor_color_rigidity k hk)


end AntiRamsey