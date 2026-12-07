import AntiRamsey.ExternalStatements
import AntiRamsey.LinkStability
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite reductions for the colored three-graph stability proposition. -/

namespace AntiRamsey

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The neighbors of a pair in a three-graph. -/
def pairNeighbors (L : Hypergraph V) (e : Finset V) : Finset V :=
  univ.filter fun x => x ∉ e ∧ insert x e ∈ L

@[simp]
theorem mem_pairNeighbors {L : Hypergraph V} {e : Finset V} {x : V} :
    x ∈ pairNeighbors L e ↔ x ∉ e ∧ insert x e ∈ L := by
  simp [pairNeighbors]

/-- For each pair, count a choice of a neighbor in each color class. -/
def pairLinkConflictCount (L : Hypergraph V) (X : Finset V) : ℕ :=
  ∑ e ∈ completeEdges 2, (pairNeighbors L e ∩ X).card * (pairNeighbors L e \ X).card

/-- Each pair has neighbors in at most one color class. -/
def PairLinksMonochromatic (L : Hypergraph V) (X : Finset V) : Prop :=
  ∀ e ∈ completeEdges 2, pairNeighbors L e ⊆ X ∨
    Disjoint (pairNeighbors L e) X

private def minorityNeighbors (L : Hypergraph V) (X e : Finset V) : Finset V :=
  if (pairNeighbors L e ∩ X).card ≤ (pairNeighbors L e \ X).card then
    pairNeighbors L e ∩ X else pairNeighbors L e \ X

private theorem card_minorityNeighbors (L : Hypergraph V) (X e : Finset V) :
    (minorityNeighbors L X e).card =
      min (pairNeighbors L e ∩ X).card (pairNeighbors L e \ X).card := by
  unfold minorityNeighbors
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

private def colorConflictEdges (L : Hypergraph V) (X : Finset V) : Hypergraph V :=
  (completeEdges 2).biUnion fun e => (minorityNeighbors L X e).image (fun x => insert x e)

private theorem card_colorConflictEdges_le (L : Hypergraph V) (X : Finset V) :
    (colorConflictEdges L X).card ≤ ∑ e ∈ completeEdges 2,
      (minorityNeighbors L X e).card := by
  exact card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => card_image_le)

private theorem pairLinksMonochromatic_sdiff_conflicts (L : Hypergraph V)
    (X : Finset V) : PairLinksMonochromatic (L \ colorConflictEdges L X) X := by
  intro e he
  have havoid (x : V) (hx : x ∈ pairNeighbors (L \ colorConflictEdges L X) e) :
      x ∈ pairNeighbors L e ∧ x ∉ minorityNeighbors L X e := by
    obtain ⟨hx, hm⟩ := mem_pairNeighbors.mp hx
    obtain ⟨hL, hn⟩ := mem_sdiff.mp hm
    exact ⟨mem_pairNeighbors.mpr ⟨hx, hL⟩, fun h =>
      hn (mem_biUnion.mpr ⟨e, he, mem_image_of_mem _ h⟩)⟩
  by_cases h : (pairNeighbors L e ∩ X).card ≤ (pairNeighbors L e \ X).card
  · refine Or.inr (disjoint_left.mpr fun x hx hxX => ?_)
    apply (havoid x hx).2
    rw [minorityNeighbors, if_pos h]
    exact mem_inter.mpr ⟨(havoid x hx).1, hxX⟩
  · refine Or.inl fun x hx => ?_
    by_contra hn
    apply (havoid x hx).2
    rw [minorityNeighbors, if_neg h]
    exact mem_sdiff.mpr ⟨(havoid x hx).1, hn⟩

private theorem sq_sum_minorityNeighbors_le (L : Hypergraph V) (X : Finset V) :
    (∑ e ∈ completeEdges 2, ((minorityNeighbors L X e).card : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 * (pairLinkConflictCount L X : ℝ) := by
  let C : Finset (Finset V) := completeEdges 2
  have hc : (C.card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    unfold C completeEdges
    rw [card_powersetCard, card_univ]
    exact_mod_cast Nat.choose_le_pow (Fintype.card V) 2
  have hterm (e : Finset V) :
      ((minorityNeighbors L X e).card : ℝ)^2 ≤
        ((pairNeighbors L e ∩ X).card : ℝ) * ((pairNeighbors L e \ X).card : ℝ) := by
    rw [card_minorityNeighbors, Nat.cast_min, pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
  have hsum : (∑ e ∈ C, ((minorityNeighbors L X e).card : ℝ)^2) ≤
      (pairLinkConflictCount L X : ℝ) := by
    simp only [pairLinkConflictCount, Nat.cast_sum, Nat.cast_mul]
    exact Finset.sum_le_sum (fun e _ => hterm e)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq C
    (fun _ => (1 : ℝ)) (fun e => ((minorityNeighbors L X e).card : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  have hnonneg : 0 ≤ ∑ e ∈ C, ((minorityNeighbors L X e).card : ℝ)^2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  exact hCS.trans (mul_le_mul hc hsum hnonneg (sq_nonneg _))

/-- Delete only edges arising from the minority color of a pair link.
This special case does not require a hypergraph removal lemma. -/
theorem monochromaticPairLinks_of_few_conflicts (L : Hypergraph V) (X : Finset V)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (h : (pairLinkConflictCount L X : ℝ) ≤ θ^2 * (Fintype.card V : ℝ)^4) :
    ∃ H ⊆ L, PairLinksMonochromatic H X ∧
      ((L \ H).card : ℝ) ≤ θ * (Fintype.card V : ℝ)^3 := by
  let D := colorConflictEdges L X
  refine ⟨L \ D, sdiff_subset, pairLinksMonochromatic_sdiff_conflicts L X, ?_⟩
  have hsub : L \ (L \ D) ⊆ D := by
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    by_contra hd
    exact hn (mem_sdiff.mpr ⟨he, hd⟩)
  have hsum : (∑ e ∈ completeEdges 2, ((minorityNeighbors L X e).card : ℝ)) ≤
      θ * (Fintype.card V : ℝ)^3 := by
    have hb := sq_sum_minorityNeighbors_le L X
    have hb' := hb.trans (mul_le_mul_of_nonneg_left h (by positivity))
    have htarget :
        (Fintype.card V : ℝ)^2 * (θ^2 * (Fintype.card V : ℝ)^4) =
          (θ * (Fintype.card V : ℝ)^3)^2 := by ring
    rw [htarget] at hb'
    by_contra! hn
    exact (not_lt_of_ge hb') (pow_lt_pow_left₀ hn
      (mul_nonneg hθ (by positivity)) (by decide))
  have hnat := (card_le_card hsub).trans (card_colorConflictEdges_le L X)
  exact (by exact_mod_cast hnat : ((L \ (L \ D)).card : ℝ) ≤
    ∑ e ∈ completeEdges 2, ((minorityNeighbors L X e).card : ℝ)).trans hsum

/-- The special case of CHLZZ Lemma 4.3 where each pair link lies in one color. -/
def MonochromaticLinkStability : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (L : Hypergraph (Fin n)) (X : Finset (Fin n)), Uniform 3 L →
      |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * (n : ℝ) →
      (1 / 2 - β) * (n.choose 3 : ℝ) ≤ (L.card : ℝ) →
      PairLinksMonochromatic L X →
      (min (symmDiffCard L (parityTemplate 3 X))
        (symmDiffCard L (completeEdges 3 \ parityTemplate 3 X)) : ℝ) ≤ ξ * (n : ℝ)^3

/-- A supersaturation bound for the four five-vertex link patterns. The target
count consists of configurations made of two edges sharing a pair. -/
def LinkPatternConflictSparsity : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (L : Hypergraph (Fin n)) (X : Finset (Fin n)), Uniform 3 L →
      (∀ p, (coloredLinkCopyCount p X L : ℝ) ≤ ζ * (n : ℝ)^5) →
      (pairLinkConflictCount L X : ℝ) ≤ μ * (n : ℝ)^4

omit [Fintype V] in
private theorem symmDiffCard_le_deletions (H L T : Hypergraph V) (hHL : H ⊆ L) :
    symmDiffCard L T ≤ (L \ H).card + symmDiffCard H T := by
  have hleft : L \ T ⊆ (L \ H) ∪ (H \ T) := by
    intro e he
    obtain ⟨heL, hnT⟩ := mem_sdiff.mp he
    by_cases heH : e ∈ H
    · exact mem_union_right _ (mem_sdiff.mpr ⟨heH, hnT⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨heL, heH⟩)
  have hright : T \ L ⊆ T \ H := by
    intro e he
    obtain ⟨heT, hnL⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨heT, fun heH => hnL (hHL heH)⟩
  have h₁ := (card_le_card hleft).trans (card_union_le _ _)
  have h₂ := card_le_card hright
  unfold symmDiffCard
  omega

private theorem choose_three_growth (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ)^3 ≤ 48 * (n.choose 3 : ℝ) := by
  have hchoose := Nat.pow_le_choose (α := ℝ) 3 n
  norm_num [show Nat.factorial 3 = 6 by decide] at hchoose
  have hhalf : (n : ℝ) ≤ 2 * ((n + 1 - 3 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n + 1 - 3) by omega)
  calc
    _ ≤ (2 * ((n + 1 - 3 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hhalf 3
    _ = 8 * ((n + 1 - 3 : ℕ) : ℝ) ^ 3 := by ring
    _ ≤ _ := by linarith

/-- The colored link proposition follows from the monochromatic-pair-link
case and the bound for two adjacent triples of different neighbor colors. -/
theorem chlzzLinkStability_of_monochromatic (hMono : MonochromaticLinkStability)
    (hFew : LinkPatternConflictSparsity) : CHLZZLinkStability := by
  intro ξ hξ
  obtain ⟨β, hβ, N₀, h₀⟩ := hMono (ξ / 2) (by positivity)
  let θ := min (ξ / 2) (β / 96)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθξ : θ ≤ ξ / 2 := min_le_left _ _
  have hθβ : θ ≤ β / 96 := min_le_right _ _
  obtain ⟨ζ, hζ, N₁, h₁⟩ := hFew (θ^2) (by positivity)
  refine ⟨β / 2, ζ, by positivity, hζ, max 4 (max N₀ N₁), ?_⟩
  intro n hn L X hL hbalance hdense hfew
  have hsize : θ * (n : ℝ)^3 ≤ (β / 2) * (n.choose 3 : ℝ) := by
    have hsize := mul_le_mul_of_nonneg_left (choose_three_growth n (by omega)) (show 0 ≤ θ from hθ.le)
    have hh := mul_le_mul_of_nonneg_right hθβ (show 0 ≤ (n.choose 3 : ℝ) by positivity)
    nlinarith only [hsize, hh]
  obtain ⟨H, hHL, hMH, hEdit⟩ := monochromaticPairLinks_of_few_conflicts L X θ hθ.le (by
    simpa only [Fintype.card_fin] using h₁ n (by omega) L X hL hfew)
  rw [Fintype.card_fin] at hEdit
  have hunif : Uniform 3 H := fun e he => hL e (hHL he)
  have hbalance' := hbalance.trans
    (mul_le_mul_of_nonneg_right (show β / 2 ≤ β by linarith) (show (0 : ℝ) ≤ n by positivity))
  have hcard : ((L \ H).card : ℝ) + (H.card : ℝ) = (L.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hHL
  have hdense' : (1 / 2 - β) * (n.choose 3 : ℝ) ≤ (H.card : ℝ) := by
    linarith only [hdense, hcard, hEdit, hsize]
  have hstable := h₀ n (by omega) H X hunif hbalance' hdense' hMH
  let O := parityTemplate 3 X
  let E := completeEdges 3 \ O
  have hstep (T : Hypergraph (Fin n)) :
      (symmDiffCard L T : ℝ) ≤ ((L \ H).card : ℝ) + (symmDiffCard H T : ℝ) := by
    exact_mod_cast symmDiffCard_le_deletions H L T hHL
  have hthreshold : θ * (n : ℝ)^3 + (ξ / 2) * (n : ℝ)^3 ≤ ξ * (n : ℝ)^3 := by
    have h := mul_le_mul_of_nonneg_right hθξ (show 0 ≤ (n : ℝ)^3 by positivity)
    linarith only [h]
  change min (symmDiffCard H O : ℝ) (symmDiffCard H E : ℝ) ≤ _ at hstable
  change min (symmDiffCard L O : ℝ) (symmDiffCard L E : ℝ) ≤ _
  rcases min_le_iff.mp hstable with hO | hE
  · exact (min_le_left _ _).trans ((hstep O).trans ((add_le_add hEdit hO).trans hthreshold))
  · exact (min_le_right _ _).trans ((hstep E).trans ((add_le_add hEdit hE).trans hthreshold))

private def quadInPattern : Fin 4 → Fin 5 := ![0, 1, 2, 4]

private def quadLinkCopy (p : Fin 4) (X : Finset V) (L : Hypergraph V) (f : Fin 4 ↪ V) : Prop :=
  {f 0, f 1, f 2} ∈ L ∧ {f 0, f 2, f 3} ∈ L ∧
    ∀ i, f i ∈ X ↔ quadInPattern i ∈ linkPatternBlue p

omit [DecidableEq V] [Fintype V] in
private def quadKey (f : Fin 4 ↪ V) : V × V × V := (f 0, f 1, f 3)

omit [DecidableEq V] [Fintype V] in
private theorem eq_of_quadKey_of_value {f g : Fin 4 ↪ V} (hk : quadKey f = quadKey g)
    (hv : f 2 = g 2) : f = g := by
  apply Function.Embedding.ext
  have h₀ := congrArg Prod.fst hk
  have h₁ := congrArg (fun x : V × V × V => x.2.1) hk
  have h₃ := congrArg (fun x : V × V × V => x.2.2) hk
  intro i
  fin_cases i <;> first | exact h₀ | exact h₁ | exact hv | exact h₃

omit [DecidableEq V] [Fintype V] in
private def doubleQuad (f g : Fin 4 ↪ V) (hk : quadKey f = quadKey g)
    (hne : f ≠ g) : Fin 5 ↪ V where
  toFun := ![f 0, f 1, f 2, g 2, f 3]
  inj' := by
    have h₀ : f 0 = g 0 := congrArg Prod.fst hk
    have h₁ : f 1 = g 1 := congrArg (fun x : V × V × V => x.2.1) hk
    have h₃ : f 3 = g 3 := congrArg (fun x : V × V × V => x.2.2) hk
    have h₂ : f 2 ≠ g 2 := fun h => hne (eq_of_quadKey_of_value hk h)
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      first
      | exact h₂ h
      | exact h₂ h.symm
      | exact (by decide : ¬ (_ = _)) (f.injective h)
      | rw [h₀] at h
        exact (by decide : ¬ (_ = _)) (g.injective h)
      | rw [h₁] at h
        exact (by decide : ¬ (_ = _)) (g.injective h)
      | rw [h₃] at h
        exact (by decide : ¬ (_ = _)) (g.injective h)

omit [Fintype V] in
private theorem doubleQuad_is_copy {p : Fin 4} {X : Finset V} {L : Hypergraph V}
    {f g : Fin 4 ↪ V} (hf : quadLinkCopy p X L f) (hg : quadLinkCopy p X L g)
    (hk : quadKey f = quadKey g) (hne : f ≠ g) :
      TwoColoredLinkCopy p X L (doubleQuad f g hk hne) := by
  have h₀ : f 0 = g 0 := congrArg Prod.fst hk
  have h₁ : f 1 = g 1 := congrArg (fun x : V × V × V => x.2.1) hk
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [copyEdges, linkPatternEdges, map_insert, map_singleton,
      mem_insert, mem_singleton, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at he
    rcases he with rfl | rfl | rfl
    · exact hf.1
    · simpa [doubleQuad, h₀, h₁] using hg.1
    · exact hf.2.1
  · intro i
    fin_cases i
    · exact hf.2.2 0
    · exact hf.2.2 1
    · exact hf.2.2 2
    · have hc : (2 : Fin 5) ∈ linkPatternBlue p ↔ (3 : Fin 5) ∈ linkPatternBlue p := by
        fin_cases p <;> decide
      exact (hg.2.2 2).trans hc
    · exact hf.2.2 3

omit [DecidableEq V] [Fintype V] in
private theorem doubleQuad_injective {f g f' g' : Fin 4 ↪ V}
    {hk : quadKey f = quadKey g} {hne : f ≠ g} {hk' : quadKey f' = quadKey g'}
    {hne' : f' ≠ g'}
    (h : doubleQuad f g hk hne = doubleQuad f' g' hk' hne') : f = f' ∧ g = g' := by
  have hget (i : Fin 5) := congrArg (fun z : Fin 5 ↪ V => z i) h
  have h₀ : f 0 = f' 0 := hget 0
  have h₁ : f 1 = f' 1 := hget 1
  have h₄ : f 3 = f' 3 := hget 4
  have hkey : quadKey f = quadKey f' := by simp [quadKey, h₀, h₁, h₄]
  exact ⟨eq_of_quadKey_of_value hkey (hget 2),
    eq_of_quadKey_of_value (hk.symm.trans (hkey.trans hk')) (hget 3)⟩

private noncomputable def quadCopies (p : Fin 4) (X : Finset V) (L : Hypergraph V) :
    Finset (Fin 4 ↪ V) := by
  classical
  exact univ.filter (quadLinkCopy p X L)

private theorem mem_quadCopies {p : Fin 4} {X : Finset V} {L : Hypergraph V} {f : Fin 4 ↪ V} :
    f ∈ quadCopies p X L ↔ quadLinkCopy p X L f := by
  classical
  simp [quadCopies]

/-- The five-vertex pattern duplicates one point of the corresponding
four-vertex pattern. Count same-fiber pairs and apply Cauchy–Schwarz. -/
private theorem sq_card_quadCopies_le (p : Fin 4) (X : Finset V) (L : Hypergraph V) :
    (quadCopies p X L).card ^ 2 ≤
      Fintype.card V ^ 3 * (coloredLinkCopyCount p X L + (quadCopies p X L).card) := by
  classical
  let S := quadCopies p X L
  let P := univ.filter (TwoColoredLinkCopy p X L)
  let keys : Finset (V × V × V) := univ
  let fiber (k : V × V × V) := S.filter (fun f => quadKey f = k)
  let pairs := keys.sigma (fun k => fiber k ×ˢ fiber k)
  have hpairs (t : ↥pairs) :
      t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S ∧
        quadKey t.val.2.1 = t.val.1 ∧ quadKey t.val.2.2 = t.val.1 := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_sigma.mp t.property).2
    exact ⟨(mem_filter.mp h₁).1, (mem_filter.mp h₂).1, (mem_filter.mp h₁).2,
      (mem_filter.mp h₂).2⟩
  let encode (t : ↥pairs) : ↥S ⊕ ↥P :=
    if h : t.val.2.1 = t.val.2.2 then Sum.inl ⟨t.val.2.1, (hpairs t).1⟩ else
      let hk := (hpairs t).2.2.1.trans (hpairs t).2.2.2.symm
      Sum.inr ⟨doubleQuad _ _ hk h, mem_filter.mpr ⟨mem_univ _,
        doubleQuad_is_copy (mem_quadCopies.mp (hpairs t).1)
          (mem_quadCopies.mp (hpairs t).2.1) hk h⟩⟩
  have heq (t u : ↥pairs) (h₁ : t.val.2.1 = u.val.2.1) (h₂ : t.val.2.2 = u.val.2.2) : t = u := by
    have hk := (hpairs t).2.2.1.symm.trans ((congrArg quadKey h₁).trans (hpairs u).2.2.1)
    apply Subtype.ext
    obtain ⟨⟨kt, ft, gt⟩, ht⟩ := t
    obtain ⟨⟨ku, fu, gu⟩, hu⟩ := u
    dsimp only at hk h₁ h₂ ⊢
    cases hk
    cases h₁
    cases h₂
    rfl
  have hinj : Function.Injective encode := by
    intro t u h
    dsimp only [encode] at h
    split_ifs at h with ht hu hu
    · have h₁ := congrArg Subtype.val (Sum.inl.inj h)
      exact heq t u h₁ (ht.symm.trans (h₁.trans hu))
    · have hk := (hpairs t).2.2.1.trans (hpairs t).2.2.2.symm
      have hk' := (hpairs u).2.2.1.trans (hpairs u).2.2.2.symm
      have hp := doubleQuad_injective (hk := hk) (hk' := hk') (hne := ht) (hne' := hu)
        (congrArg Subtype.val (Sum.inr.inj h))
      exact heq t u hp.1 hp.2
  have hcard : pairs.card ≤ S.card + P.card := by
    simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective encode hinj
  have hkeys : keys.card = Fintype.card V ^ 3 := by
    simp only [keys, card_univ, Fintype.card_prod]
    ring
  have hS : S.card = ∑ k ∈ keys, (fiber k).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hPairs : pairs.card = ∑ k ∈ keys, (fiber k).card ^ 2 := by
    simp only [pairs, card_sigma, card_product, pow_two]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq keys (fun _ => (1 : ℕ)) (fun k => (fiber k).card)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [← hS, ← hPairs, hkeys] at hCS
  change S.card ^ 2 ≤ _
  have hc : S.card + P.card = coloredLinkCopyCount p X L + S.card :=
    Nat.add_comm S.card P.card
  exact hCS.trans (Nat.mul_le_mul_left _ (hcard.trans_eq hc))

omit [DecidableEq V] [Fintype V] in
private def quadOfPoints (x a y b : V) (hx : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hay : a ≠ y) (hyb : y ≠ b) (hab : a ≠ b) : Fin 4 ↪ V where
  toFun := ![x, a, y, b]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      first
      | exact hx h | exact hx h.symm
      | exact hxa h | exact hxa h.symm
      | exact hxb h | exact hxb h.symm
      | exact hay h | exact hay h.symm
      | exact hyb h | exact hyb h.symm
      | exact hab h | exact hab h.symm

private theorem quad_of_pair_neighbors {x y a b : V} (hxy : x ≠ y) (hab : a ≠ b)
    {X : Finset V} {L : Hypergraph V} (p : Fin 4)
    (ha : a ∈ pairNeighbors L {x, y}) (hb : b ∈ pairNeighbors L {x, y})
    (hc : ∀ i, ![x, a, y, b] i ∈ X ↔ quadInPattern i ∈ linkPatternBlue p) :
    ∃ f ∈ quadCopies p X L, ({x, y} : Finset V) = {f 0, f 2} ∧
      ({f 1, f 3} : Finset V) = {a, b} := by
  obtain ⟨han, haL⟩ := mem_pairNeighbors.mp ha
  obtain ⟨hbn, hbL⟩ := mem_pairNeighbors.mp hb
  have hxa : x ≠ a := fun h => han (by simp [← h])
  have hxb : x ≠ b := fun h => hbn (by simp [← h])
  have hay : a ≠ y := fun h => han (by simp [h])
  have hyb : y ≠ b := fun h => hbn (by simp [← h])
  let f := quadOfPoints x a y b hxy hxa hxb hay hyb hab
  refine ⟨f, mem_quadCopies.mpr ⟨?_, ?_, hc⟩, rfl, rfl⟩
  · change ({x, a, y} : Finset V) ∈ L
    simpa only [insert_comm x a] using haL
  · change ({x, y, b} : Finset V) ∈ L
    have h : ({x, y, b} : Finset V) = {b, x, y} := by
      ext u
      simp only [mem_insert, mem_singleton]
      tauto
    rwa [h]

private theorem quadBlue_zero (i : Fin 4) :
    quadInPattern i ∈ linkPatternBlue 0 ↔ i = 3 := by
  fin_cases i <;> decide

private theorem quadBlue_one (i : Fin 4) :
    quadInPattern i ∈ linkPatternBlue 1 ↔ i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

private theorem quadBlue_two (i : Fin 4) :
    quadInPattern i ∈ linkPatternBlue 2 ↔ i ≠ 3 := by
  fin_cases i <;> decide

private theorem conflict_has_quadCopy {e X : Finset V} (he : e ∈ completeEdges 2)
    {L : Hypergraph V} {a b : V} (ha : a ∈ pairNeighbors L e ∩ X)
    (hb : b ∈ pairNeighbors L e \ X) :
    ∃ p, ∃ f ∈ quadCopies p X L, e = {f 0, f 2} ∧ ({f 1, f 3} : Finset V) = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_completeEdges.mp he)
  obtain ⟨ha, haX⟩ := mem_inter.mp ha
  obtain ⟨hb, hbX⟩ := mem_sdiff.mp hb
  have hab : a ≠ b := fun h => hbX (h ▸ haX)
  have mixed (x y : V) (hxy : x ≠ y) (hx : x ∈ X) (hy : y ∉ X)
      (ha : a ∈ pairNeighbors L {x, y}) (hb : b ∈ pairNeighbors L {x, y}) :
      ∃ f ∈ quadCopies 1 X L, ({x, y} : Finset V) = {f 0, f 2} ∧
        ({f 1, f 3} : Finset V) = {a, b} := by
    apply quad_of_pair_neighbors hxy hab 1 ha hb
    intro i
    rw [quadBlue_one]
    fin_cases i <;> simp [hx, hy, haX, hbX]
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · refine ⟨2, quad_of_pair_neighbors hxy hab 2 ha hb ?_⟩
      intro i
      rw [quadBlue_two]
      fin_cases i <;> simp [hx, hy, haX, hbX]
    · exact ⟨1, mixed x y hxy hx hy ha hb⟩
  · by_cases hy : y ∈ X
    · refine ⟨1, ?_⟩
      have h : ({y, x} : Finset V) = {x, y} := by ext u; simp [or_comm]
      simpa only [h] using mixed y x hxy.symm hy hx (by rwa [h]) (by rwa [h])
    · refine ⟨0, ?_⟩
      have h : ({a, b} : Finset V) = {b, a} := by ext u; simp [or_comm]
      rw [h]
      apply quad_of_pair_neighbors hxy hab.symm 0 hb ha
      intro i
      rw [quadBlue_zero]
      fin_cases i <;> simp [hx, hy, haX, hbX]

private theorem conflicts_le_sum_quadCopies (L : Hypergraph V) (X : Finset V) :
    pairLinkConflictCount L X ≤ ∑ p : Fin 4, (quadCopies p X L).card := by
  classical
  let B := (completeEdges 2).sigma fun e => (pairNeighbors L e ∩ X) ×ˢ (pairNeighbors L e \ X)
  let J := (univ : Finset (Fin 4)).sigma fun p => quadCopies p X L
  have hWitness (a : ↥B) : ∃ j : ↥J,
      a.val.1 = {j.val.2 0, j.val.2 2} ∧
        ({j.val.2 1, j.val.2 3} : Finset V) = {a.val.2.1, a.val.2.2} := by
    obtain ⟨he, hpair⟩ := mem_sigma.mp a.property
    obtain ⟨ha, hb⟩ := mem_product.mp hpair
    obtain ⟨p, f, hf, h₁, h₂⟩ := conflict_has_quadCopy he ha hb
    exact ⟨⟨⟨p, f⟩, mem_sigma.mpr ⟨mem_univ _, hf⟩⟩, h₁, h₂⟩
  choose chooseLink recover using hWitness
  have hcolor (a : ↥B) : a.val.2.1 ∈ X ∧ a.val.2.2 ∉ X := by
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_sigma.mp a.property).2
    exact ⟨(mem_inter.mp ha).2, (mem_sdiff.mp hb).2⟩
  have hinj : Function.Injective chooseLink := by
    intro a b h
    have hkey := (recover a).1.trans (h ▸ (recover b).1).symm
    have hset : ({a.val.2.1, a.val.2.2} : Finset V) = {b.val.2.1, b.val.2.2} := by
      exact (recover a).2.symm.trans (h ▸ (recover b).2)
    have hs₁ : a.val.2.1 ∈ ({b.val.2.1, b.val.2.2} : Finset V) :=
      hset ▸ mem_insert_self _ _
    have hs₂ : a.val.2.2 ∈ ({b.val.2.1, b.val.2.2} : Finset V) :=
      hset ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hs₁ hs₂
    have h₁ := hs₁.resolve_right (fun h => (hcolor b).2 (h ▸ (hcolor a).1))
    have h₂ := hs₂.resolve_left (fun h => (hcolor a).2 (h ▸ (hcolor b).1))
    apply Subtype.ext
    obtain ⟨⟨ka, a₁, a₂⟩, ha⟩ := a
    obtain ⟨⟨kb, b₁, b₂⟩, hb⟩ := b
    dsimp only at hkey h₁ h₂ ⊢
    cases hkey
    cases h₁
    cases h₂
    rfl
  simpa only [B, J, Fintype.card_coe, card_sigma, card_product, pairLinkConflictCount] using
    Fintype.card_le_of_injective chooseLink hinj

private theorem card_quadCopies_le_pow (p : Fin 4) (L : Hypergraph V) (X : Finset V) :
    (quadCopies p X L).card ≤ Fintype.card V ^ 4 := by
  let Q := quadCopies p X L
  let forget (f : ↥Q) : Fin 4 → V := f.val
  have hinj : Function.Injective forget := by
    intro f g h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrFun h i
  simpa only [Q, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective forget hinj

/-- Elementary supersaturation for these particular patterns, using the
duplication of a single vertex. -/
theorem linkPatternConflictSparsity : LinkPatternConflictSparsity := by
  intro μ hμ
  let ρ := μ / 4
  have hρ : 0 < ρ := by unfold ρ; positivity
  let ζ := ρ^2 / 2
  have hζ : 0 < ζ := by unfold ζ; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ζ)
  refine ⟨ζ, hζ, N, ?_⟩
  intro n hn L X _ hfew
  have hprod : (1 : ℝ) ≤ ζ * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hζ).mp (hN.trans (by exact_mod_cast hn))
  have herror : (n : ℝ)^4 ≤ ζ * (n : ℝ)^5 := by
    calc
      _ = 1 * (n : ℝ)^4 := by ring
      _ ≤ (ζ * (n : ℝ)) * (n : ℝ)^4 := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = _ := by ring
  have hquad (p : Fin 4) : ((quadCopies p X L).card : ℝ) ≤ ρ * (n : ℝ)^4 := by
    have hCS : ((quadCopies p X L).card : ℝ)^2 ≤
        (n : ℝ)^3 * ((coloredLinkCopyCount p X L : ℝ) + ((quadCopies p X L).card : ℝ)) := by
      exact_mod_cast (show (quadCopies p X L).card ^ 2 ≤
          n ^ 3 * (coloredLinkCopyCount p X L + (quadCopies p X L).card) by
        simpa only [Fintype.card_fin] using sq_card_quadCopies_le p X L)
    have hcap : ((quadCopies p X L).card : ℝ) ≤ (n : ℝ)^4 := by
      exact_mod_cast (show (quadCopies p X L).card ≤ n^4 by
        simpa only [Fintype.card_fin] using card_quadCopies_le_pow p L X)
    have hpow : ((quadCopies p X L).card : ℝ)^2 ≤ (ρ * (n : ℝ)^4)^2 := calc
      _ ≤ _ := hCS
      _ ≤ (n : ℝ)^3 * (ζ * (n : ℝ)^5 + ζ * (n : ℝ)^5) :=
        mul_le_mul_of_nonneg_left (add_le_add (hfew p) (hcap.trans herror)) (by positivity)
      _ = _ := by unfold ζ; ring
    by_contra! hcontra
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hcontra (by positivity) (by decide))
  have hcover : (pairLinkConflictCount L X : ℝ) ≤ ∑ p : Fin 4, ((quadCopies p X L).card : ℝ) := by
    exact_mod_cast conflicts_le_sum_quadCopies L X
  refine hcover.trans ((Finset.sum_le_sum (fun p _ => hquad p)).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold ρ
  push_cast
  ring

theorem chlzzLinkStability_of_pair_links (hMono : MonochromaticLinkStability) :
    CHLZZLinkStability :=
  chlzzLinkStability_of_monochromatic hMono linkPatternConflictSparsity

/-- Count each triple once for each choice of its complementary singleton. -/
theorem sum_pairNeighbor_card_eq (L : Hypergraph V) (hL : Uniform 3 L) :
    ∑ e ∈ completeEdges 2, (pairNeighbors L e).card = 3 * L.card := by
  let A := (completeEdges 2).sigma (pairNeighbors L)
  let B := L.sigma id
  let forward (a : ↥A) : ↥B :=
    ⟨⟨insert a.val.2 a.val.1, a.val.2⟩, mem_sigma.mpr
      ⟨(mem_pairNeighbors.mp (mem_sigma.mp a.property).2).2, mem_insert_self _ _⟩⟩
  have backwardSpec (b : ↥B) :
      b.val.1.erase b.val.2 ∈ completeEdges 2 ∧
        b.val.2 ∈ pairNeighbors L (b.val.1.erase b.val.2) := by
    have hL' := (mem_sigma.mp b.property).1
    have hv : b.val.2 ∈ b.val.1 := (mem_sigma.mp b.property).2
    refine ⟨mem_completeEdges.mpr ?_, mem_pairNeighbors.mpr ⟨notMem_erase _ _, ?_⟩⟩
    · rw [card_erase_of_mem hv, hL _ hL']
    · rwa [insert_erase hv]
  let backward (b : ↥B) : ↥A :=
    ⟨⟨b.val.1.erase b.val.2, b.val.2⟩, mem_sigma.mpr (backwardSpec b)⟩
  have hforward : Function.LeftInverse backward forward := by
    intro a
    apply Subtype.ext
    change (⟨(insert a.val.2 a.val.1).erase a.val.2, a.val.2⟩ :
      Σ _ : Finset V, V) = a.val
    rw [erase_insert (mem_pairNeighbors.mp (mem_sigma.mp a.property).2).1]
  have hbackward : Function.RightInverse backward forward := by
    intro b
    apply Subtype.ext
    change (⟨insert b.val.2 (b.val.1.erase b.val.2), b.val.2⟩ :
      Σ _ : Finset V, V) = b.val
    have hv : b.val.2 ∈ b.val.1 := (mem_sigma.mp b.property).2
    rw [insert_erase hv]
  have eq := Fintype.card_congr (Equiv.mk forward backward hforward hbackward)
  simp only [Fintype.card_coe, A, B, card_sigma, id_eq] at eq
  rw [eq, sum_const_nat hL, Nat.mul_comm]

/-- If the unshared vertices have different colors, the two pair links
cannot have a common neighbor in a monochromatic-pair-link graph. -/
theorem disjoint_pairNeighbors_of_mixed_unshared (L : Hypergraph V) (X : Finset V)
    (hMono : PairLinksMonochromatic L X) {x y b : V} (hxy : x ≠ y) (hxb : x ≠ b)
    (hcolor : (y ∈ X ↔ b ∈ X) → False) :
    Disjoint (pairNeighbors L {x, y}) (pairNeighbors L {x, b}) := by
  apply disjoint_left.mpr
  intro z hz₁ hz₂
  obtain ⟨hz₁, he₁⟩ := mem_pairNeighbors.mp hz₁
  obtain ⟨hz₂, he₂⟩ := mem_pairNeighbors.mp hz₂
  have hpair : ({x, z} : Finset V) ∈ completeEdges 2 := by
    apply mem_completeEdges.mpr
    exact card_eq_two.mpr ⟨x, z, fun e => hz₁ (by simp [← e]), rfl⟩
  have hy : y ∈ pairNeighbors L {x, z} := by
    apply mem_pairNeighbors.mpr
    refine ⟨?_, ?_⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hxy.symm, fun e => hz₁ (by simp [← e])⟩
    · have h : ({y, x, z} : Finset V) = {z, x, y} := by
        ext u
        simp only [mem_insert, mem_singleton]
        tauto
      rwa [h]
  have hb : b ∈ pairNeighbors L {x, z} := by
    apply mem_pairNeighbors.mpr
    refine ⟨?_, ?_⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hxb.symm, fun e => hz₂ (by simp [← e])⟩
    · have h : ({b, x, z} : Finset V) = {z, x, b} := by
        ext u
        simp only [mem_insert, mem_singleton]
        tauto
      rwa [h]
  rcases hMono _ hpair with hs | hd
  · exact hcolor (iff_of_true (hs hy) (hs hb))
  · exact hcolor (iff_of_false (disjoint_left.mp hd hy) (disjoint_left.mp hd hb))

private def sideOf (X : Finset V) (s : Bool) : Finset V := if s then X else Xᶜ

private def linkColor (L : Hypergraph V) (X e : Finset V) : Bool :=
  decide (Disjoint (pairNeighbors L e) X) |> not

private theorem pairNeighbors_subset_side {L : Hypergraph V} {X e : Finset V}
    (hM : PairLinksMonochromatic L X) (he : e ∈ completeEdges 2) :
    pairNeighbors L e ⊆ sideOf X (linkColor L X e) := by
  classical
  by_cases hD : Disjoint (pairNeighbors L e) X
  · intro x hx
    simpa [linkColor, sideOf, hD] using (disjoint_left.mp hD hx : x ∉ X)
  · simpa [linkColor, sideOf, hD] using (hM e he).resolve_right hD

private theorem sideOf_size_bounds {n : ℕ} (X : Finset (Fin n)) {β : ℝ}
    (hβ : 0 ≤ β) (h : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * n)
    (s : Bool) :
    (1 / 2 - β) * (n : ℝ) ≤ ((sideOf X s).card : ℝ) ∧
      ((sideOf X s).card : ℝ) ≤ (1 / 2 + β) * (n : ℝ) := by
  have hX : X.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ X
  have hβn := mul_nonneg hβ (show (0 : ℝ) ≤ n by positivity)
  obtain ⟨hL, hU⟩ := abs_le.mp h
  cases s
  · simp only [sideOf, Bool.false_eq_true, if_false, card_compl, Fintype.card_fin, Nat.cast_sub hX]
    constructor <;> linarith only [hL, hU, hβn]
  · simp only [sideOf, if_true]
    constructor <;> linarith only [hL, hU, hβn]

private noncomputable def lowPairs (L : Hypergraph V) (t : ℝ) : Hypergraph V := by
  classical
  exact (completeEdges 2).filter fun e => ((pairNeighbors L e).card : ℝ) < t

@[simp] private theorem mem_lowPairs {L : Hypergraph V} {t : ℝ} {e : Finset V} :
    e ∈ lowPairs L t ↔ e.card = 2 ∧ ((pairNeighbors L e).card : ℝ) < t := by
  classical
  simp [lowPairs]

/-- Quantitative degree-deficit bound for the low pairs. -/
private theorem lowPair_bound {n : ℕ} (hn : 2 ≤ n) (L : Hypergraph (Fin n))
    (X : Finset (Fin n)) (hL : Uniform 3 L) (hM : PairLinksMonochromatic L X)
    {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η) (hβn : 1 ≤ β * (n : ℝ))
    (hbalance : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * n)
    (hD : (1 / 2 - β) * (n.choose 3 : ℝ) ≤ (L.card : ℝ)) :
    ((lowPairs L ((1 / 2 - η) * (n : ℝ))).card : ℝ) ≤ (3 * β / η) * (n : ℝ)^2 := by
  classical
  let C : Finset (Finset (Fin n)) := completeEdges 2
  let B := lowPairs L ((1 / 2 - η) * (n : ℝ))
  let U := (1 / 2 + β) * (n : ℝ)
  let deficit (e : Finset (Fin n)) := U - ((pairNeighbors L e).card : ℝ)
  have hC : C.card = n.choose 2 := by simp [C, completeEdges, card_powersetCard]
  have hc : (C.card : ℝ) ≤ (n : ℝ)^2 := by
    rw [hC]
    exact_mod_cast Nat.choose_le_pow n 2
  have hcoeff : (3 : ℝ) * (n.choose 3 : ℝ) = (n.choose 2 : ℝ) * ((n : ℝ) - 2) := by
    rw [← show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by simp [Nat.cast_sub hn]]
    exact_mod_cast (show 3 * n.choose 3 = n.choose 2 * (n - 2) by
      rw [Nat.mul_comm 3]
      exact Nat.choose_succ_right_eq n 2)
  have hnonneg (e : Finset (Fin n)) (he : e ∈ C) : 0 ≤ deficit e := by
    have hsub := card_le_card (pairNeighbors_subset_side hM he)
    have hcast : ((pairNeighbors L e).card : ℝ) ≤ ((sideOf X (linkColor L X e)).card : ℝ) := by
      exact_mod_cast hsub
    exact sub_nonneg.mpr (hcast.trans (sideOf_size_bounds X hβ hbalance _).2)
  have hsum : (∑ e ∈ C, ((pairNeighbors L e).card : ℝ)) = 3 * (L.card : ℝ) := by
    exact_mod_cast sum_pairNeighbor_card_eq L hL
  have hcoeff' : U - (1 / 2 - β) * ((n : ℝ) - 2) ≤ 3 * β * (n : ℝ) := by
    dsimp only [U]
    nlinarith only [hβn, hβ]
  have hupper : (∑ e ∈ C, deficit e) ≤ 3 * β * (n : ℝ)^3 := calc
    _ = (C.card : ℝ) * U - 3 * (L.card : ℝ) := by
      simp only [deficit, sum_sub_distrib, sum_const, nsmul_eq_mul, hsum]
    _ ≤ (C.card : ℝ) * U - 3 * ((1 / 2 - β) * (n.choose 3 : ℝ)) := by linarith only [hD]
    _ = (U - (1 / 2 - β) * ((n : ℝ) - 2)) * (C.card : ℝ) := by
      rw [hC]
      rw [show 3 * ((1 / 2 - β) * (n.choose 3 : ℝ)) =
        (1 / 2 - β) * (3 * (n.choose 3 : ℝ)) by ring, hcoeff]
      ring
    _ ≤ (3 * β * (n : ℝ)) * (C.card : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff' (by positivity)
    _ ≤ (3 * β * (n : ℝ)) * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring
  have hB : B ⊆ C := fun _ he => mem_completeEdges.mpr (mem_lowPairs.mp he).1
  have hlower : (B.card : ℝ) * (η * (n : ℝ)) ≤ ∑ e ∈ C, deficit e := calc
    _ = ∑ _ ∈ B, η * (n : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ e ∈ B, deficit e := by
      apply Finset.sum_le_sum
      intro e he
      have h := (mem_lowPairs.mp he).2
      have hβnn := mul_nonneg hβ (show (0 : ℝ) ≤ n by positivity)
      dsimp only [deficit, U]
      nlinarith only [h, hβnn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB (fun e he _ => hnonneg e he)
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_of_pos_right (mul_pos hη hnℝ)).mp
  calc
    _ ≤ _ := hlower.trans hupper
    _ = _ := by ring_nf; field_simp

omit [Fintype V] in
private theorem unordered_pair_comm (x y : V) : ({x, y} : Finset V) = {y, x} := by
  ext u
  simp [or_comm]

private def badPartners (B : Hypergraph V) (x : V) : Finset V :=
  (vertexLink B x).biUnion id

omit [Fintype V] in
private theorem mem_badPartners {B : Hypergraph V} (hB : Uniform 2 B) (x y : V) :
    y ∈ badPartners B x ↔ ({x, y} : Finset V) ∈ B := by
  constructor
  · intro hy
    obtain ⟨e, he, hy⟩ := mem_biUnion.mp hy
    obtain ⟨hn, hmem⟩ := mem_vertexLink_iff.mp he
    have hcard := hB _ hmem
    rw [card_insert_of_notMem hn] at hcard
    have hOne : e.card = 1 := by omega
    obtain ⟨z, rfl⟩ := card_eq_one.mp hOne
    change y ∈ ({z} : Finset V) at hy
    rw [mem_singleton.mp hy]
    exact hmem
  · intro he
    have hxy : x ≠ y := fun h => by
      have hc := hB _ he
      rw [h] at hc
      simp at hc
    refine mem_biUnion.mpr ⟨{y}, mem_vertexLink_iff.mpr ⟨by simpa using hxy, he⟩, ?_⟩
    exact mem_singleton_self y

omit [Fintype V] in
private theorem card_badPartners_le_degree {B : Hypergraph V} (hB : Uniform 2 B) (x : V) :
    (badPartners B x).card ≤ degree B {x} := by
  unfold badPartners
  rw [← card_vertexLink_eq_degree _ _]
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ vertexLink B x, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hn, hmem⟩ := mem_vertexLink_iff.mp he
      have hcard := hB _ hmem
      rw [card_insert_of_notMem hn] at hcard
      change e.card ≤ 1
      omega
    _ = _ := by simp

private noncomputable def badVertices (B : Hypergraph V) (t : ℝ) : Finset V := by
  classical
  exact univ.filter fun x => t < ((badPartners B x).card : ℝ)

@[simp] private theorem mem_badVertices {B : Hypergraph V} {x : V} {t : ℝ} :
    x ∈ badVertices B t ↔ t < ((badPartners B x).card : ℝ) := by
  classical
  simp [badVertices]

private theorem badVertices_card_mul_le (B : Hypergraph V) (hB : Uniform 2 B) (t : ℝ) :
    ((badVertices B t).card : ℝ) * t ≤ 2 * (B.card : ℝ) := by
  have hsum : (∑ v : V, (degree B {v} : ℝ)) = 2 * (B.card : ℝ) := by
    exact_mod_cast (show (∑ v : V, degree B {v}) = 2 * B.card by
      rw [sum_vertex_degrees_eq 2 B hB, Nat.mul_comm])
  calc
    _ = ∑ _ ∈ badVertices B t, t := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ badVertices B t, (degree B {v} : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact (mem_badVertices.mp hv).le.trans (by exact_mod_cast card_badPartners_le_degree hB v)
    _ ≤ ∑ v : V, (degree B {v} : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := hsum

private theorem sides_have_card_ge {n : ℕ} {X : Finset (Fin n)} {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 6)
    (hbal : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * n) (s : Bool) :
    (n : ℝ) / 3 ≤ ((sideOf X s).card : ℝ) := by
  have h := (sideOf_size_bounds X hβ hbal s).1
  have hmul := mul_le_mul_of_nonneg_right hβ' (show (0 : ℝ) ≤ n by positivity)
  linarith only [h, hmul]

private theorem goodPair_labels_ne {n : ℕ} {L : Hypergraph (Fin n)} {X : Finset (Fin n)}
    (hM : PairLinksMonochromatic L X) {β η : ℝ} (hβ : 0 ≤ β)
    (hscale : 2 * η + β < 1 / 2) (hn : 0 < (n : ℝ))
    (hbal : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * n)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hcolors : ¬ (y ∈ X ↔ z ∈ X))
    (hy : ({x, y} : Finset (Fin n)) ∉ lowPairs L ((1 / 2 - η) * n))
    (hz : ({x, z} : Finset (Fin n)) ∉ lowPairs L ((1 / 2 - η) * n)) :
    linkColor L X {x, y} ≠ linkColor L X {x, z} := by
  intro heq
  have hcy : ({x, y} : Finset (Fin n)).card = 2 := card_eq_two.mpr ⟨x, y, hxy, rfl⟩
  have hcz : ({x, z} : Finset (Fin n)).card = 2 := card_eq_two.mpr ⟨x, z, hxz, rfl⟩
  have hdy : (1 / 2 - η) * (n : ℝ) ≤ ((pairNeighbors L {x, y}).card : ℝ) :=
    le_of_not_gt (fun hn => hy (mem_lowPairs.mpr ⟨hcy, hn⟩))
  have hdz : (1 / 2 - η) * (n : ℝ) ≤ ((pairNeighbors L {x, z}).card : ℝ) :=
    le_of_not_gt (fun hn => hz (mem_lowPairs.mpr ⟨hcz, hn⟩))
  have h₁ := pairNeighbors_subset_side hM (mem_completeEdges.mpr hcy)
  have h₂ := pairNeighbors_subset_side hM (mem_completeEdges.mpr hcz)
  rw [← heq] at h₂
  have hU := card_le_card (union_subset h₁ h₂)
  have hD := card_union_of_disjoint (disjoint_pairNeighbors_of_mixed_unshared L X hM hxy hxz hcolors)
  rw [hD] at hU
  have hUr : ((pairNeighbors L {x, y}).card : ℝ) + ((pairNeighbors L {x, z}).card : ℝ) ≤
      ((sideOf X (linkColor L X {x, y})).card : ℝ) := by exact_mod_cast hU
  have hB := (sideOf_size_bounds X hβ hbal (linkColor L X {x, y})).2
  have hS := mul_lt_mul_of_pos_right hscale hn
  nlinarith only [hdy, hdz, hUr, hB, hS]

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Synchronize the labels by using one good mixed pair as an anchor. -/
private theorem core_pair_labels {n : ℕ} {L : Hypergraph (Fin n)} (X : Finset (Fin n))
    (hM : PairLinksMonochromatic L X) {β η : ℝ}
    (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 6) (hη : 0 < η) (hηsmall : η ≤ 1 / 100)
    (hβη : 2 * η + β < 1 / 2) (hn : 0 < (n : ℝ)) (hnη : 2 ≤ η * (n : ℝ))
    (hbal : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * n)
    (hFew : ((lowPairs L ((1 / 2 - η) * (n : ℝ))).card : ℝ) ≤ η^2 * (n : ℝ)^2 / 2) :
    ∃ excluded : Finset (Fin n), (excluded.card : ℝ) ≤ 4 * η * (n : ℝ) ∧ ∃ s : Bool,
      ∀ x y : Fin n, x ≠ y → x ∉ excluded → y ∉ excluded →
        ({x, y} : Finset (Fin n)) ∉ lowPairs L ((1 / 2 - η) * (n : ℝ)) →
        linkColor L X {x, y} = if (x ∈ X ↔ y ∈ X) then s else !s := by
  classical
  let B := lowPairs L ((1 / 2 - η) * (n : ℝ))
  let S := badVertices B (η * (n : ℝ))
  have hBU : Uniform 2 B := fun _ he => (mem_lowPairs.mp he).1
  have hS : (S.card : ℝ) ≤ η * (n : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos hη hn)).mp
    have h := badVertices_card_mul_le B hBU (η * (n : ℝ))
    change (S.card : ℝ) * (η * (n : ℝ)) ≤ _
    nlinarith only [h, hFew]
  have hPartner {x : Fin n} (hx : x ∉ S) : ((badPartners B x).card : ℝ) ≤ η * (n : ℝ) :=
    le_of_not_gt (fun h => hx (mem_badVertices.mpr h))
  have hArea (s : Bool) : 2 * η * (n : ℝ) < ((sideOf X s).card : ℝ) := by
    have h := sides_have_card_ge hβ hβsmall hbal s
    have hs := mul_lt_mul_of_pos_right (show 2 * η < 1 / 3 by linarith) hn
    linarith only [h, hs]
  have hηn := mul_pos hη hn
  have hX : (S.card : ℝ) < (X.card : ℝ) := by
    have h := hArea true
    change 2 * η * (n : ℝ) < (X.card : ℝ) at h
    linarith only [h, hS, hηn]
  obtain ⟨a, ha, haS⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast hX)
  have hUnionₙ := card_union_le S (badPartners B a)
  have hUnion : ((S ∪ badPartners B a).card : ℝ) ≤ 2 * η * (n : ℝ) := by
    have hh : ((S ∪ badPartners B a).card : ℝ) ≤ (S.card : ℝ) + ((badPartners B a).card : ℝ) := by
      exact_mod_cast hUnionₙ
    linarith only [hh, hS, hPartner haS]
  have hbArea : ((S ∪ badPartners B a).card : ℝ) < ((Xᶜ).card : ℝ) :=
    hUnion.trans_lt (hArea false)
  obtain ⟨b, hbX, hbN⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast hbArea)
  have hb := mem_compl.mp hbX
  have hbS : b ∉ S := fun h => hbN (mem_union_left _ h)
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have habGood : ({a, b} : Finset (Fin n)) ∉ B := fun h =>
    hbN (mem_union_right _ ((mem_badPartners hBU a b).mpr h))
  let D := S ∪ (badPartners B a ∪ (badPartners B b ∪ {a, b}))
  let s := !(linkColor L X {a, b})
  have hD : (D.card : ℝ) ≤ 4 * η * (n : ℝ) := by
    have hsub : D.card ≤ S.card + (badPartners B a).card + (badPartners B b).card + 2 := by
      have h₁ := card_union_le S (badPartners B a ∪ (badPartners B b ∪ {a, b}))
      have h₂ := card_union_le (badPartners B a) (badPartners B b ∪ {a, b})
      have h₃ := card_union_le (badPartners B b) ({a, b} : Finset (Fin n))
      have h₄ : ({a, b} : Finset (Fin n)).card = 2 := card_eq_two.mpr ⟨a, b, hab, rfl⟩
      change (S ∪ (badPartners B a ∪ (badPartners B b ∪ {a, b}))).card ≤ _
      omega
    have hsubR : (D.card : ℝ) ≤ (S.card : ℝ) + ((badPartners B a).card : ℝ) +
        ((badPartners B b).card : ℝ) + 2 := by exact_mod_cast hsub
    linarith only [hsubR, hS, hPartner haS, hPartner hbS, hnη]
  have hCompat {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
      (hcolor : ¬ (y ∈ X ↔ z ∈ X))
      (hy : ({x, y} : Finset (Fin n)) ∉ B) (hz : ({x, z} : Finset (Fin n)) ∉ B) :
      linkColor L X {x, y} ≠ linkColor L X {x, z} :=
    goodPair_labels_ne hM hβ hβη hn hbal hxy hxz hcolor hy hz
  have hAvoid {x : Fin n} (hx : x ∉ D) :
      x ∉ S ∧ x ∉ badPartners B a ∧ x ∉ badPartners B b ∧ x ≠ a ∧ x ≠ b := by
    simpa only [D, mem_union, not_or, mem_insert, mem_singleton] using hx
  have hLeft {x : Fin n} (hx : x ∈ X) (hxD : x ∉ D) :
      linkColor L X {x, a} = s := by
    rw [unordered_pair_comm x a]
    exact bool_eq_not_of_ne (hCompat (hAvoid hxD).2.2.2.1.symm hab
      (fun h => hb (h.mp hx)) (fun h => (hAvoid hxD).2.1 ((mem_badPartners hBU a x).mpr h)) habGood)
  have hRight {x : Fin n} (hx : x ∉ X) (hxD : x ∉ D) :
      linkColor L X {x, b} = s := by
    rw [unordered_pair_comm x b]
    have hba : ({b, a} : Finset (Fin n)) ∉ B := by simpa only [unordered_pair_comm b a] using habGood
    have hh := bool_eq_not_of_ne (hCompat (hAvoid hxD).2.2.2.2.symm hab.symm
      (fun h => hx (h.mpr ha)) (fun h => (hAvoid hxD).2.2.1 ((mem_badPartners hBU b x).mpr h)) hba)
    simpa only [s, unordered_pair_comm b a] using hh
  have hAnchor {x : Fin n} (hxD : x ∉ D) :
      ∃ z : Fin n, x ≠ z ∧ ¬ (x ∈ X ↔ z ∈ X) ∧
        ({x, z} : Finset (Fin n)) ∉ B ∧ linkColor L X {x, z} = !s := by
    by_cases hx : x ∈ X
    · have hZ : ((badPartners B x).card : ℝ) < ((Xᶜ).card : ℝ) := by
        have h := hArea false
        change 2 * η * (n : ℝ) < ((Xᶜ).card : ℝ) at h
        linarith only [h, hPartner (hAvoid hxD).1, hηn]
      obtain ⟨z, hzC, hzNot⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast hZ)
      have hz := mem_compl.mp hzC
      have hxz : x ≠ z := fun h => hz (h ▸ hx)
      have hg : ({x, z} : Finset (Fin n)) ∉ B := fun h => hzNot ((mem_badPartners hBU x z).mpr h)
      have ha' : ({x, a} : Finset (Fin n)) ∉ B := by
        rw [unordered_pair_comm]
        exact fun h => (hAvoid hxD).2.1 ((mem_badPartners hBU a x).mpr h)
      have hh := bool_eq_not_of_ne (hCompat hxz (hAvoid hxD).2.2.2.1
        (fun h => hz (h.mpr ha)) hg ha')
      exact ⟨z, hxz, fun h => hz (h.mp hx), hg, by rwa [hLeft hx hxD] at hh⟩
    · have hZ : ((badPartners B x).card : ℝ) < (X.card : ℝ) := by
        have h := hArea true
        change 2 * η * (n : ℝ) < (X.card : ℝ) at h
        linarith only [h, hPartner (hAvoid hxD).1, hηn]
      obtain ⟨z, hz, hzNot⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast hZ)
      have hxz : x ≠ z := fun h => hx (h ▸ hz)
      have hg : ({x, z} : Finset (Fin n)) ∉ B := fun h => hzNot ((mem_badPartners hBU x z).mpr h)
      have hb' : ({x, b} : Finset (Fin n)) ∉ B := by
        rw [unordered_pair_comm]
        exact fun h => (hAvoid hxD).2.2.1 ((mem_badPartners hBU b x).mpr h)
      have hh := bool_eq_not_of_ne (hCompat hxz (hAvoid hxD).2.2.2.2
        (fun h => hb (h.mp hz)) hg hb')
      exact ⟨z, hxz, fun h => hx (h.mpr hz), hg, by rwa [hRight hx hxD] at hh⟩
  refine ⟨D, hD, s, ?_⟩
  intro x y hxy hxD _ hGood
  by_cases hSame : x ∈ X ↔ y ∈ X
  · rw [if_pos hSame]
    obtain ⟨z, hxz, hxzColor, hzGood, hzLabel⟩ := hAnchor hxD
    have hDifferent : ¬ (y ∈ X ↔ z ∈ X) := fun h => hxzColor (hSame.trans h)
    have hh := bool_eq_not_of_ne (hCompat hxy hxz hDifferent hGood hzGood)
    rw [hzLabel, Bool.not_not] at hh
    exact hh
  · rw [if_neg hSame]
    by_cases hx : x ∈ X
    · have ha' : ({x, a} : Finset (Fin n)) ∉ B := by
        rw [unordered_pair_comm]
        exact fun h => (hAvoid hxD).2.1 ((mem_badPartners hBU a x).mpr h)
      have hDifferent : ¬ (y ∈ X ↔ a ∈ X) := fun h => hSame ((iff_of_true hx ha).trans h.symm)
      have hh := bool_eq_not_of_ne (hCompat hxy (hAvoid hxD).2.2.2.1 hDifferent hGood ha')
      rwa [hLeft hx hxD] at hh
    · have hb' : ({x, b} : Finset (Fin n)) ∉ B := by
        rw [unordered_pair_comm]
        exact fun h => (hAvoid hxD).2.2.1 ((mem_badPartners hBU b x).mpr h)
      have hDifferent : ¬ (y ∈ X ↔ b ∈ X) := fun h => hSame ((iff_of_false hx hb).trans h.symm)
      have hh := bool_eq_not_of_ne (hCompat hxy (hAvoid hxD).2.2.2.2 hDifferent hGood hb')
      rwa [hRight hx hxD] at hh

private def template3 (X : Finset V) (s : Bool) : Hypergraph V :=
  if s then parityTemplate 3 X else completeEdges 3 \ parityTemplate 3 X

private theorem uniform_template3 (X : Finset V) (s : Bool) : Uniform 3 (template3 X s) := by
  intro e he
  cases s
  · change e ∈ completeEdges 3 \ parityTemplate 3 X at he
    exact mem_completeEdges.mp (mem_sdiff.mp he).1
  · change e ∈ (completeEdges 3).filter (fun e => partSize X e % 2 = 1) at he
    exact mem_completeEdges.mp (mem_filter.mp he).1

omit [Fintype V] in
private theorem partSize_insert_of_new (X e : Finset V) (z : V) (hz : z ∉ e) :
    partSize X (insert z e) = partSize X e + if z ∈ X then 1 else 0 := by
  by_cases h : z ∈ X
  · have hn : z ∉ e ∩ X := fun hz' => hz (mem_inter.mp hz').1
    simp only [partSize, h, if_true, insert_inter_of_mem h, card_insert_of_notMem hn]
  · simp only [partSize, h, if_false, insert_inter_of_notMem h, Nat.add_zero]

private theorem template3_pairNeighbors (X : Finset V) (s : Bool) {x y : V} (hxy : x ≠ y) :
    pairNeighbors (template3 X s) {x, y} =
      sideOf X (if (x ∈ X ↔ y ∈ X) then s else !s) \ {x, y} := by
  ext z
  simp only [mem_pairNeighbors, mem_sdiff]
  by_cases hz : z ∈ ({x, y} : Finset V)
  · simp [hz]
  have hcard : (insert z ({x, y} : Finset V)).card = 3 := by
    rw [card_insert_of_notMem hz, card_eq_two.mpr ⟨x, y, hxy, rfl⟩]
  have hpart : partSize X (insert z {x, y}) =
      ((if y ∈ X then 1 else 0) + (if x ∈ X then 1 else 0)) + (if z ∈ X then 1 else 0) := by
    rw [partSize_insert_of_new X {x, y} z hz,
      partSize_insert_of_new X {y} x (by simpa using hxy)]
    by_cases hy : y ∈ X <;> simp [partSize, hy]
  cases s <;> by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> by_cases hzX : z ∈ X <;>
    simp [template3, sideOf, parityTemplate, hcard, hpart, hz, hx, hy, hzX]

private def localDifference (L T : Hypergraph V) (e : Finset V) : Finset V :=
  (pairNeighbors L e \ pairNeighbors T e) ∪ (pairNeighbors T e \ pairNeighbors L e)

private theorem symmDiffCard_le_sum_localDifference (L T : Hypergraph V)
    (hL : Uniform 3 L) (hT : Uniform 3 T) :
    symmDiffCard L T ≤ ∑ e ∈ completeEdges 2, (localDifference L T e).card := by
  let D := (L \ T) ∪ (T \ L)
  let fs (e : Finset V) := (localDifference L T e).image (fun v => insert v e)
  have hsub : D ⊆ (completeEdges 2).biUnion fs := by
    intro q hq
    have hcard : q.card = 3 := by
      rcases mem_union.mp hq with hq | hq
      · exact hL _ (mem_sdiff.mp hq).1
      · exact hT _ (mem_sdiff.mp hq).1
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < q.card)
    let e := q.erase z
    have he : e ∈ completeEdges 2 := mem_completeEdges.mpr (by
      rw [show e = q.erase z from rfl, card_erase_of_mem hz, hcard])
    have hn : z ∉ e := notMem_erase _ _
    have hi : insert z e = q := insert_erase hz
    have hm (H : Hypergraph V) : z ∈ pairNeighbors H e ↔ q ∈ H := by
      rw [mem_pairNeighbors, hi]
      simp [hn]
    refine mem_biUnion.mpr ⟨e, he, mem_image.mpr ⟨z, ?_, hi⟩⟩
    simpa only [D, localDifference, mem_union, mem_sdiff, hm] using hq
  have hcard : D.card = symmDiffCard L T := by
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun q hq ht => (mem_sdiff.mp hq).2 (mem_sdiff.mp ht).1
  rw [← hcard]
  exact (card_le_card hsub).trans (card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => card_image_le))

private theorem labels_control_localDifference {n : ℕ} {L : Hypergraph (Fin n)} {X : Finset (Fin n)}
    (hM : PairLinksMonochromatic L X) {β η : ℝ} (hβ : 0 ≤ β)
    (hbal : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * n)
    {x y : Fin n} (hxy : x ≠ y) (s : Bool)
    (hGood : ({x, y} : Finset (Fin n)) ∉ lowPairs L ((1 / 2 - η) * n))
    (hCorrect : linkColor L X {x, y} = if (x ∈ X ↔ y ∈ X) then s else !s) :
    ((localDifference L (template3 X s) {x, y}).card : ℝ) ≤ (β + η) * (n : ℝ) := by
  let e : Finset (Fin n) := {x, y}
  have he : e.card = 2 := card_eq_two.mpr ⟨x, y, hxy, rfl⟩
  let A := pairNeighbors L e
  let T := pairNeighbors (template3 X s) e
  let C := sideOf X (linkColor L X e)
  have hT : T = C \ e := by
    change pairNeighbors (template3 X s) {x, y} = sideOf X (linkColor L X {x, y}) \ {x, y}
    rw [template3_pairNeighbors X s hxy, hCorrect]
  have hAC : A ⊆ C := pairNeighbors_subset_side hM (mem_completeEdges.mpr he)
  have hAT : A ⊆ T := by
    rw [hT]
    exact fun z hz => mem_sdiff.mpr ⟨hAC hz, (mem_pairNeighbors.mp hz).1⟩
  have hDC : localDifference L (template3 X s) e ⊆ C \ A := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact ((mem_sdiff.mp hz).2 (hAT (mem_sdiff.mp hz).1)).elim
    · have hh : z ∈ T := (mem_sdiff.mp hz).1
      rw [hT] at hh
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hh).1, (mem_sdiff.mp hz).2⟩
  have hcard : ((localDifference L (template3 X s) e).card : ℝ) + (A.card : ℝ) ≤ (C.card : ℝ) := by
    have h := Nat.add_le_add_right (card_le_card hDC) A.card
    rw [card_sdiff_add_card_eq_card hAC] at h
    exact_mod_cast h
  have hLow : (1 / 2 - η) * (n : ℝ) ≤ (A.card : ℝ) :=
    le_of_not_gt (fun h => hGood (mem_lowPairs.mpr ⟨he, h⟩))
  have hSide := (sideOf_size_bounds X hβ hbal (linkColor L X e)).2
  change ((localDifference L (template3 X s) e).card : ℝ) ≤ _
  nlinarith only [hLow, hSide, hcard]

private theorem error_bound_of_core {n : ℕ} {L : Hypergraph (Fin n)} {X : Finset (Fin n)}
    (hL : Uniform 3 L) (hM : PairLinksMonochromatic L X) {β η : ℝ}
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (hβη : β ≤ η)
    (hbal : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ β * n)
    (D : Finset (Fin n)) (hD : (D.card : ℝ) ≤ 4 * η * (n : ℝ))
    (hFew : ((lowPairs L ((1 / 2 - η) * (n : ℝ))).card : ℝ) ≤ η * (n : ℝ)^2)
    (s : Bool) (hCore : ∀ x y : Fin n, x ≠ y → x ∉ D → y ∉ D →
      ({x, y} : Finset (Fin n)) ∉ lowPairs L ((1 / 2 - η) * (n : ℝ)) →
      linkColor L X {x, y} = if (x ∈ X ↔ y ∈ X) then s else !s) :
    (symmDiffCard L (template3 X s) : ℝ) ≤ 7 * η * (n : ℝ)^3 := by
  classical
  let B := lowPairs L ((1 / 2 - η) * (n : ℝ))
  let C : Finset (Finset (Fin n)) := completeEdges 2
  let incident (x : Fin n) := (univ : Finset (Fin n)).image (fun y => ({x, y} : Finset (Fin n)))
  let E := B ∪ D.biUnion incident
  let diff := localDifference L (template3 X s)
  have hIncident : (D.biUnion incident).card ≤ D.card * n := by
    apply card_biUnion_le_card_mul
    intro x _
    exact card_image_le.trans_eq (by simp)
  have hE : (E.card : ℝ) ≤ 5 * η * (n : ℝ)^2 := by
    have h := (card_union_le B (D.biUnion incident)).trans (Nat.add_le_add_left hIncident _)
    have hcast : (E.card : ℝ) ≤ (B.card : ℝ) + (D.card : ℝ) * n := by exact_mod_cast h
    have hd₁ := mul_le_mul_of_nonneg_right hD (show (0 : ℝ) ≤ n by positivity)
    change (B.card : ℝ) ≤ _ at hFew
    nlinarith only [hcast, hd₁, hFew]
  have hlocal (e : Finset (Fin n)) (he : e ∈ C) :
      ((diff e).card : ℝ) ≤ (β + η) * n + if e ∈ E then (n : ℝ) else 0 := by
    by_cases hc : e ∈ E
    · have h : ((diff e).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (diff e).card ≤ n by simpa using card_le_univ (diff e))
      rw [if_pos hc]
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_completeEdges.mp he)
      have hx : x ∉ D := fun h => hc (mem_union_right _ (mem_biUnion.mpr
        ⟨x, h, mem_image_of_mem _ (mem_univ y)⟩))
      have hy : y ∉ D := fun h => hc (mem_union_right _ (mem_biUnion.mpr
        ⟨y, h, mem_image.mpr ⟨x, mem_univ x, unordered_pair_comm y x⟩⟩))
      have hg : ({x, y} : Finset (Fin n)) ∉ B := fun h => hc (mem_union_left _ h)
      rw [if_neg hc, add_zero]
      exact labels_control_localDifference hM hβ hbal hxy s hg (hCore x y hxy hx hy hg)
  have hC : (C.card : ℝ) ≤ (n : ℝ)^2 := by
    have h : C.card = n.choose 2 := by simp [C, completeEdges, card_powersetCard]
    rw [h]
    exact_mod_cast Nat.choose_le_pow n 2
  have hCE : (((C.filter fun e => e ∈ E).card) : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast card_le_card (show C.filter (fun e => e ∈ E) ⊆ E by
      intro e he
      exact (mem_filter.mp he).2)
  have hcost : ∑ e ∈ C, ((diff e).card : ℝ) ≤ 7 * η * (n : ℝ)^3 := calc
    _ ≤ ∑ e ∈ C, ((β + η) * (n : ℝ) + if e ∈ E then (n : ℝ) else 0) :=
      Finset.sum_le_sum hlocal
    _ = (C.card : ℝ) * ((β + η) * (n : ℝ)) + ((C.filter (fun e => e ∈ E)).card : ℝ) * n := by
      rw [sum_add_distrib, ← sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ (n : ℝ)^2 * ((β + η) * (n : ℝ)) + (E.card : ℝ) * n :=
      add_le_add (mul_le_mul_of_nonneg_right hC (by positivity))
        (mul_le_mul_of_nonneg_right hCE (by positivity))
    _ ≤ (n : ℝ)^2 * ((η + η) * (n : ℝ)) + (5 * η * (n : ℝ)^2) * n := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (add_le_add hβη le_rfl) (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right hE (by positivity))
    _ = _ := by ring
  have hDiff : (symmDiffCard L (template3 X s) : ℝ) ≤ ∑ e ∈ C, ((diff e).card : ℝ) := by
    exact_mod_cast symmDiffCard_le_sum_localDifference L (template3 X s) hL (uniform_template3 X s)
  exact hDiff.trans hcost

/-- CHLZZ Lemma 4.3, using an anchor mixed pair to synchronize labels. -/
theorem monochromaticLinkStability : MonochromaticLinkStability := by
  intro ξ hξ
  let η : ℝ := min (ξ / 10) (1 / 100)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηsmall : η ≤ (1 / 100 : ℝ) := min_le_right _ _
  have hηξ : η ≤ ξ / 10 := min_le_left _ _
  let β := η^3 / 12
  have hβ : 0 < β := by unfold β; positivity
  have hηsq : η ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ hη.le (show η ≤ 1 by linarith) 2
    simpa using h
  have hβη : β ≤ η := by
    have h := mul_le_mul_of_nonneg_right hηsq hη.le
    dsimp only [β]
    nlinarith only [h, hη]
  have hβsmall : β ≤ 1 / 6 := by linarith only [hβη, hηsmall]
  have hβηsmall : 2 * η + β < 1 / 2 := by linarith only [hβη, hηsmall]
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 / η) (1 / β))
  refine ⟨β, hβ, max 2 N, ?_⟩
  intro n hn L X hL hbal hdense hM
  have hn₂ : 2 ≤ n := by omega
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hnℝ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hNη : (2 : ℝ) ≤ η * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp ((le_max_left _ _).trans (hN.trans hnN))
  have hNβ : (1 : ℝ) ≤ β * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hβ).mp ((le_max_right _ _).trans (hN.trans hnN))
  have hfew₀ := lowPair_bound hn₂ L X hL hM hβ.le hη hNβ hbal hdense
  have hscale : (3 * β / η) = η^2 / 4 := by
    unfold β
    field_simp [hη.ne']; ring
  rw [hscale] at hfew₀
  have hfew : ((lowPairs L ((1 / 2 - η) * (n : ℝ))).card : ℝ) ≤ η^2 * (n : ℝ)^2 / 2 := by
    have h : 0 ≤ η^2 * (n : ℝ)^2 := by positivity
    linarith only [hfew₀, h]
  have hfew' : ((lowPairs L ((1 / 2 - η) * (n : ℝ))).card : ℝ) ≤ η * (n : ℝ)^2 := by
    have hm := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith only [hηsmall]) hη.le
    have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ (n : ℝ)^2 by positivity)
    have hh : 0 ≤ η^2 * (n : ℝ)^2 := by positivity
    nlinarith only [hfew, h, hh]
  obtain ⟨D, hD, s, hCore⟩ := core_pair_labels X hM hβ.le hβsmall hη hηsmall hβηsmall
    hnℝ hNη hbal hfew
  have hbound := error_bound_of_core hL hM hβ.le hη.le hβη hbal D hD hfew' s hCore
  have hξ' : 7 * η * (n : ℝ)^3 ≤ ξ * (n : ℝ)^3 :=
    mul_le_mul_of_nonneg_right (by linarith only [hηξ, hξ]) (by positivity)
  cases s
  · exact (min_le_right _ _).trans (hbound.trans hξ')
  · exact (min_le_left _ _).trans (hbound.trans hξ')

theorem chlzzLinkStability : CHLZZLinkStability :=
  chlzzLinkStability_of_pair_links monochromaticLinkStability

end AntiRamsey
