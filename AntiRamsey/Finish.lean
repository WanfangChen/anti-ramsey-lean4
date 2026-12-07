import AntiRamsey.Basic
import AntiRamsey.Charging
import Mathlib.Tactic.Ring

/-!
# Upper bound and extremal coloring given the local estimates

The last step of the minimum-degree proof, including Claim 4.8.
-/

namespace AntiRamsey.Finish

open Finset

variable {n : ℕ} {C : Type*} [DecidableEq C]

private theorem odd_mem {X e : Finset (Fin n)} :
    e ∈ oddTemplate X ↔ e.card = 4 ∧ partSize X e % 2 = 1 := by
  simp [oddTemplate, parityTemplate]

private theorem template_card_le (X : Finset (Fin n)) :
    (oddTemplate X).card ≤ templateBound n := by
  unfold templateBound
  exact Finset.le_sup (f := fun A => (oddTemplate A).card) (Finset.mem_univ X)

private theorem card_difference_balance (R T : Hypergraph (Fin n)) :
    R.card + (T \ R).card = T.card + (R \ T).card := by
  have hR := Finset.card_sdiff_add_card R T
  have hT := Finset.card_sdiff_add_card T R
  rw [Finset.union_comm T R] at hT
  omega

/-- All good even four-sets of the same part size have the same color. -/
def GoodClassMonochromatic (c : Coloring (Fin n) C) (X : Finset (Fin n))
    (goodSet : Finset (Fin n) → Prop) : Prop :=
  ∀ e f : Finset (Fin n), e.card = 4 → f.card = 4 →
    e ∉ oddTemplate X → f ∉ oddTemplate X → goodSet e → goodSet f →
    partSize X e = partSize X f → c e = c f

/-- The upper bound and Claim 4.8 given the conclusions of the charging step.
The three extra colors are obtained from the three bad representative edges
in the equality case. -/
theorem upper_and_extremal_of_charging {c : Coloring (Fin n) C}
    {R : Hypergraph (Fin n)} {X : Finset (Fin n)}
    {goodSet : Finset (Fin n) → Prop}
    (hR : Represents 4 c R)
    (hmono : GoodClassMonochromatic c X goodSet)
    (hallGood : oddTemplate X \ R = ∅ →
      ∀ e : Finset (Fin n), e.card = 4 → e ∉ oddTemplate X → goodSet e)
    (hcharge : (R \ oddTemplate X).card ≤ (oddTemplate X \ R).card + 3)
    (hchargeEq : (R \ oddTemplate X).card = (oddTemplate X \ R).card + 3 →
      oddTemplate X \ R = ∅) :
    colorCount 4 c ≤ templateBound n + 3 ∧
      (colorCount 4 c = templateBound n + 3 → ExtremalColoring n c) := by
  classical
  let T := oddTemplate X
  let B := R \ T
  let M := T \ R
  have hct : T.card ≤ templateBound n := template_card_le X
  have hcount := card_of_represents hR
  have hbalance : R.card + M.card = T.card + B.card := card_difference_balance R T
  change B.card ≤ M.card + 3 at hcharge
  refine ⟨by omega, ?_⟩
  intro heq
  have hctEq : T.card = templateBound n := by omega
  have hbEq : B.card = M.card + 3 := by omega
  have hm : M = ∅ := hchargeEq hbEq
  have hsub : T ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp hm
  have hB3 : B.card = 3 := by
    have hzero : M.card = 0 := by simp [hm]
    omega
  have heven (e : Finset (Fin n)) (he : e ∈ B) : partSize X e % 2 = 0 := by
    have hR4 := hR.1 e (Finset.mem_sdiff.mp he).1
    have hodd : partSize X e % 2 ≠ 1 :=
      fun heodd => (Finset.mem_sdiff.mp he).2 (odd_mem.mpr ⟨hR4, heodd⟩)
    omega
  have hGood (e : Finset (Fin n)) (he : e ∈ B) : goodSet e :=
    hallGood hm e (hR.1 e (Finset.mem_sdiff.mp he).1) (Finset.mem_sdiff.mp he).2
  let index (e : Finset (Fin n)) := partSize X e / 2
  have hindex : Set.InjOn index (↑B : Set (Finset (Fin n))) := by
    intro e he f hf h
    have he' := Finset.mem_sdiff.mp he
    have hf' := Finset.mem_sdiff.mp hf
    apply hR.2.1 he'.1 hf'.1
    apply hmono e f (hR.1 e he'.1) (hR.1 f hf'.1) he'.2 hf'.2 (hGood e he) (hGood f hf)
    have h1 := heven e he
    have h2 := heven f hf
    change partSize X e / 2 = partSize X f / 2 at h
    omega
  have hrange : B.image index ⊆ Finset.range 3 := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    have hcard : partSize X e ≤ e.card := Finset.card_le_card Finset.inter_subset_left
    have he4 := hR.1 e (Finset.mem_sdiff.mp he).1
    apply Finset.mem_range.mpr
    change partSize X e / 2 < 3
    omega
  have hsurj : B.image index = Finset.range 3 := by
    apply Finset.eq_of_subset_of_card_le hrange
    rw [Finset.card_range, Finset.card_image_of_injOn hindex, hB3]
  have exists_edge (i : Fin 3) : ∃ e ∈ B, index e = i.val := by
    have hi : i.val ∈ B.image index := by rw [hsurj]; exact Finset.mem_range.mpr i.isLt
    exact Finset.mem_image.mp hi
  choose f hf hf_index using exists_edge
  have hfR (i : Fin 3) : f i ∈ R := (Finset.mem_sdiff.mp (hf i)).1
  refine ⟨X, hctEq, fun _ he _ hf' => hR.2.1 (hsub he) (hsub hf'), ?_⟩
  refine ⟨fun i => c (f i), ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact (hf_index i).symm.trans
      ((congrArg index (hR.2.1 (hfR i) (hfR j) hij)).trans (hf_index j))
  · intro e he i hi
    have hfe : e = f i := hR.2.1 (hsub he) (hfR i) hi
    exact (Finset.mem_sdiff.mp (hf i)).2 (hfe ▸ he)
  · intro i e he4 hi
    have heT : e ∉ T := by
      intro h
      have hv := (odd_mem.mp h).2
      omega
    apply hmono e (f i) he4 (hR.1 (f i) (hfR i)) heT
      (Finset.mem_sdiff.mp (hf i)).2 (hallGood hm e he4 heT) (hGood (f i) (hf i))
    have hint := hf_index i
    change partSize X (f i) / 2 = i.val at hint
    have hfEven := heven (f i) (hf i)
    omega

/-- The pair and triple degree conditions for a good even set. -/
def DegreeGood (missing : Hypergraph (Fin n)) (pairLarge tripleLarge : ℝ)
    (e : Finset (Fin n)) : Prop :=
  (∀ p : Finset (Fin n), p ⊆ e → p.card = 2 → (Charging.degree missing p : ℝ) ≤ pairLarge) ∧
    (∃ t : Finset (Fin n), t ⊆ e ∧ t.card = 3 ∧ (Charging.degree missing t : ℝ) ≤ tripleLarge)

/-- The edges in the bad family that satisfy the degree conditions of color propagation. -/
noncomputable def goodBadEdges (bad missing : Hypergraph (Fin n)) (pairLarge tripleLarge : ℝ) :
    Hypergraph (Fin n) := by
  classical
  exact bad.filter (DegreeGood missing pairLarge tripleLarge)

private theorem mem_goodBadEdges {bad missing : Hypergraph (Fin n)} {pairLarge tripleLarge : ℝ}
    {e : Finset (Fin n)} :
    e ∈ goodBadEdges bad missing pairLarge tripleLarge ↔
      e ∈ bad ∧ DegreeGood missing pairLarge tripleLarge e := by
  classical
  simp [goodBadEdges]

private theorem largeMissingDegree_of_not_good {missing : Hypergraph (Fin n)}
    {pairLarge tripleLarge : ℝ} {e : Finset (Fin n)}
    (h : ¬ DegreeGood missing pairLarge tripleLarge e) :
    Charging.LargeMissingDegree missing pairLarge tripleLarge e := by
  classical
  by_cases hp : ∃ p : Finset (Fin n), p ⊆ e ∧ p.card = 2 ∧
      pairLarge < (Charging.degree missing p : ℝ)
  · exact Or.inl hp
  · right
    intro t ht hct
    by_contra! hsmall
    have hpair (p : Finset (Fin n)) (hpe : p ⊆ e) (hcp : p.card = 2) :
        (Charging.degree missing p : ℝ) ≤ pairLarge :=
      le_of_not_gt fun hf => hp ⟨p, hpe, hcp, hf⟩
    exact h ⟨hpair, t, ht, hct, hsmall⟩

private theorem good_of_no_missing {missing : Hypergraph (Fin n)} {pairLarge tripleLarge : ℝ}
    {e : Finset (Fin n)} (h : missing = ∅) (he : e.card = 4)
    (hp : 0 ≤ pairLarge) (ht : 0 ≤ tripleLarge) : DegreeGood missing pairLarge tripleLarge e := by
  subst missing
  obtain ⟨s, hse, hcs⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ e.card by rw [he]; decide)
  refine ⟨?_, s, hse, hcs, ?_⟩
  · intro p _ _
    simpa [Charging.degree, Charging.fiber] using hp
  · simpa [Charging.degree, Charging.fiber] using ht

/-- A representative graph contains at most one good edge in each even class. -/
theorem card_goodBadEdges_le {c : Coloring (Fin n) C} {R : Hypergraph (Fin n)}
    {X : Finset (Fin n)} {pairLarge tripleLarge : ℝ}
    (hR : Represents 4 c R)
    (hmono : GoodClassMonochromatic c X (DegreeGood (oddTemplate X \ R) pairLarge tripleLarge)) :
    (goodBadEdges (R \ oddTemplate X) (oddTemplate X \ R) pairLarge tripleLarge).card ≤ 3 := by
  classical
  let G := goodBadEdges (R \ oddTemplate X) (oddTemplate X \ R) pairLarge tripleLarge
  have even {e : Finset (Fin n)} (h : e ∈ R \ oddTemplate X) : partSize X e % 2 = 0 := by
    obtain ⟨hR', hT⟩ := Finset.mem_sdiff.mp h
    have hodd : partSize X e % 2 ≠ 1 := fun ho => hT (odd_mem.mpr ⟨hR.1 e hR', ho⟩)
    omega
  calc
    G.card ≤ (Finset.range 3).card := by
      apply Finset.card_le_card_of_injOn (fun e => partSize X e / 2)
      · intro e he
        obtain ⟨he', _⟩ := mem_goodBadEdges.mp he
        have h4 := hR.1 e (Finset.mem_sdiff.mp he').1
        have hsize : partSize X e ≤ e.card := Finset.card_le_card Finset.inter_subset_left
        apply Finset.mem_range.mpr
        change partSize X e / 2 < 3
        omega
      · intro e he f hf heq
        obtain ⟨he', heg⟩ := mem_goodBadEdges.mp he
        obtain ⟨hf', hfg⟩ := mem_goodBadEdges.mp hf
        obtain ⟨heR, heT⟩ := Finset.mem_sdiff.mp he'
        obtain ⟨hfR, hfT⟩ := Finset.mem_sdiff.mp hf'
        have hev := even he'
        have hfv := even hf'
        change partSize X e / 2 = partSize X f / 2 at heq
        exact hR.2.1 heR hfR (hmono e f (hR.1 e heR) (hR.1 f hfR) heT hfT heg hfg (by omega))
    _ = 3 := Finset.card_range _

/-- Combine color propagation and a bad pair-degree bound with the charging
theorem to obtain the final upper bound and the equality characterization. -/
theorem upper_and_extremal_of_degree_bounds {c : Coloring (Fin n) C}
    {R : Hypergraph (Fin n)} {X : Finset (Fin n)}
    {pairLarge tripleLarge pairCap lightThreshold fraction : ℝ}
    (hR : Represents 4 c R)
    (hmono : GoodClassMonochromatic c X (DegreeGood (oddTemplate X \ R) pairLarge tripleLarge))
    (hpair : ∀ p : Finset (Fin n), p.card = 2 →
      (Charging.degree (R \ oddTemplate X) p : ℝ) ≤ pairCap)
    (hpairLarge : 0 ≤ pairLarge) (htripleLarge : 0 ≤ tripleLarge)
    (hθ : 3 ≤ lightThreshold) (hfrac0 : 0 ≤ fraction) (hfrac1 : fraction < 1)
    (hcapMass : 2 * pairCap ≤ fraction * lightThreshold ^ 2)
    (hgap : 10 < min (pairLarge / pairCap) (tripleLarge / (2 * lightThreshold)) * (1 - fraction)) :
    colorCount 4 c ≤ templateBound n + 3 ∧
      (colorCount 4 c = templateBound n + 3 → ExtremalColoring n c) := by
  classical
  let T := oddTemplate X
  let B := R \ T
  let M := T \ R
  let G := goodBadEdges B M pairLarge tripleLarge
  have h4B : ∀ e ∈ B, e.card = 4 := fun e he => hR.1 e (Finset.mem_sdiff.mp he).1
  have h4M : ∀ e ∈ M, e.card = 4 := fun _ he => (odd_mem.mp (Finset.mem_sdiff.mp he).1).1
  have hsub : G ⊆ B := fun _ he => (mem_goodBadEdges.mp he).1
  have hlocal : ∀ e ∈ B \ G, Charging.LargeMissingDegree M pairLarge tripleLarge e := by
    intro e he
    obtain ⟨heB, heG⟩ := Finset.mem_sdiff.mp he
    exact largeMissingDegree_of_not_good fun good => heG (mem_goodBadEdges.mpr ⟨heB, good⟩)
  have hcharge := Charging.charging_bound h4B h4M hsub
    (card_goodBadEdges_le hR hmono) hlocal hpair hθ hfrac0 hfrac1 hcapMass hgap
  exact upper_and_extremal_of_charging hR hmono
    (fun hempty _ he4 _ => good_of_no_missing hempty he4 hpairLarge htripleLarge)
    hcharge.2.1 (fun hEq => (hcharge.2.2 hEq).2)

/-- The final step with the constants of the paper. The charging hypotheses
follow from the inequalities in the hierarchy and `3 ≤ ε₁ n`. -/
theorem upper_and_extremal_of_hierarchy {c : Coloring (Fin n) C}
    {R : Hypergraph (Fin n)} {X : Finset (Fin n)} {ε₁ ε₂ ρ₀ ρ₁ : ℝ}
    (hn : 0 < n) (hR : Represents 4 c R)
    (hmono : GoodClassMonochromatic c X
      (DegreeGood (oddTemplate X \ R) (ρ₀ * (n : ℝ) ^ 2) (ρ₁ * n)))
    (hpair : ∀ p : Finset (Fin n), p.card = 2 →
      (Charging.degree (R \ oddTemplate X) p : ℝ) < ε₂ * (n : ℝ) ^ 2)
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hε₁₀ : 0 ≤ ε₁) (hε₁₁ : ε₁ < 1)
    (hθ : 3 ≤ ε₁ * n) (hε₂ : 2 * ε₂ ≤ ε₁ ^ 3)
    (hgap : 10 < min (ρ₀ / ε₂) (ρ₁ / (2 * ε₁)) * (1 - ε₁)) :
    colorCount 4 c ≤ templateBound n + 3 ∧
      (colorCount 4 c = templateBound n + 3 → ExtremalColoring n c) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmass : 2 * (ε₂ * (n : ℝ) ^ 2) ≤ ε₁ * (ε₁ * n) ^ 2 := calc
    _ = (2 * ε₂) * (n : ℝ) ^ 2 := by ring
    _ ≤ ε₁ ^ 3 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε₂ (sq_nonneg _)
    _ = _ := by ring
  have hpairRatio : (ρ₀ * (n : ℝ) ^ 2) / (ε₂ * (n : ℝ) ^ 2) = ρ₀ / ε₂ :=
    mul_div_mul_right _ _ (pow_ne_zero _ hnR.ne')
  have htripleRatio : (ρ₁ * (n : ℝ)) / (2 * (ε₁ * n)) = ρ₁ / (2 * ε₁) := by
    rw [← mul_assoc, mul_div_mul_right _ _ hnR.ne']
  apply upper_and_extremal_of_degree_bounds hR hmono (fun p hp => (hpair p hp).le)
    (mul_nonneg hρ₀ (sq_nonneg _)) (mul_nonneg hρ₁ hnR.le) hθ hε₁₀ hε₁₁ hmass
  rwa [hpairRatio, htripleRatio]

end AntiRamsey.Finish
