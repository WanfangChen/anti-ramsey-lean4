import AntiRamsey.Finish
import AntiRamsey.Reduction

/-! The color-forcing step and the final comparison by overlap. The quantitative
successor and reachability bounds are stated below with explicit quantifiers. -/

namespace AntiRamsey

open Finset

theorem sameColor_of_rainbowCompletion {V C : Type*} [DecidableEq V]
    {m : ℕ} {c : Coloring V C} {R : Hypergraph V} {e f : Finset V}
    (hc : NoRainbowCycle m c) (hR : Set.InjOn c (↑R : Set (Finset V)))
    (z : Fin m ↪ V)
    (rest : ∀ a ∈ cycleEdges z, a ≠ e → a ≠ f →
      a ∈ R ∧ c a ≠ c e ∧ c a ≠ c f) : c e = c f := by
  classical
  by_contra hne
  apply hc
  refine ⟨z, ?_⟩
  intro a ha b hb hab
  by_cases hae : a = e
  · subst a
    by_cases hbe : b = e
    · exact hbe.symm
    by_cases hbf : b = f
    · exact (hne (hbf ▸ hab)).elim
    exact ((rest b hb hbe hbf).2.1 hab.symm).elim
  by_cases haf : a = f
  · subst a
    by_cases hbf : b = f
    · exact hbf.symm
    by_cases hbe : b = e
    · exact (hne (hbe ▸ hab.symm)).elim
    exact ((rest b hb hbe hbf).2.2 hab.symm).elim
  have har := rest a ha hae haf
  by_cases hbe : b = e
  · exact (har.2.1 (hbe ▸ hab)).elim
  by_cases hbf : b = f
  · exact (har.2.2 (hbf ▸ hab)).elim
  exact hR har.1 (rest b hb hbe hbf).1 hab

def evenPartClass {n : ℕ} (X : Finset (Fin n)) (i : ℕ) : Hypergraph (Fin n) :=
  (completeEdges 4).filter (fun e => partSize X e = i ∧ i % 2 = 0)

noncomputable def exceptions {n : ℕ} {C : Type*}
    (c : Coloring (Fin n) C) (S : Hypergraph (Fin n)) (color : C) : Hypergraph (Fin n) := by
  classical
  exact S.filter (fun e => c e ≠ color)

theorem sameColor_of_few_exceptions {n : ℕ} {C : Type*}
    (c : Coloring (Fin n) C) (S : Hypergraph (Fin n)) (x y : C)
    (h : (exceptions c S x).card + (exceptions c S y).card < S.card) : x = y := by
  classical
  by_contra hne
  have hs : S ⊆ exceptions c S x ∪ exceptions c S y := by
    intro e he
    by_cases hx : c e = x
    · exact Finset.mem_union_right _ (by simpa [exceptions, he, hx] using hne)
    · exact Finset.mem_union_left _ (by simp [exceptions, he, hx])
  exact (not_le_of_gt h) ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))

theorem goodClassMonochromatic_of_exception_bounds {n : ℕ} {C : Type*}
    (c : Coloring (Fin n) C) (X : Finset (Fin n)) (good : Finset (Fin n) → Prop)
    (K : ℕ)
    (few : ∀ e, e.card = 4 → e ∉ oddTemplate X → good e →
      (exceptions c (evenPartClass X (partSize X e)) (c e)).card ≤ K)
    (large : ∀ e, e.card = 4 → e ∉ oddTemplate X → good e →
      2 * K < (evenPartClass X (partSize X e)).card) :
    Finish.GoodClassMonochromatic c X good := by
  intro e f he hf heven feven hgood fgood hi
  have h₁ := few e he heven hgood
  have h₂ := few f hf feven fgood
  rw [← hi] at h₂
  have hlarge := large e he heven hgood
  exact sameColor_of_few_exceptions c (evenPartClass X (partSize X e)) _ _ (by omega)

/-- The small parameters in the order of the manuscript. -/
def ForSmallParameters (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ρ₁ ∈ Set.Ioo 0 c₁,
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ρ₀ ∈ Set.Ioo 0 c₀,
      ∃ cε : ℝ, 0 < cε ∧ ∀ ε ∈ Set.Ioo 0 cε, P ε ρ₀ ρ₁

def MissingVertexBounds {n : ℕ} (X : Finset (Fin n)) (R : Hypergraph (Fin n))
    (ε : ℝ) : Prop :=
  n ≤ 3 * X.card ∧ n ≤ 3 * (n - X.card) ∧
    ∀ v : Fin n, (degree (oddTemplate X \ R) {v} : ℝ) ≤ ε * (n : ℝ)^3

def smallPairs {n : ℕ} (M : Hypergraph (Fin n)) (e : Finset (Fin n)) (threshold : ℝ) : Prop :=
  ∀ p : Finset (Fin n), p ⊆ e → p.card = 2 → (degree M p : ℝ) ≤ threshold

def NotSuccessful {n : ℕ} (c : Coloring (Fin n) ℕ) (M : Hypergraph (Fin n))
    (e : Finset (Fin n)) (d w : Fin n) (pairBound tripleBound : ℝ) : Prop :=
  let e' := insert w (e.erase d)
  ¬ (w ∉ e ∧ smallPairs M e' pairBound ∧
    (∀ p : Finset (Fin n), p ⊆ e → p.card = 2 →
      (degree M (insert w p) : ℝ) ≤ tripleBound) ∧ c e' = c e)

noncomputable def failedReplacements {n : ℕ} (X : Finset (Fin n)) (c : Coloring (Fin n) ℕ)
    (M : Hypergraph (Fin n)) (e : Finset (Fin n)) (d : Fin n)
    (pairBound tripleBound : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w =>
    (w ∈ X ↔ d ∈ X) ∧ NotSuccessful c M e d w pairBound tripleBound

def AdmissibleOrder {n : ℕ} (X : Finset (Fin n)) (M : Hypergraph (Fin n))
    (a b c d : Fin n) (tripleBound : ℝ) : Prop :=
  let e : Finset (Fin n) := {a, b, c, d}
  e.card = 4 ∧ (degree M {b, c, d} : ℝ) ≤ tripleBound ∧
    (partSize X e = 0 ∨ partSize X e = 4 ∨
      (partSize X e = 2 ∧ (a ∈ X ↔ b ∈ X) ∧ (c ∈ X ↔ d ∈ X) ∧
        (a ∈ X ↔ c ∉ X)))

/-- The quantitative assertion of Lemma 3.1. The proof in the manuscript
requires a lower threshold on n, which is made explicit here. -/
def SuccessorBound (k : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForSmallParameters (fun ε ρ₀ ρ₁ =>
    ∃ N : ℕ, ∀ n ≥ N, ∀ (χ : Coloring (Fin n) ℕ)
      (R : Hypergraph (Fin n)) (X : Finset (Fin n)),
      NoRainbowCycle (4*k+2) χ → Represents 4 χ R → MissingVertexBounds X R ε →
      ∀ a b c d : Fin n,
        let M := oddTemplate X \ R
        let e : Finset (Fin n) := {a, b, c, d}
        AdmissibleOrder X M a b c d (ρ₁ * (n : ℝ)) →
        smallPairs M e (ρ₀ * (n : ℝ)^2) →
        ((failedReplacements X χ M e d (ρ₀ * (n : ℝ)^2) (ρ₁ * (n : ℝ))).card : ℝ) ≤
          K * (ρ₀/ρ₁ + ε/ρ₀ + 1/(n : ℝ)) * (n : ℝ))

/-- The quantitative assertion of Lemma 3.2. -/
def ReachabilityBound (k : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForSmallParameters (fun ε ρ₀ ρ₁ =>
    ∃ N : ℕ, ∀ n ≥ N, ∀ (χ : Coloring (Fin n) ℕ)
      (R : Hypergraph (Fin n)) (X : Finset (Fin n)),
      NoRainbowCycle (4*k+2) χ → Represents 4 χ R → MissingVertexBounds X R ε →
      ∀ e : Finset (Fin n), e.card = 4 → e ∉ oddTemplate X →
        Finish.DegreeGood (oddTemplate X \ R) (ρ₀ * (n : ℝ)^2) (ρ₁ * (n : ℝ)) e →
        ((exceptions χ (evenPartClass X (partSize X e)) (χ e)).card : ℝ) ≤
          K * (ρ₀/ρ₁ + ε/ρ₀ + 1/(n : ℝ)) * (n : ℝ)^4)

end AntiRamsey
