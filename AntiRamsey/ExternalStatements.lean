import AntiRamsey.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Statements of the external inputs. These are propositions available for
stating conditional theorems. No proof or axiom is declared for them here. -/

namespace AntiRamsey

open Finset

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

def copyEdges (f : U ↪ V) (F : Hypergraph U) : Hypergraph V :=
  F.map (Finset.mapEmbedding f).toEmbedding

def Free (F : Hypergraph U) (G : Hypergraph V) : Prop :=
  ¬ ∃ f : U ↪ V, copyEdges f F ⊆ G

noncomputable def copyCount [Fintype U] [Fintype V]
    (F : Hypergraph U) (G : Hypergraph V) : ℕ := by
  classical
  exact (univ.filter fun f : U ↪ V => copyEdges f F ⊆ G).card

def cycleLength (k : ℕ) : ℕ := 4 * k + 2

def tightCycle (m : ℕ) : Hypergraph (Fin m) :=
  cycleEdges (Function.Embedding.refl _)

def tightCycleMinus (m : ℕ) (i : Fin m) : Hypergraph (Fin m) :=
  cyclePage (Function.Embedding.refl _) i

def symmDiffCard (G H : Hypergraph V) : ℕ := (G \ H).card + (H \ G).card

/-- Paper Theorem 2.3, from CHLZZ Theorems 1.1 and 1.3. The deleted window
may be chosen arbitrarily. -/
def CHLZZStability : Prop :=
  ∀ k ≥ 1, ∀ i : Fin (cycleLength k), ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ G : Hypergraph (Fin n),
      Uniform 4 G → Free (tightCycleMinus (cycleLength k) i) G →
      (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (G.card : ℝ) →
      ∃ X : Finset (Fin n), (symmDiffCard G (oddTemplate X) : ℝ) ≤ δ * (n : ℝ)^4

/-- Non-induced hypergraph removal in the form needed by Theorem 2.4. -/
def HypergraphRemoval (r : ℕ) : Prop :=
  ∀ q (F : Hypergraph (Fin q)), Uniform r F → ∀ γ : ℝ, 0 < γ →
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ G : Hypergraph (Fin n), Uniform r G →
      (copyCount F G : ℝ) ≤ η * (n : ℝ)^q →
      ∃ H : Hypergraph (Fin n), H ⊆ G ∧ Free F H ∧ ((G \ H).card : ℝ) ≤ γ * (n : ℝ)^r

/-- Paper Lemma 2.5. -/
def DenseTwoPageStability : Prop :=
  ∀ k ≥ 1, ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ R : Hypergraph (Fin n),
      Uniform 4 R → TwoPageFree (cycleLength k) R →
      (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (R.card : ℝ) →
      ∃ X : Finset (Fin n), (symmDiffCard R (oddTemplate X) : ℝ) ≤ δ * (n : ℝ)^4

/-- The four configurations before paper Lemma 2.6 have these three triples.
The labels 0 through 4 stand for manuscript labels 1 through 5. -/
def linkPatternEdges : Hypergraph (Fin 5) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}}

def linkPatternBlue (p : Fin 4) : Finset (Fin 5) :=
  if p.val = 0 then {4}
  else if p.val = 1 then {0, 1}
  else if p.val = 2 then {0, 1, 2, 3}
  else {2, 3, 4}

def TwoColoredLinkCopy (p : Fin 4) (X : Finset V) (L : Hypergraph V) (f : Fin 5 ↪ V) : Prop :=
  copyEdges f linkPatternEdges ⊆ L ∧ ∀ v : Fin 5, f v ∈ X ↔ v ∈ linkPatternBlue p

noncomputable def coloredLinkCopyCount [Fintype V] (p : Fin 4)
    (X : Finset V) (L : Hypergraph V) : ℕ := by
  classical
  exact (univ.filter (TwoColoredLinkCopy p X L)).card

def vertexLink (G : Hypergraph V) (v : V) : Hypergraph V :=
  (G.filter (fun e => v ∈ e)).image (fun e => e.erase v)

noncomputable def localPageCompletionCount [Fintype V] (m : ℕ) (G : Hypergraph V)
    (v : V) (f : Fin 5 ↪ V) : ℕ := by
  classical
  let prescribed := (copyEdges f linkPatternEdges).image (insert v)
  exact (univ.filter fun choice : (Fin m ↪ V) × Fin m =>
    let page := cyclePage choice.1 choice.2
    page ⊆ G ∧ page.filter (fun e => v ∈ e) = prescribed).card

/-- Paper Lemma 2.6, following CHLZZ Lemma 4.10. -/
def CHLZZLocalExtension : Prop :=
  ∀ k ≥ 1, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (G : Hypergraph (Fin n)) (v : Fin n) (X : Finset (Fin n)),
      Uniform 4 G → v ∉ X → n ≤ 3 * X.card → n ≤ 3 * (n - X.card - 1) →
      G.filter (fun e => v ∉ e) = (oddTemplate X).filter (fun e => v ∉ e) →
      ∀ (p : Fin 4) (f : Fin 5 ↪ Fin n), TwoColoredLinkCopy p X (vertexLink G v) f →
        c * (n : ℝ)^(cycleLength k - 6) ≤ (localPageCompletionCount (cycleLength k) G v f : ℝ)

/-- Paper Proposition 2.7, corresponding to CHLZZ Proposition 4.2. -/
def CHLZZLinkStability : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ α ζ : ℝ, 0 < α ∧ 0 < ζ ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ (L : Hypergraph (Fin n)) (X : Finset (Fin n)),
      Uniform 3 L → |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ α * (n : ℝ) →
      (1 / 2 - α) * (n.choose 3 : ℝ) ≤ (L.card : ℝ) →
      (∀ p, (coloredLinkCopyCount p X L : ℝ) ≤ ζ * (n : ℝ)^5) →
        (min (symmDiffCard L (parityTemplate 3 X))
          (symmDiffCard L (completeEdges 3 \ parityTemplate 3 X)) : ℝ) ≤ ξ * (n : ℝ)^3

end AntiRamsey
