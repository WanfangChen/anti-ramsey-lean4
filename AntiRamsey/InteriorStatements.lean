import AntiRamsey.ExternalStatements
import AntiRamsey.Propagation
import AntiRamsey.BestPartition

/-! Interfaces for the quantitative local estimates. Their proofs are in
`VertexDegree` and `PairDegree`. -/

namespace AntiRamsey

open Finset

variable {V C : Type*} [DecidableEq V]

def TightCycleFree (m : ℕ) (R : Hypergraph V) : Prop :=
  ¬ ∃ z : Fin m ↪ V, cycleEdges z ⊆ R

theorem tightCycleFree_of_injOn {m : ℕ} {c : Coloring V C} {R : Hypergraph V}
    (hc : NoRainbowCycle m c) (hR : Set.InjOn c (↑R : Set (Finset V))) :
    TightCycleFree m R := by
  intro ⟨z, hz⟩
  apply hc
  exact ⟨z, fun _ ha _ hb h => hR (hz ha) (hz hb) h⟩

/-- Claim 4.4 with the global balance and error bounds as inputs. -/
def VertexDegreeStability (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ α δ : ℝ, 0 < α ∧ α ≤ 1/6 ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ (R : Hypergraph (Fin n)) (X : Finset (Fin n)), Uniform 4 R →
        TightCycleFree (cycleLength k) R → TwoPageFree (cycleLength k) R →
        BestPartition.MaximizesOverlap R X →
        (∀ v : Fin n, templateBound n - templateBound (n-1) ≤ degree R {v}) →
        |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ (α/2) * n →
        ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ)^4 →
        ∀ v : Fin n, (degree (oddTemplate X \ R) {v} : ℝ) +
          (degree (R \ oddTemplate X) {v} : ℝ) ≤ ε * (n : ℝ)^3

/-- Claim 4.6, in the local form that the proof uses. -/
def BadPairDegreeBound (k : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ (R : Hypergraph (Fin n)) (X : Finset (Fin n)), Uniform 4 R →
      TightCycleFree (cycleLength k) R → TwoPageFree (cycleLength k) R →
      MissingVertexBounds X R ε →
      ∀ p : Finset (Fin n), p.card = 2 →
        (degree (R \ oddTemplate X) p : ℝ) < η * (n : ℝ)^2

end AntiRamsey
