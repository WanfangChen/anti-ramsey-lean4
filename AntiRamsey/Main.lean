import AntiRamsey.RamseyNumber
import AntiRamsey.LowerBound
import AntiRamsey.Propagation
import Mathlib.Data.Fintype.Sum

namespace AntiRamsey

open Finset

variable {V C D : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq D]

omit [DecidableEq V] in
theorem colorCount_relabel [Fintype V] {r : ℕ} (c : Coloring V C) (f : C ↪ D) :
    colorCount r (f ∘ c) = colorCount r c := by
  classical
  unfold colorCount
  rw [← Finset.image_image, Finset.card_image_of_injective _ f.injective]

omit [DecidableEq C] [DecidableEq D] in
theorem extremalColoring_relabel {n : ℕ} {c : Coloring (Fin n) C} (f : C ↪ D)
    (h : ExtremalColoring n c) : ExtremalColoring n (f ∘ c) := by
  obtain ⟨X, hX, htop, γ, hγ, hfresh, hclass⟩ := h
  refine ⟨X, hX, ?_, f ∘ γ, f.injective.comp hγ, ?_, ?_⟩
  · exact fun _ he _ hf hcolor => htop he hf (f.injective hcolor)
  · exact fun e he i hcolor => hfresh e he i (f.injective hcolor)
  · exact fun i e he hsize => congrArg f (hclass i e he hsize)

theorem lowerConstruction_of_positive (k : ℕ) (hk : 1 ≤ k) : LowerConstruction k := by
  classical
  refine ⟨64, fun n hn => ?_⟩
  have hm : (4*k+2) % 4 = 2 := by omega
  have hmpos : 6 ≤ 4*k+2 := by omega
  obtain ⟨c, he, _, _⟩ := lower_bound hn hm hmpos
  let f : Sum (Finset (Fin n)) (Fin 3) ↪ ℕ :=
    ⟨fun x => (Fintype.equivFin _ x).val,
      fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)⟩
  exact ⟨⟨f ∘ c, extremalColoring_relabel f he⟩,
    fun _ h => extremalColoring_lower_bound hn h hm hmpos⟩

/-- The full conclusion of Theorem 1.3 follows from the stated minimum-degree
upper bound. Both the lower construction and the reduction are proved. -/
theorem main_of_reduced (k : ℕ) (hk : 1 ≤ k) (h : ReducedUpperBound k) : MainTheorem k :=
  main_of_reduced_and_construction k h (lowerConstruction_of_positive k hk)

/-- The degree and color estimates needed for the last part of Section 4.
The estimates are local proof inputs and are independent of the conclusion
about the total number of colors. -/
structure LocalUpperEstimates {n : ℕ} (c : Coloring (Fin n) ℕ) (R : Hypergraph (Fin n)) where
  X : Finset (Fin n)
  pairLarge : ℝ
  tripleLarge : ℝ
  pairCap : ℝ
  lightThreshold : ℝ
  fraction : ℝ
  exceptionBound : ℕ
  fewExceptions : ∀ e : Finset (Fin n), e.card = 4 → e ∉ oddTemplate X →
    Finish.DegreeGood (oddTemplate X \ R) pairLarge tripleLarge e →
      (exceptions c (evenPartClass X (partSize X e)) (c e)).card ≤ exceptionBound
  largeClass : ∀ e : Finset (Fin n), e.card = 4 → e ∉ oddTemplate X →
    Finish.DegreeGood (oddTemplate X \ R) pairLarge tripleLarge e →
      2 * exceptionBound < (evenPartClass X (partSize X e)).card
  badPairBound : ∀ p : Finset (Fin n), p.card = 2 →
    (Charging.degree (R \ oddTemplate X) p : ℝ) ≤ pairCap
  pairNonneg : 0 ≤ pairLarge
  tripleNonneg : 0 ≤ tripleLarge
  lightLarge : 3 ≤ lightThreshold
  fractionNonneg : 0 ≤ fraction
  fractionLtOne : fraction < 1
  capMass : 2 * pairCap ≤ fraction * lightThreshold ^ 2
  gap : 10 < min (pairLarge / pairCap) (tripleLarge / (2*lightThreshold)) * (1-fraction)

theorem upper_of_local_estimates {n : ℕ} {c : Coloring (Fin n) ℕ} {R : Hypergraph (Fin n)}
    (hR : Represents 4 c R) (h : LocalUpperEstimates c R) :
    colorCount 4 c ≤ templateBound n + 3 ∧
      (colorCount 4 c = templateBound n + 3 → ExtremalColoring n c) := by
  have mono := goodClassMonochromatic_of_exception_bounds c h.X _
    h.exceptionBound h.fewExceptions h.largeClass
  exact Finish.upper_and_extremal_of_degree_bounds hR mono h.badPairBound
    h.pairNonneg h.tripleNonneg h.lightLarge h.fractionNonneg h.fractionLtOne h.capMass h.gap

def MinimumDegreeEstimates (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (c : Coloring (Fin n) ℕ) (R : Hypergraph (Fin n)),
    NoRainbowCycle (4*k+2) c → Represents 4 c R →
    (∀ v : Fin n, templateBound n - templateBound (n-1) ≤ degree R {v}) →
    templateBound n + 3 ≤ R.card → Nonempty (LocalUpperEstimates c R)

theorem reduced_of_minimum_degree_estimates (k : ℕ)
    (h : MinimumDegreeEstimates k) : ReducedUpperBound k := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn c R hc hR hdegree hsize => ?_⟩
  obtain ⟨w⟩ := hN n hn c R hc hR hdegree hsize
  have ⟨hupper, hextremal⟩ := upper_of_local_estimates hR w
  have hcard := card_of_represents hR
  have hEq : R.card = templateBound n + 3 := by omega
  exact ⟨hEq, hextremal (hcard.symm.trans hEq)⟩

theorem main_of_minimum_degree_estimates (k : ℕ) (hk : 1 ≤ k)
    (h : MinimumDegreeEstimates k) : MainTheorem k :=
  main_of_reduced k hk (reduced_of_minimum_degree_estimates k h)

end AntiRamsey
