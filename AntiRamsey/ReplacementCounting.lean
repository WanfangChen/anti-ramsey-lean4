import AntiRamsey.Intersecting
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace AntiRamsey

open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Counting an incident edge once for each vertex outside the fixed set.
For a singleton this gives the factor three in Lemma 3.1, and for a pair
it gives the factor two. -/
theorem sum_degree_extensions (G : Hypergraph V) (s : Finset V) (hG : Uniform 4 G) :
    ∑ w ∈ sᶜ, degree G (insert w s) = (4 - s.card) * degree G s := by
  classical
  change ∑ w ∈ sᶜ, (G.filter (fun e => insert w s ⊆ e)).card = _
  calc
    _ = ∑ w ∈ sᶜ, ∑ e ∈ G, if insert w s ⊆ e then 1 else 0 := by
      simp only [Finset.card_filter]
    _ = ∑ e ∈ G, ∑ w ∈ sᶜ, if insert w s ⊆ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ G, if s ⊆ e then 4 - s.card else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hfilter : (sᶜ).filter (fun w => insert w s ⊆ e) =
          if s ⊆ e then e \ s else ∅ := by
        ext w
        by_cases hse : s ⊆ e
        · simp [hse, Finset.insert_subset_iff, and_comm]
        · simp [hse, Finset.insert_subset_iff]
      rw [← Finset.card_filter, hfilter]
      by_cases hse : s ⊆ e
      · simp [hse, Finset.card_sdiff_of_subset hse, hG e he]
      · simp [hse]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [degree, Nat.mul_comm]

/-- A bound on the bad extension vertices for a given singleton or pair.
The statement uses an arbitrary real threshold and a finite ground set. -/
theorem count_large_degree_extensions (G : Hypergraph V) (s : Finset V) (hG : Uniform 4 G)
    (t : ℝ) :
    t * (((sᶜ).filter (fun w => t < (degree G (insert w s) : ℝ))).card : ℝ) ≤
      ((4 - s.card : ℕ) : ℝ) * (degree G s : ℝ) := by
  classical
  let B := (sᶜ).filter (fun w => t < (degree G (insert w s) : ℝ))
  change t * (B.card : ℝ) ≤ _
  calc
    _ = ∑ _ ∈ B, t := by simp [mul_comm]
    _ ≤ ∑ w ∈ B, (degree G (insert w s) : ℝ) := by
      exact Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2.le)
    _ ≤ ∑ w ∈ sᶜ, (degree G (insert w s) : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast sum_degree_extensions G s hG

/-- Across a family of fixed sets, the total number of exceptional vertices
is bounded by summing the individual extension estimates. -/
theorem card_high_degree_union_le (G : Hypergraph V) (hG : Uniform 4 G)
    (family : Hypergraph V) (j : ℕ) (t D : ℝ) (ht : 0 < t)
    (hcard : ∀ s ∈ family, s.card = j) (hdegree : ∀ s ∈ family, (degree G s : ℝ) ≤ D) :
    ((family.biUnion (fun s => (sᶜ).filter
      (fun w => t < (degree G (insert w s) : ℝ)))).card : ℝ) ≤
        (family.card : ℝ) * (((4 - j : ℕ) : ℝ) * D / t) := by
  classical
  let familyBad (s : Finset V) := (sᶜ).filter
    (fun w => t < (degree G (insert w s) : ℝ))
  change ((family.biUnion familyBad).card : ℝ) ≤ _
  have summation : ((family.biUnion familyBad).card : ℝ) ≤
      ∑ s ∈ family, ((familyBad s).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s := family) (t := familyBad)
  calc
    _ ≤ ∑ s ∈ family, ((familyBad s).card : ℝ) := summation
    _ ≤ ∑ _ ∈ family, (((4 - j : ℕ) : ℝ) * D / t) := by
      apply Finset.sum_le_sum
      intro s hs
      apply (le_div_iff₀ ht).2
      rw [mul_comm]
      have hd := count_large_degree_extensions G s hG t
      rw [hcard s hs] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (hdegree s hs) (Nat.cast_nonneg _))
    _ = _ := by simp

/-- Four successive replacement tests, where fixing the other coordinates
leaves at most `bound` failed choices for the coordinate under test. -/
theorem card_failed_four_replacements_le
    (badChoices : Fin 4 → (Fin 3 → V) → Finset V) (bound : ℕ)
    (hbound : ∀ i p, (badChoices i p).card ≤ bound) :
    ((Finset.univ : Finset (Fin 4 → V)).filter
      (fun x => ∃ i : Fin 4, x i ∈ badChoices i (x ∘ i.succAbove))).card ≤
        4 * (Fintype.card V)^3 * bound := by
  classical
  let bad (i : Fin 4) : Finset (Fin 4 → V) :=
    Finset.univ.filter fun x => x i ∈ badChoices i (x ∘ i.succAbove)
  have hsingle (i : Fin 4) : (bad i).card ≤ (Fintype.card V)^3 * bound := by
    let key (x : Fin 4 → V) : Fin 3 → V := x ∘ i.succAbove
    have hf (p : Fin 3 → V) :
        ((bad i).filter fun x => key x = p).card ≤ bound := by
      refine (Finset.card_le_card_of_injOn (fun x => x i) ?_ ?_).trans (hbound i p)
      · intro x hx
        change x ∈ (bad i).filter (fun x => key x = p) at hx
        obtain ⟨hx, hkey⟩ := Finset.mem_filter.mp hx
        change x ∈ (Finset.univ : Finset (Fin 4 → V)).filter
          (fun y => y i ∈ badChoices i (key y)) at hx
        simpa only [hkey] using (Finset.mem_filter.mp hx).2
      · intro x hx y hy hxy
        change x ∈ (bad i).filter (fun x => key x = p) at hx
        change y ∈ (bad i).filter (fun y => key y = p) at hy
        have hkey := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
        funext j
        by_cases hj : j = i
        · simpa only [hj] using hxy
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun hkey a
    have count := card_le_mul_of_fibers_le (bad i) Finset.univ key bound
      (fun _ _ => Finset.mem_univ _) (fun p _ => hf p)
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using count
  have hunion : ((Finset.univ : Finset (Fin 4 → V)).filter
      (fun x => ∃ i : Fin 4, x i ∈ badChoices i (x ∘ i.succAbove))) =
      (Finset.univ : Finset (Fin 4)).biUnion bad := by
    ext x
    simp [bad]
  rw [hunion]
  calc
    _ ≤ ∑ i : Fin 4, (bad i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 4, (Fintype.card V)^3 * bound :=
      Finset.sum_le_sum fun i _ => hsingle i
    _ = _ := by simp [Nat.mul_assoc]

end AntiRamsey
