import AntiRamsey.LowerBound
import AntiRamsey.ExternalStatements
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The maximizing partition

Claim 4.3 follows by choosing a partition that maximizes the overlap
with the representative graph and estimating its imbalance by the
exact quartic formula for the odd-bipartite template.
-/

namespace AntiRamsey.BestPartition

open Finset

variable {n : ℕ}

/-- The chosen part realizes the largest overlap with the given graph. -/
def MaximizesOverlap (R : Hypergraph (Fin n)) (X : Finset (Fin n)) : Prop :=
  ∀ Y : Finset (Fin n), (R ∩ oddTemplate Y).card ≤ (R ∩ oddTemplate X).card

theorem exists_maximizesOverlap (R : Hypergraph (Fin n)) :
    ∃ X : Finset (Fin n), MaximizesOverlap R X := by
  obtain ⟨X, _, hX⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun X => (R ∩ oddTemplate X).card) Finset.univ_nonempty
  exact ⟨X, fun Y => hX Y (Finset.mem_univ Y)⟩

private lemma template_card_le (X : Finset (Fin n)) :
    (oddTemplate X).card ≤ templateBound n :=
  Finset.le_sup (f := fun Y => (oddTemplate Y).card) (Finset.mem_univ X)

/-- If one partition has few bad edges, the maximizing partition has at
most as many. For a graph of size at least the template bound, the missing
edges are bounded by the bad edges, and the template is near-optimal. -/
theorem errors_of_maximizes {R : Hypergraph (Fin n)} {X : Finset (Fin n)} {δ : ℝ}
    (hX : MaximizesOverlap R X) (hR : templateBound n ≤ R.card)
    (hnear : ∃ Y : Finset (Fin n), ((R \ oddTemplate Y).card : ℝ) ≤ δ * (n : ℝ)^4) :
    ((R \ oddTemplate X).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
      ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
      (templateBound n : ℝ) ≤ ((oddTemplate X).card : ℝ) + δ * (n : ℝ)^4 := by
  obtain ⟨Y, hY⟩ := hnear
  have hT : (oddTemplate X).card ≤ R.card := (template_card_le X).trans hR
  have hcountX := Finset.card_sdiff_add_card_inter R (oddTemplate X)
  have hcountY := Finset.card_sdiff_add_card_inter R (oddTemplate Y)
  have hcountM := Finset.card_sdiff_add_card_inter (oddTemplate X) R
  rw [Finset.inter_comm (oddTemplate X) R] at hcountM
  have hbest := hX Y
  have hBadLe : (R \ oddTemplate X).card ≤ (R \ oddTemplate Y).card := by omega
  have hmle : (oddTemplate X \ R).card ≤ (R \ oddTemplate X).card := by omega
  have hBadCast : ((R \ oddTemplate X).card : ℝ) ≤ ((R \ oddTemplate Y).card : ℝ) := by
    exact_mod_cast hBadLe
  have hmcast : ((oddTemplate X \ R).card : ℝ) ≤ ((R \ oddTemplate X).card : ℝ) := by
    exact_mod_cast hmle
  have hb : (templateBound n : ℝ) ≤
      ((oddTemplate X).card : ℝ) + ((R \ oddTemplate X).card : ℝ) := by
    exact_mod_cast (show templateBound n ≤ (oddTemplate X).card + (R \ oddTemplate X).card by omega)
  exact ⟨hBadCast.trans hY, hmcast.trans (hBadCast.trans hY),
    hb.trans (add_le_add (le_refl _) (hBadCast.trans hY))⟩

theorem errors_of_close_template {R : Hypergraph (Fin n)} {X : Finset (Fin n)} {δ : ℝ}
    (hX : MaximizesOverlap R X) (hR : templateBound n ≤ R.card)
    (hnear : ∃ Y : Finset (Fin n), (symmDiffCard R (oddTemplate Y) : ℝ) ≤ δ * (n : ℝ)^4) :
    ((R \ oddTemplate X).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
      ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
      (templateBound n : ℝ) ≤ ((oddTemplate X).card : ℝ) + δ * (n : ℝ)^4 := by
  apply errors_of_maximizes hX hR
  obtain ⟨Y, hY⟩ := hnear
  refine ⟨Y, ?_⟩
  have hn : (R \ oddTemplate Y).card ≤ symmDiffCard R (oddTemplate Y) := by
    simp [symmDiffCard]
  exact (show ((R \ oddTemplate Y).card : ℝ) ≤ (symmDiffCard R (oddTemplate Y) : ℝ) by
    exact_mod_cast hn).trans hY

/-- The signed difference in the part sizes, in the real numbers. -/
def imbalance (X : Finset (Fin n)) : ℝ := (X.card : ℝ) - (Xᶜ.card : ℝ)

private lemma card_parts (X : Finset (Fin n)) : X.card + Xᶜ.card = n := by
  simp

private lemma choose_three_real (a : ℕ) :
    6 * (a.choose 3 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
  by_cases ha : 3 ≤ a
  · have h := choose_three_scaled (a - 3)
    rw [show a - 3 + 3 = a by omega, show a - 3 + 2 = a - 1 by omega,
      show a - 3 + 1 = a - 2 by omega] at h
    have h' : 6 * (a.choose 3 : ℝ) = (a : ℝ) * ((a - 1 : ℕ) : ℝ) *
        ((a - 2 : ℕ) : ℝ) := by exact_mod_cast h
    simpa [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega)] using h'
  · have hzero : a.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases h with rfl | rfl | rfl <;> norm_num [hzero]

/-- The exact version of the quartic expression in Claim 4.3. -/
theorem template_card_polynomial (X : Finset (Fin n)) :
    48 * ((oddTemplate X).card : ℝ) =
      (n : ℝ)^4 - (6 * (n : ℝ) - 8) * (n : ℝ)^2 +
        (6 * (n : ℝ) - 8) * imbalance X ^ 2 - imbalance X ^ 4 := by
  have hsum : (X.card : ℝ) + (Xᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast card_parts X
  simp only [card_oddTemplate, Nat.cast_add, Nat.cast_mul]
  calc
    _ = 8 * ((X.card : ℝ) * (6 * (Xᶜ.card.choose 3 : ℝ)) +
        (6 * (X.card.choose 3 : ℝ)) * (Xᶜ.card : ℝ)) := by ring
    _ = _ := by
      rw [choose_three_real, choose_three_real, ← hsum, imbalance]
      ring

private lemma abs_imbalance_le (X : Finset (Fin n)) : |imbalance X| ≤ (n : ℝ) := by
  have hsum : (X.card : ℝ) + (Xᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast card_parts X
  have hx : 0 ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ (Xᶜ.card : ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by unfold imbalance; linarith, by unfold imbalance; linarith⟩

private lemma exists_balanced_reference (n : ℕ) :
    ∃ Y : Finset (Fin n), imbalance Y = 0 ∨ imbalance Y = -1 := by
  classical
  obtain ⟨Y, _, hCY⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n / 2) (by simp; omega)
  have hYN := card_parts Y
  have hcase : Y.card = Yᶜ.card ∨ Y.card + 1 = Yᶜ.card := by omega
  use Y
  unfold imbalance
  rcases hcase with h0 | h1
  · left
    exact sub_eq_zero.mpr (by exact_mod_cast h0)
  · have h1' : (Y.card : ℝ) + 1 = (Yᶜ.card : ℝ) := by exact_mod_cast h1
    exact Or.inr (by linarith)

private lemma ref_correction_nonneg {Y : Finset (Fin n)} (hn : 2 ≤ n)
    (hY : imbalance Y = 0 ∨ imbalance Y = -1) :
    0 ≤ (6 * (n : ℝ) - 8) * imbalance Y ^ 2 - imbalance Y ^ 4 := by
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  rcases hY with h | h
  · simp [h]
  · norm_num [h]
    linarith

/-- Near-optimality of the template controls the fourth power of the imbalance.
The cubic error here is explicit and holds for every (n \geq 2). -/
theorem imbalance_pow_four_le {δ : ℝ} (hn : 2 ≤ n) (X : Finset (Fin n))
    (hnear : (templateBound n : ℝ) ≤ ((oddTemplate X).card : ℝ) + δ * (n : ℝ)^4) :
    imbalance X ^ 4 ≤ 48 * δ * (n : ℝ)^4 + 6 * (n : ℝ)^3 := by
  obtain ⟨Y, hYimbalance⟩ := exists_balanced_reference n
  have hYcorr := ref_correction_nonneg hn hYimbalance
  have hYS : ((oddTemplate Y).card : ℝ) ≤ (templateBound n : ℝ) := by
    exact_mod_cast template_card_le Y
  have hcomp : ((oddTemplate Y).card : ℝ) ≤ ((oddTemplate X).card : ℝ) + δ * (n : ℝ)^4 :=
    hYS.trans hnear
  have hsq : imbalance X ^ 2 ≤ (n : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_imbalance_le X) 2
  have hXcorr : (6 * (n : ℝ) - 8) * imbalance X ^ 2 ≤ 6 * (n : ℝ)^3 := calc
    _ ≤ (6 * (n : ℝ)) * imbalance X ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (6 * (n : ℝ)) * (n : ℝ)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring
  linarith only [template_card_polynomial X, template_card_polynomial Y, hXcorr, hYcorr, hcomp]

/-- The partition in Claim 4.3 is balanced once the error is chosen
small enough, and (n) is sufficiently large, relative to `α`. -/
theorem balance_of_near_template {δ α : ℝ} (hn : 2 ≤ n)
    (hα : 0 ≤ α) (hα' : α ≤ 2 / 3) (X : Finset (Fin n))
    (hnear : (templateBound n : ℝ) ≤ ((oddTemplate X).card : ℝ) + δ * (n : ℝ)^4)
    (hsmall : 48 * δ * (n : ℝ)^4 + 6 * (n : ℝ)^3 ≤ ((α / 2) * (n : ℝ))^4) :
    |imbalance X| ≤ (α / 2) * (n : ℝ) ∧ n ≤ 3 * X.card ∧ n ≤ 3 * (n - X.card) := by
  have hPow : |imbalance X| ^ 4 ≤ ((α / 2) * (n : ℝ))^4 := by
    rw [show |imbalance X| ^ 4 = imbalance X ^ 4 by
      rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]]
    exact (imbalance_pow_four_le hn X hnear).trans hsmall
  have hAbs : |imbalance X| ≤ (α / 2) * (n : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hPow
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hAbs' : |imbalance X| ≤ (n : ℝ) / 3 := calc
    _ ≤ (α / 2) * (n : ℝ) := hAbs
    _ ≤ ((2 / 3 : ℝ) / 2) * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hn0
      linarith
    _ = _ := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp hAbs'
  have hsumN := card_parts X
  have hsum : (X.card : ℝ) + (Xᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsumN
  unfold imbalance at hlo hhi
  have hx : (n : ℝ) ≤ 3 * (X.card : ℝ) := by linarith
  have hy : (n : ℝ) ≤ 3 * (Xᶜ.card : ℝ) := by linarith
  have hyN : n ≤ 3 * Xᶜ.card := by exact_mod_cast hy
  have hcompl : Xᶜ.card = n - X.card := by omega
  exact ⟨hAbs, by exact_mod_cast hx, hcompl ▸ hyN⟩

/-- Claim 4.3 for a maximizing partition at explicit values of the
stability error and imbalance tolerance. -/
theorem global_balance {R : Hypergraph (Fin n)} {X : Finset (Fin n)} {δ α : ℝ}
    (hX : MaximizesOverlap R X) (hR : templateBound n ≤ R.card)
    (hnear : ∃ Y : Finset (Fin n), (symmDiffCard R (oddTemplate Y) : ℝ) ≤ δ * (n : ℝ)^4)
    (hn : 2 ≤ n) (hα : 0 ≤ α) (hα' : α ≤ 2 / 3)
    (hsmall : 48 * δ * (n : ℝ)^4 + 6 * (n : ℝ)^3 ≤ ((α / 2) * (n : ℝ))^4) :
    ((R \ oddTemplate X).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
      ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
      |imbalance X| ≤ (α / 2) * (n : ℝ) ∧ n ≤ 3 * X.card ∧ n ≤ 3 * (n - X.card) := by
  obtain ⟨hb, hm, hnear'⟩ := errors_of_close_template hX hR hnear
  exact ⟨hb, hm, balance_of_near_template hn hα hα' X hnear' hsmall⟩

/-- A balanced reference template is enough for the density threshold. -/
theorem template_lower_bound (hn : 2 ≤ n) :
    ((n : ℝ)^4 - 6 * (n : ℝ)^3) / 48 ≤ (templateBound n : ℝ) := by
  obtain ⟨Y, hYimbalance⟩ := exists_balanced_reference n
  have hYcorr := ref_correction_nonneg hn hYimbalance
  have hYle : ((oddTemplate Y).card : ℝ) ≤ (templateBound n : ℝ) := by
    exact_mod_cast template_card_le Y
  have hCubic : (6 * (n : ℝ) - 8) * (n : ℝ)^2 ≤ 6 * (n : ℝ)^3 := calc
    _ ≤ (6 * (n : ℝ)) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring
  linarith only [template_card_polynomial Y, hYcorr, hYle, hCubic]

theorem eventually_template_density {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (templateBound n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (3 / ε)
  refine ⟨max 2 N, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 2 N).trans hn
  have hεn := (div_le_iff₀ hε).mp (hN.trans hnR)
  have hδ : 6 * (n : ℝ)^3 ≤ 2 * ε * (n : ℝ)^4 := calc
    _ ≤ (2 * ((n : ℝ) * ε)) * (n : ℝ)^3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  by_cases hεSmall : ε ≤ 1 / 2
  · have hc : (n.choose 4 : ℝ) ≤ (n : ℝ)^4 / 24 := by
      simpa using (Nat.choose_le_pow_div (α := ℝ) 4 n)
    calc
      _ ≤ (1 / 2 - ε) * ((n : ℝ)^4 / 24) :=
        mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hεSmall)
      _ ≤ ((n : ℝ)^4 - 6 * (n : ℝ)^3) / 48 := by linarith only [hδ]
      _ ≤ _ := template_lower_bound ((le_max_left 2 N).trans hn)
  · have hcoeff : (1 / 2 : ℝ) - ε ≤ 0 := sub_nonpos.mpr (lt_of_not_ge hεSmall).le
    calc
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoeff (Nat.cast_nonneg _)
      _ ≤ _ := Nat.cast_nonneg _

theorem eventually_small_balance_error {α δ : ℝ} (hα : 0 < α)
    (hδ : δ ≤ (α / 2)^4 / 96) :
    ∃ N : ℕ, ∀ n ≥ N,
      2 ≤ n ∧ 48 * δ * (n : ℝ)^4 + 6 * (n : ℝ)^3 ≤ ((α / 2) * (n : ℝ))^4 := by
  let q : ℝ := (α / 2)^4
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (12 / q)
  refine ⟨max 2 N, fun n hn => ⟨(le_max_left 2 N).trans hn, ?_⟩⟩
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 2 N).trans hn
  have hqn := (div_le_iff₀ hq).mp (hN.trans hnR)
  change δ ≤ q / 96 at hδ
  calc
    _ ≤ (q / 2) * (n : ℝ)^4 + (q / 2 * (n : ℝ)) * (n : ℝ)^3 :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by unfold q; ring

/-- Convert closeness to a template into balance for a maximum-overlap
partition. The forbidden-configuration condition is supplied by the caller. -/
theorem eventually_global_balance_of_stability
    (P : (n : ℕ) → Hypergraph (Fin n) → Prop)
    {α δ : ℝ}
    (stability : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ R : Hypergraph (Fin n),
      Uniform 4 R → P n R →
      (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (R.card : ℝ) →
      ∃ Y : Finset (Fin n), (symmDiffCard R (oddTemplate Y) : ℝ) ≤ δ * (n : ℝ)^4)
    (hα : 0 < α) (hα' : α ≤ 2 / 3)
    (hδα : δ ≤ (α / 2)^4 / 96) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R : Hypergraph (Fin n),
      Uniform 4 R → P n R → templateBound n ≤ R.card →
      ∃ X : Finset (Fin n), MaximizesOverlap R X ∧
        ((R \ oddTemplate X).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
        ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
        |imbalance X| ≤ (α / 2) * (n : ℝ) ∧ n ≤ 3 * X.card ∧ n ≤ 3 * (n - X.card) := by
  obtain ⟨ε, hε, N₀, hstab⟩ := stability
  obtain ⟨N₁, hdensity⟩ := eventually_template_density hε
  obtain ⟨N₂, hsmall⟩ := eventually_small_balance_error hα hδα
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro n hn R h4 hfree hR
  have hN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hR' : (templateBound n : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR
  obtain ⟨X, hX⟩ := exists_maximizesOverlap R
  exact ⟨X, hX, global_balance hX hR
    (hstab n hN₀ R h4 hfree ((hdensity n hN₁).trans hR'))
    (hsmall n hN₂).1 hα.le hα' (hsmall n hN₂).2⟩

/-- Sufficiently large two-page-free graphs above the template bound
admit a maximizing partition satisfying Claim 4.3. -/
theorem eventually_global_balance (stability : DenseTwoPageStability)
    {k : ℕ} (hk : 1 ≤ k) {α δ : ℝ} (hα : 0 < α) (hα' : α ≤ 2 / 3)
    (hδ : 0 < δ) (hδα : δ ≤ (α / 2)^4 / 96) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R : Hypergraph (Fin n),
      Uniform 4 R → TwoPageFree (cycleLength k) R → templateBound n ≤ R.card →
      ∃ X : Finset (Fin n), MaximizesOverlap R X ∧
        ((R \ oddTemplate X).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
        ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ)^4 ∧
        |imbalance X| ≤ (α / 2) * (n : ℝ) ∧ n ≤ 3 * X.card ∧ n ≤ 3 * (n - X.card) :=
  eventually_global_balance_of_stability (fun _ R => TwoPageFree (cycleLength k) R)
    (stability k hk δ hδ) hα hα' hδα

private theorem choose_three_add (a b : ℕ) :
    (a + b).choose 3 = b.choose 3 + a * b.choose 2 + a.choose 2 * b + a.choose 3 := by
  rw [Nat.add_choose_eq, show Finset.antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
  simp [Nat.add_assoc]

/-- Adding a vertex to either part of a maximizing template gives two
extensions whose new links partition the triples on the old vertices. -/
theorem twice_template_growth_ge (n : ℕ) :
    n.choose 3 ≤ 2 * (templateBound (n + 1) - templateBound n) := by
  obtain ⟨X, hX⟩ := exists_maximizing_template n
  let A := X.map Fin.castSuccEmb
  let B := insert (Fin.last n) A
  have hAn : Fin.last n ∉ A := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last a ha
  have hA : A.card = X.card := Finset.card_map _
  have hB : B.card = X.card + 1 := by
    change (insert (Fin.last n) A).card = _
    rw [Finset.card_insert_of_notMem hAn, hA]
  have hsum := card_parts X
  have hsumA := card_parts A
  have hsumB := card_parts B
  have hAc : Aᶜ.card = Xᶜ.card + 1 := by omega
  have hBc : Bᶜ.card = Xᶜ.card := by omega
  have hchoose := (congrArg (fun j : ℕ => j.choose 3) hsum).symm.trans
    (choose_three_add X.card Xᶜ.card)
  have hlinks : (oddTemplate A).card + (oddTemplate B).card =
      2 * (oddTemplate X).card + n.choose 3 := by
    rw [card_oddTemplate A, card_oddTemplate B, card_oddTemplate X, hA, hB, hAc, hBc,
      hchoose, Nat.choose_succ_succ' _ 2, Nat.choose_succ_succ' _ 2]
    ring
  have h1 := template_card_le A
  have h2 := template_card_le B
  omega

/-- The minimum-degree increment in Lemma 4.2 is at least one half of the
number of possible triples in the link. -/
theorem half_choose_le_template_growth (n : ℕ) :
    ((n - 1).choose 3 : ℝ) / 2 ≤ ((templateBound n - templateBound (n - 1) : ℕ) : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    have hnat := twice_template_growth_ge n
    have hreal : (n.choose 3 : ℝ) ≤
        2 * ((templateBound (n + 1) - templateBound n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.succ_sub_one] using
      (show (n.choose 3 : ℝ) / 2 ≤ ((templateBound (n + 1) - templateBound n : ℕ) : ℝ)
        by linarith)

/-- Erasing the link vertex from an edge containing it preserves the
number of such edges. -/
theorem card_vertexLink_eq_degree {V : Type*} [DecidableEq V]
    (R : Hypergraph V) (v : V) : (vertexLink R v).card = degree R {v} := by
  unfold vertexLink degree
  have hinj : Set.InjOn (fun e : Finset V => e.erase v)
      (↑(R.filter fun e => v ∈ e) : Set (Finset V)) := by
    intro e he f hf heq
    have hev := (Finset.mem_filter.mp he).2
    have hfv := (Finset.mem_filter.mp hf).2
    simpa [Finset.insert_erase hev, Finset.insert_erase hfv] using
      congrArg (insert v) heq
  rw [Finset.card_image_of_injOn hinj]
  simp

/-- The link in Claim 4.4 satisfies the density hypothesis with no loss
from the template increment. -/
theorem vertexLink_density_of_min_degree {R : Hypergraph (Fin n)} {v : Fin n}
    (hmin : templateBound n - templateBound (n - 1) ≤ degree R {v}) :
    ((n - 1).choose 3 : ℝ) / 2 ≤ ((vertexLink R v).card : ℝ) := by
  rw [card_vertexLink_eq_degree]
  exact (half_choose_le_template_growth n).trans (by exact_mod_cast hmin)

end AntiRamsey.BestPartition
