import AntiRamsey.TaoCounting
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.GCongr

/-! A common choice of error scales for the regularity and counting lemmas. -/

namespace AntiRamsey

open Finset

noncomputable def taoDensity (σ : ℝ) (m : ℕ) : ℝ :=
  min 1 (σ / (2 * (2 : ℝ)^m))

theorem taoDensity_pos {σ : ℝ} (hσ : 0 < σ) (m : ℕ) : 0 < taoDensity σ m := by
  exact lt_min_iff.mpr ⟨zero_lt_one, div_pos hσ (by positivity)⟩

theorem taoDensity_le_one (σ : ℝ) (m : ℕ) : taoDensity σ m ≤ 1 :=
  min_le_left _ _

theorem taoDensity_antitone {σ : ℝ} (hσ : 0 ≤ σ) : Antitone (taoDensity σ) := by
  intro a b hab
  unfold taoDensity
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_left hσ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hab)
    (by norm_num)

theorem taoDensity_atom_budget (σ : ℝ) (m : ℕ) :
    (2 : ℝ)^m * (2 * taoDensity σ m) ≤ σ := by
  have h : taoDensity σ m ≤ σ / (2 * (2 : ℝ)^m) := min_le_right _ _
  have h' := (le_div_iff₀ (show 0 < (2 : ℝ) * 2^m by positivity)).mp h
  calc
    _ = taoDensity σ m * (2 * (2 : ℝ)^m) := by ring
    _ ≤ _ := h'

noncomputable def taoCutScale (σ τ : ℝ) (L m : ℕ) : ℝ :=
  τ * (taoDensity σ m)^L

noncomputable def taoMeanErrorScale (σ τ : ℝ) (L m : ℕ) : ℝ :=
  (taoCutScale σ τ L m)^2 / 4

theorem taoCutScale_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L m : ℕ) :
    0 < taoCutScale σ τ L m := by
  exact mul_pos hτ (pow_pos (taoDensity_pos hσ m) _)

theorem taoMeanErrorScale_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L m : ℕ) :
    0 < taoMeanErrorScale σ τ L m := by
  unfold taoMeanErrorScale
  have h := taoCutScale_pos hσ hτ L m
  positivity

theorem taoCutScale_antitone {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 ≤ τ) (L : ℕ) :
    Antitone (taoCutScale σ τ L) := by
  intro a b hab
  apply mul_le_mul_of_nonneg_left _ hτ
  exact pow_le_pow_left₀ (taoDensity_pos hσ _).le (taoDensity_antitone hσ.le hab) _

theorem taoMeanErrorScale_antitone {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L : ℕ) :
    Antitone (taoMeanErrorScale σ τ L) := by
  intro a b hab
  unfold taoMeanErrorScale
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (taoCutScale_pos hσ hτ L b).le (taoCutScale_antitone hσ hτ.le L hab) 2)
    (by norm_num)

/-- A growth function large enough for both the discrepancy estimate and
the total atomwise energy budget. -/
noncomputable def taoRegularityGrowth (σ τ : ℝ) (L m : ℕ) : ℕ :=
  m + 1 + ⌈1 / taoCutScale σ τ L m + 1 / (taoMeanErrorScale σ τ L m * taoDensity σ m)⌉₊

theorem taoRegularityGrowth_pos (σ τ : ℝ) (L m : ℕ) :
    0 < taoRegularityGrowth σ τ L m := by
  unfold taoRegularityGrowth
  omega

theorem taoRegularityGrowth_gt (σ τ : ℝ) (L m : ℕ) :
    m < taoRegularityGrowth σ τ L m := by
  unfold taoRegularityGrowth
  omega

theorem taoRegularityGrowth_mono {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L : ℕ) :
    Monotone (taoRegularityGrowth σ τ L) := by
  intro a b hab
  unfold taoRegularityGrowth
  refine Nat.add_le_add (Nat.add_le_add_right hab 1) (Nat.ceil_mono (add_le_add ?_ ?_))
  · exact one_div_le_one_div_of_le (taoCutScale_pos hσ hτ L b)
      (taoCutScale_antitone hσ hτ.le L hab)
  · exact one_div_le_one_div_of_le
      (mul_pos (taoMeanErrorScale_pos hσ hτ L b) (taoDensity_pos hσ b))
      (mul_le_mul (taoMeanErrorScale_antitone hσ hτ L hab) (taoDensity_antitone hσ.le hab)
        (taoDensity_pos hσ b).le (taoMeanErrorScale_pos hσ hτ L a).le)

private theorem taoRegularityGrowth_le_ceiling_input (σ τ : ℝ) (L m : ℕ) :
    1 / taoCutScale σ τ L m + 1 / (taoMeanErrorScale σ τ L m * taoDensity σ m) ≤
      (taoRegularityGrowth σ τ L m : ℝ) := by
  unfold taoRegularityGrowth
  exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ _)

private theorem reciprocal_le_of_inverse_le {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : 0 < t) (h : 1 / t ≤ (m : ℝ)) : 1 / (m : ℝ) ≤ t := by
  apply (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
  simpa [mul_comm] using (div_le_iff₀ ht).mp h

theorem taoRegularityGrowth_cut_budget {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L m : ℕ) :
    1 / (taoRegularityGrowth σ τ L m : ℝ) ≤ taoCutScale σ τ L m := by
  apply reciprocal_le_of_inverse_le (taoRegularityGrowth_pos σ τ L m) (taoCutScale_pos hσ hτ L m)
  apply (le_add_of_nonneg_right (div_nonneg zero_le_one _)).trans
    (taoRegularityGrowth_le_ceiling_input σ τ L m)
  exact (mul_pos (taoMeanErrorScale_pos hσ hτ L m) (taoDensity_pos hσ m)).le

theorem taoRegularityGrowth_energy_budget {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L m : ℕ) :
    1 / (taoRegularityGrowth σ τ L m : ℝ)^2 ≤
      taoMeanErrorScale σ τ L m * taoDensity σ m := by
  let G := taoRegularityGrowth σ τ L m
  have hG : (1 : ℝ) ≤ G := by exact_mod_cast (taoRegularityGrowth_pos σ τ L m)
  have hpos : 0 < taoMeanErrorScale σ τ L m * taoDensity σ m :=
    mul_pos (taoMeanErrorScale_pos hσ hτ L m) (taoDensity_pos hσ m)
  have hrec : 1 / (G : ℝ) ≤ taoMeanErrorScale σ τ L m * taoDensity σ m := by
    apply reciprocal_le_of_inverse_le (taoRegularityGrowth_pos σ τ L m) hpos
    exact (le_add_of_nonneg_left (div_nonneg zero_le_one (taoCutScale_pos hσ hτ L m).le)).trans
      (taoRegularityGrowth_le_ceiling_input σ τ L m)
  apply (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < G) _).trans hrec
  simpa [pow_two] using (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ G) hG)

theorem taoRegularityGrowth_deletion_budget {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (L m : ℕ) :
    (2 : ℝ)^m * (taoDensity σ m +
      (1 / (taoRegularityGrowth σ τ L m : ℝ)^2) / taoMeanErrorScale σ τ L m) ≤ σ := by
  have hdiv : (1 / (taoRegularityGrowth σ τ L m : ℝ)^2) / taoMeanErrorScale σ τ L m ≤
      taoDensity σ m := by
    apply (div_le_iff₀ (taoMeanErrorScale_pos hσ hτ L m)).mpr
    rw [mul_comm]
    exact taoRegularityGrowth_energy_budget hσ hτ L m
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv)
    (show 0 ≤ (2 : ℝ)^m by positivity)).trans ?_
  rw [← two_mul]
  exact taoDensity_atom_budget σ m

theorem taoPrediction_floor {ι : Type*} (F : Finset ι) (p : ι → ℝ) {a : ℝ} {L : ℕ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hF : F.card ≤ L) (hp : ∀ f ∈ F, a ≤ p f) :
    a^L ≤ ∏ f ∈ F, p f := by
  calc
    _ ≤ a^F.card := by
      rw [show L = F.card + (L - F.card) by omega, pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ha ha₁) (pow_nonneg ha _)).trans_eq
        (mul_one _)
    _ = ∏ _ ∈ F, a := (prod_const a).symm
    _ ≤ _ := prod_le_prod (fun _ _ => ha) hp

/-- Choose the error allowed at each step of the finite rank induction. -/
noncomputable def taoStepError (R L : ℕ) : ℝ :=
  1 / (4 * (((L + 1) * R + L : ℕ) + 1 : ℝ))

theorem taoStepError_pos (R L : ℕ) : 0 < taoStepError R L := by
  unfold taoStepError
  positivity

theorem taoStepError_budget {R L fuel : ℕ} (h : fuel ≤ (L+1)*R+L) :
    2 * taoStepError R L * (fuel : ℝ) ≤ 1/2 := by
  let M : ℝ := ((L+1)*R+L : ℕ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hfM : (fuel : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast h
  change 2 * (1 / (4*(M+1))) * (fuel : ℝ) ≤ _
  have hden : 0 < 4*(M+1) := by positivity
  calc
    _ = (2 * (fuel : ℝ)) / (4*(M+1)) := by ring
    _ ≤ _ := (div_le_iff₀ hden).mpr (by linarith)

end AntiRamsey
