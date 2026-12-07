import AntiRamsey.C6DensityCertificate
import AntiRamsey.Palette
import AntiRamsey.SixPageTransfer

/-! The manuscript's main theorem, including every tight even cycle of
length congruent to two modulo four. -/

namespace AntiRamsey

theorem sixPageDensityControl : SixPageDensityControl :=
  sixPageDensityControl_of_count 3240 (91 * (6 : ℝ)^6) (by positivity)
    (fun _ _ H hH => C6Certificate.card_badSixSets_le_certificate H hH)

/-- Theorem 2.3, obtained from the six-vertex certificate and blowups. -/
theorem chlzzStability : CHLZZStability :=
  chlzzStability_of_six_page_density sixPageDensityControl

/-- The manuscript's Lemma 2.5. -/
theorem denseTwoPageStability : DenseTwoPageStability :=
  denseTwoPageStability_of_six_page_density sixPageDensityControl

/-- Theorem 1.3. The conclusion gives the exact anti-Ramsey number and
characterizes all extremal colorings. -/
theorem antiRamsey_tightEvenCycle (k : ℕ) (hk : 1 ≤ k) : MainTheorem k :=
  main_of_six_page_density sixPageDensityControl k hk

/-- The equality characterization for a palette of any type. -/
theorem antiRamsey_tightEvenCycle_extremal (k : ℕ) (hk : 1 ≤ k)
    {C : Type*} [DecidableEq C] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c : Coloring (Fin n) C,
      (NoRainbowCycle (cycleLength k) c ∧ colorCount 4 c = templateBound n + 3) ↔
        ExtremalColoring n c :=
  main_colorings hk (antiRamsey_tightEvenCycle k hk)

end AntiRamsey
