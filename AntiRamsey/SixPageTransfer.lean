import AntiRamsey.Assemble
import AntiRamsey.DenseGrid
import AntiRamsey.ExternalLink
import AntiRamsey.PairDegree
import AntiRamsey.PageRotation
import AntiRamsey.SixVertexStability
import AntiRamsey.Successor

/-! Reduce all cycle lengths in the main theorem to a six-vertex estimate. -/

namespace AntiRamsey

/-- The robust six-vertex estimate allows a small density of six-page
copies and concludes that almost all six-vertex restrictions have parity. -/
def SixPageDensityControl : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε ζ : ℝ, 0 < ε ∧ 0 < ζ ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ H : Hypergraph (Fin n), Uniform 4 H →
      (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (H.card : ℝ) →
      (copyCount (tightCycleMinus 6 0) H : ℝ) ≤ ζ * (n : ℝ)^6 →
      ((badSixSets H).card : ℝ) ≤ η * (n : ℝ)^6

/-- Representatives of every relevant length fall under the robust
six-vertex estimate by the two-page blowup obstruction. -/
theorem denseTwoPageStability_of_six_page_density (hSix : SixPageDensityControl) :
    DenseTwoPageStability := by
  intro k hk δ hδ
  obtain ⟨N₁,hN₁⟩ := eventually_close_of_badSix_count hδ
  obtain ⟨ε, ζ, hε, hζ, N₂, hN₂⟩ := hSix (δ / (2 * 384 * 65536)) (by positivity)
  obtain ⟨N₃,hN₃⟩ := eventually_few_six_pages_of_twoPageFree k hk ζ hζ
  refine ⟨ε, hε, max N₁ (max N₂ N₃), ?_⟩
  intro n hn H hH hPage hdense
  exact hN₁ n (by omega) H hH (hN₂ n (by omega) H hH hdense
    (hN₃ n (by omega) H hPage))

/-- The robust certificate also gives the deleted-cycle stability theorem
quoted in the manuscript, for every omitted position. -/
theorem chlzzStability_of_six_page_density (hSix : SixPageDensityControl) : CHLZZStability := by
  intro k hk i δ hδ
  obtain ⟨ε,hε,N,hN⟩ := denseTwoPageStability_of_six_page_density hSix k hk δ hδ
  exact ⟨ε,hε,N,fun n hn H hH hFree hsize => hN n hn H hH
    (PageRotation.twoPageFree_of_free_tightCycleMinus hFree) hsize⟩

/-- The full numerical result and extremal characterization follow from
one robust estimate on the six-vertex page. -/
theorem main_of_six_page_density (hSix : SixPageDensityControl)
    (k : ℕ) (hk : 1 ≤ k) : MainTheorem k :=
  main_of_reduced k hk (reduced_of_quantitative_estimates k hk
    (denseTwoPageStability_of_six_page_density hSix)
    (vertexDegreeStability_of_link_inputs chlzzLocalExtension chlzzLinkStability hk)
    (PairDegree.badPairDegreeBound k hk)
    (reachability_of_successor k (successor_bound k hk)))


private theorem choose_four_asymptotic_lower (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ)^4 / 24 - (n : ℝ)^3 / 2 ≤ (n.choose 4 : ℝ) := by
  let x : ℝ := ((n + 1 - 4 : ℕ) : ℝ)
  have hx : x + 3 = (n : ℝ) := by
    dsimp [x]
    exact_mod_cast (show (n + 1 - 4 : ℕ) + 3 = n by omega)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxl : x ≤ (n : ℝ) := by linarith
  have hbound : (n : ℝ)^4 - x^4 ≤ 12 * (n : ℝ)^3 := calc
    _ = ((n : ℝ) - x) * ((n : ℝ)^3 + (n : ℝ)^2*x + (n : ℝ)*x^2 + x^3) := by ring
    _ ≤ ((n : ℝ) - x) * ((n : ℝ)^3 + (n : ℝ)^2*n + (n : ℝ)*n^2 + n^3) := by
      gcongr
      exact sub_nonneg.mpr hxl
    _ = _ := by rw [show (n : ℝ) - x = 3 by linarith]; ring
  have h := Nat.pow_le_choose (α := ℝ) 4 n
  norm_num [show Nat.factorial 4 = 24 by decide] at h
  change x^4 / 24 ≤ (n.choose 4 : ℝ) at h
  linarith

/-- The polynomial estimate used by the finite certificate gives the
threshold version of the robust density statement. -/
theorem sixPageDensityControl_of_count (A B : ℝ) (hB : 0 ≤ B)
    (count : ∀ n ≥ 6, ∀ H : Hypergraph (Fin n), Uniform 4 H →
      ((badSixSets H).card : ℝ) ≤ (45/2) * (n : ℝ)^6 - 1080 * (H.card : ℝ) * (n : ℝ)^2 +
        A * (n : ℝ)^5 + B * (copyCount (tightCycleMinus 6 0) H : ℝ)) :
    SixPageDensityControl := by
  intro η hη
  let ε := min (η / 135) (1/4)
  let ζ := η / (3*(B+1))
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hεB : 45 * ε ≤ η/3 := by
    have h := min_le_left (η/135) (1/4)
    change ε ≤ η/135 at h
    linarith
  have hεS : ε ≤ 1/4 := min_le_right _ _
  have hζB : B * ζ ≤ η/3 := by
    have hh : (3*(B+1)) * ζ = η := by
      dsimp [ζ]
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    nlinarith [hζ.le]
  obtain ⟨N,hN⟩ := exists_nat_ge (3*(A+270)/η)
  refine ⟨ε, ζ, hε, hζ, max N 6, ?_⟩
  intro n hn H hH hsize hfew
  have hn₆ : 6 ≤ n := by omega
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hAη : A + 270 ≤ η/3 * n := by
    have h := (div_le_iff₀ hη).mp (hN.trans hnN)
    linarith
  have hedge : ((1/2 - ε)/24) * (n : ℝ)^4 - (n : ℝ)^3/4 ≤ (H.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (choose_four_asymptotic_lower n (by omega))
      (show 0 ≤ 1/2 - ε by linarith)
    have he : 0 ≤ ε * (n : ℝ)^3 := by positivity
    nlinarith only [hh, hsize, he]
  have hmain := mul_le_mul_of_nonneg_right hedge
    (show 0 ≤ 1080 * (n : ℝ)^2 by positivity)
  have hcopy := mul_le_mul_of_nonneg_left hfew hB
  have h₁ := mul_le_mul_of_nonneg_right hεB (show 0 ≤ (n : ℝ)^6 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hAη (show 0 ≤ (n : ℝ)^5 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hζB (show 0 ≤ (n : ℝ)^6 by positivity)
  linarith only [count n hn₆ H hH, hmain, hcopy, h₁, h₂, h₃]

end AntiRamsey
