import AntiRamsey.GlobalStability
import AntiRamsey.InteriorStatements
import AntiRamsey.ExternalLink
import AntiRamsey.LocalExtension
import AntiRamsey.Main
import AntiRamsey.PairDegree
import AntiRamsey.Reachability
import AntiRamsey.Successor
import AntiRamsey.VertexDegree

/-! Choices of the constants and assembly of the minimum-degree argument. -/

namespace AntiRamsey

open Finset

private theorem choose_part_lower {n t p : ℕ} (hn : 24 ≤ n)
    (ht : n ≤ 3 * t) (hp : p ≤ 4) :
    ((n : ℝ) / 6)^p / 24 ≤ (t.choose p : ℝ) := by
  have ht' : (n : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast ht
  have hn' : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (p : ℝ) ≤ 4 := by exact_mod_cast hp
  have hbase : (n : ℝ) / 6 ≤ ((t + 1 - p : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show p ≤ t + 1 by omega), Nat.cast_add, Nat.cast_one]
    linarith
  have hfac : (p.factorial : ℝ) ≤ 24 := by
    have h := Nat.factorial_le hp
    rw [show Nat.factorial 4 = 24 by decide] at h
    exact_mod_cast h
  have hpos : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  calc
    _ ≤ ((t + 1 - p : ℕ) : ℝ)^p / 24 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (by norm_num)
    _ ≤ ((t + 1 - p : ℕ) : ℝ)^p / p.factorial :=
      div_le_div_of_nonneg_left (by positivity) hpos hfac
    _ ≤ _ := Nat.pow_le_choose p t

theorem evenPartClass_card_lower {n : ℕ} {X e : Finset (Fin n)} (hn : 24 ≤ n)
    (hX : n ≤ 3 * X.card) (hY : n ≤ 3 * (n - X.card))
    (he : e.card = 4) (heven : e ∉ oddTemplate X) :
    (n : ℝ)^4 / 1000000 ≤ ((evenPartClass X (partSize X e)).card : ℝ) := by
  let p := partSize X e
  have hp : p ≤ 4 := by
    rw [← he]
    exact card_le_card inter_subset_left
  have hnot : p % 2 ≠ 1 := fun h => heven (mem_oddTemplate_iff.mpr ⟨he, h⟩)
  have hev : p % 2 = 0 := by omega
  have hc : (evenPartClass X p).card = X.card.choose p * Xᶜ.card.choose (4-p) := by
    simpa [evenPartClass, hev] using card_partSize_class X p hp
  have hY' : n ≤ 3 * Xᶜ.card := by
    simpa only [Finset.card_compl, Fintype.card_fin] using hY
  have hprod := mul_le_mul (choose_part_lower hn hX hp)
    (choose_part_lower hn hY' (show 4 - p ≤ 4 by omega))
    (by positivity) (by positivity)
  change (n : ℝ)^4 / 1000000 ≤ ((evenPartClass X p).card : ℝ)
  rw [hc, Nat.cast_mul]
  calc
    _ ≤ (n : ℝ)^4 / 746496 := by
      apply div_le_div_of_nonneg_left (by positivity) <;> norm_num
    _ = ((n : ℝ) / 6)^p / 24 * (((n : ℝ) / 6)^(4-p) / 24) := by
      rw [show ((n : ℝ) / 6)^p / 24 * (((n : ℝ) / 6)^(4-p) / 24) =
        ((n : ℝ) / 6)^(p + (4-p)) / 576 by rw [pow_add]; ring]
      rw [show p + (4-p) = 4 by omega]
      ring
    _ ≤ _ := hprod

private def RepresentativeStability (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ R : Hypergraph (Fin n), Uniform 4 R →
    (TightCycleFree (cycleLength k) R ∧ TwoPageFree (cycleLength k) R) →
    (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (R.card : ℝ) →
    ∃ X : Finset (Fin n), (symmDiffCard R (oddTemplate X) : ℝ) ≤ δ * (n : ℝ)^4

/-- The stability conclusion of CHLZZ Theorem 1.1 for the full tight cycle.
The external result establishes this property for `k ≥ 2`. -/
def TightCycleStability (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ R : Hypergraph (Fin n), Uniform 4 R → TightCycleFree (cycleLength k) R →
    (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (R.card : ℝ) →
    ∃ X : Finset (Fin n), (symmDiffCard R (oddTemplate X) : ℝ) ≤ δ * (n : ℝ)^4

/-- The choice of small constants and large thresholds after the four
quantitative ingredients have been established. -/
private theorem reduced_of_representative_stability (k : ℕ) (hk : 1 ≤ k)
    (hStability : RepresentativeStability k) (hVertex : VertexDegreeStability k)
    (hPair : BadPairDegreeBound k) (hReach : ReachabilityBound k) :
    ReducedUpperBound k := by
  classical
  obtain ⟨K, hK, c₁, hc₁, choose₀⟩ := hReach
  let τ : ℝ := 1 / (10000000 * (K + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hKτ : K * τ ≤ 1 / 10000000 := by
    dsimp [τ]
    rw [mul_one_div]
    apply (div_le_iff₀ (show 0 < 10000000 * (K + 1) by positivity)).2
    nlinarith
  let ρ₁ : ℝ := min c₁ 1 / 2
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁c : ρ₁ < c₁ := by
    calc
      ρ₁ ≤ c₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ < c₁ := by linarith
  have hρ₁one : ρ₁ ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨c₀, hc₀, chooseε⟩ := choose₀ ρ₁ ⟨hρ₁, hρ₁c⟩
  let ρ₀ : ℝ := min c₀ (τ * ρ₁) / 2
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hρ₀c : ρ₀ < c₀ := by
    calc
      ρ₀ ≤ c₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ < c₀ := by linarith
  have hrRatio : ρ₀ / ρ₁ ≤ τ := by
    apply (div_le_iff₀ hρ₁).2
    exact (div_le_div_of_nonneg_right (min_le_right c₀ (τ*ρ₁)) (by norm_num)).trans
      (by nlinarith [mul_pos hτ hρ₁])
  obtain ⟨cε, hcε, reach⟩ := chooseε ρ₀ ⟨hρ₀, hρ₀c⟩
  let ε₁ : ℝ := ρ₁ / 128
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁half : ε₁ ≤ 1 / 2 := by dsimp [ε₁]; linarith
  let ε₂ : ℝ := min (ρ₀ / 64) (ε₁^3 / 2)
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hmass : 2 * ε₂ ≤ ε₁^3 := by
    have := min_le_right (ρ₀ / 64) (ε₁^3 / 2)
    change ε₂ ≤ ε₁^3/2 at this
    linarith
  have hgap : 10 < min (ρ₀/ε₂) (ρ₁/(2*ε₁)) * (1-ε₁) := by
    have ha : 64 ≤ ρ₀ / ε₂ := by
      apply (le_div_iff₀ hε₂).2
      have hh : ε₂ ≤ ρ₀/64 := min_le_left _ _
      linarith
    have hb : 64 ≤ ρ₁ / (2*ε₁) := by
      apply (le_div_iff₀ (show 0 < 2*ε₁ by positivity)).2
      dsimp [ε₁]
      linarith
    have hmin : 64 ≤ min (ρ₀ / ε₂) (ρ₁ / (2*ε₁)) := le_min ha hb
    calc
      (10 : ℝ) < 64 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hmin (by linarith) (by norm_num) (by linarith)
  obtain ⟨εpair, hεpair, Npair, hpair⟩ := hPair ε₂ hε₂
  let ε : ℝ := min cε (min (τ*ρ₀) εpair) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεc : ε < cε := by
    calc
      ε ≤ cε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ < cε := by linarith
  have hεsmall : ε ≤ min (τ*ρ₀) εpair := by
    have hpos : 0 < min (τ * ρ₀) εpair := by positivity
    calc
      ε ≤ min (τ*ρ₀) εpair / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ ≤ _ := by linarith
  have heRatio : ε / ρ₀ ≤ τ := (div_le_iff₀ hρ₀).2 (hεsmall.trans (min_le_left _ _))
  obtain ⟨Nreach, hreach⟩ := reach ε ⟨hε, hεc⟩
  obtain ⟨α, δ, hα, hαsmall, hδ, Nvert, hvert⟩ := hVertex ε hε
  let δ' : ℝ := min δ ((α/2)^4 / 96)
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  obtain ⟨Nbal, hbal⟩ := BestPartition.eventually_global_balance_of_stability
    (fun _ R => TightCycleFree (cycleLength k) R ∧ TwoPageFree (cycleLength k) R)
    (hStability δ' hδ') hα
    (hαsmall.trans (by norm_num)) (min_le_right _ _)
  obtain ⟨Nlarge, hlarge⟩ := exists_nat_ge (max (1/τ) (3/ε₁))
  refine ⟨max 24 (max Npair (max Nreach (max Nvert (max Nbal Nlarge)))), ?_⟩
  intro n hn c R hnr hR hdegree hsize
  have hn24 : 24 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnℝ : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hnlarge : (Nlarge : ℝ) ≤ n := by exact_mod_cast (show Nlarge ≤ n by omega)
  have hrecip : 1 / (n : ℝ) ≤ τ := by
    have hh := (div_le_iff₀ hτ).1 ((le_max_left _ _).trans (hlarge.trans hnlarge))
    exact (div_le_iff₀ hnℝ).2 (by rwa [mul_comm])
  have hlight : (3 : ℝ) ≤ ε₁ * n := by
    have hh := (div_le_iff₀ hε₁).1 ((le_max_right _ _).trans (hlarge.trans hnlarge))
    rwa [mul_comm]
  have hbound : K * (ρ₀/ρ₁ + ε/ρ₀ + 1/(n : ℝ)) ≤ 3 / 10000000 := calc
    _ ≤ K * (3 * τ) := mul_le_mul_of_nonneg_left (by linarith) hK.le
    _ = 3 * (K * τ) := by ring
    _ ≤ _ := by linarith
  have hfree := tightCycleFree_of_injOn hnr hR.2.1
  have htwo := twoPageFree_of_injOn (show 4 ≤ 4*k+2 by omega) hnr hR.2.1
  obtain ⟨X, hmax, _, hmiss, himb, hX, hY⟩ :=
    hbal n (by omega) R hR.1 ⟨hfree, htwo⟩ (by omega)
  have hbalance : |(X.card : ℝ) - ((n : ℝ) - (X.card : ℝ))| ≤ (α/2) * n := by
    have hpart : (Xᶜ.card : ℝ) = (n : ℝ) - X.card := by
      have hh : X.card + Xᶜ.card = n := by simp
      have hh' : (X.card : ℝ) + (Xᶜ.card : ℝ) = n := by exact_mod_cast hh
      linarith
    simpa only [BestPartition.imbalance, hpart] using himb
  have hmiss' : ((oddTemplate X \ R).card : ℝ) ≤ δ * (n : ℝ)^4 :=
    hmiss.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hvertex := hvert n (by omega) R X hR.1 hfree htwo hmax hdegree hbalance hmiss'
  have hver (v : Fin n) : (degree (oddTemplate X \ R) {v} : ℝ) ≤ ε * (n : ℝ)^3 :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hvertex v)
  have hvreach : MissingVertexBounds X R ε := ⟨hX, hY, hver⟩
  have hvpair : MissingVertexBounds X R εpair := ⟨hX, hY, fun v =>
    (hver v).trans (mul_le_mul_of_nonneg_right (hεsmall.trans (min_le_right _ _)) (by positivity))⟩
  have hpd := hpair n (by omega) R X hR.1 hfree htwo hvpair
  have hexc (e : Finset (Fin n)) (he : e.card = 4) (heven : e ∉ oddTemplate X)
      (hg : Finish.DegreeGood (oddTemplate X \ R) (ρ₀ * (n : ℝ)^2) (ρ₁ * n) e) :
      ((exceptions c (evenPartClass X (partSize X e)) (c e)).card : ℝ) ≤
      (3 / 10000000 : ℝ) * (n : ℝ)^4 :=
    (hreach n (by omega) c R X hnr hR hvreach e he heven hg).trans
      (mul_le_mul_of_nonneg_right hbound (by positivity))
  have hmono : Finish.GoodClassMonochromatic c X
      (Finish.DegreeGood (oddTemplate X \ R) (ρ₀ * (n : ℝ)^2) (ρ₁ * n)) := by
    intro e f he hf heven hfven hge hgf hi
    apply sameColor_of_few_exceptions c (evenPartClass X (partSize X e))
    have hA := hexc e he heven hge
    have hB := hexc f hf hfven hgf
    rw [← hi] at hB
    have hS := evenPartClass_card_lower hn24 hX hY he heven
    have hn4 : 0 < (n : ℝ)^4 := by positivity
    exact_mod_cast (show
      ((exceptions c (evenPartClass X (partSize X e)) (c e)).card : ℝ) +
        ((exceptions c (evenPartClass X (partSize X e)) (c f)).card : ℝ) <
          ((evenPartClass X (partSize X e)).card : ℝ) by linarith)
  obtain ⟨hup, hext⟩ := Finish.upper_and_extremal_of_hierarchy hnpos hR hmono
    hpd hρ₀.le hρ₁.le hε₁.le (by linarith) hlight hmass hgap
  have hr := card_of_represents hR
  have heq : R.card = templateBound n + 3 := by omega
  exact ⟨heq, hext (hr.symm.trans heq)⟩

theorem reduced_of_quantitative_estimates (k : ℕ) (hk : 1 ≤ k)
    (hStability : DenseTwoPageStability) (hVertex : VertexDegreeStability k)
    (hPair : BadPairDegreeBound k) (hReach : ReachabilityBound k) : ReducedUpperBound k := by
  apply reduced_of_representative_stability k hk _ hVertex hPair hReach
  intro δ hδ
  obtain ⟨ε, hε, N, hN⟩ := hStability k hk δ hδ
  exact ⟨ε, hε, N, fun n hn R hR hfree hd => hN n hn R hR hfree.2 hd⟩

theorem main_of_quantitative_estimates (k : ℕ) (hk : 1 ≤ k)
    (hStability : CHLZZStability) (hRemoval : HypergraphRemoval 4)
    (hVertex : VertexDegreeStability k) (hPair : BadPairDegreeBound k)
    (hReach : ReachabilityBound k) : MainTheorem k :=
  main_of_reduced k hk (reduced_of_quantitative_estimates k hk
    (denseTwoPageStability_of_removal hStability hRemoval) hVertex hPair hReach)

/-- Apply the vertex-degree stability and replacement-iteration proofs to
discharge their corresponding local estimates. -/
theorem main_of_stability_and_replacement (k : ℕ) (hk : 1 ≤ k)
    (hStability : CHLZZStability) (hRemoval : HypergraphRemoval 4)
    (hLink : CHLZZLinkStability) (hPair : BadPairDegreeBound k)
    (hSuccessor : SuccessorBound k) : MainTheorem k :=
  main_of_quantitative_estimates k hk hStability hRemoval
    (vertexDegreeStability_of_link_inputs chlzzLocalExtension hLink hk) hPair
    (reachability_of_successor k hSuccessor)

/-- When full-cycle stability is available, representative graphs satisfy
it directly. This branch also applies to all `k ≥ 2` covered by CHLZZ Theorem 1.1. -/
theorem main_of_tightCycle_stability (k : ℕ) (hk : 1 ≤ k)
    (hStability : TightCycleStability k) (hLink : CHLZZLinkStability)
    (hPair : BadPairDegreeBound k) (hSuccessor : SuccessorBound k) : MainTheorem k := by
  apply main_of_reduced k hk
  apply reduced_of_representative_stability k hk _
    (vertexDegreeStability_of_link_inputs chlzzLocalExtension hLink hk) hPair
    (reachability_of_successor k hSuccessor)
  intro δ hδ
  obtain ⟨ε, hε, N, hN⟩ := hStability δ hδ
  exact ⟨ε, hε, N, fun n hn R hR hfree hd => hN n hn R hR hfree.1 hd⟩

/-- The manuscript's main theorem from its global stability and removal
inputs. The local link theorem is proved in the library. -/
theorem main_of_external_inputs (k : ℕ) (hk : 1 ≤ k)
    (hStability : CHLZZStability) (hRemoval : HypergraphRemoval 4) : MainTheorem k :=
  main_of_stability_and_replacement k hk hStability hRemoval
    chlzzLinkStability (PairDegree.badPairDegreeBound k hk) (successor_bound k hk)

/-- The full-cycle stability branch needs only the full tight-cycle
stability conclusion. -/
theorem main_of_full_cycle_external_inputs (k : ℕ) (hk : 1 ≤ k)
    (hStability : TightCycleStability k) : MainTheorem k :=
  main_of_tightCycle_stability k hk hStability chlzzLinkStability
    (PairDegree.badPairDegreeBound k hk) (successor_bound k hk)

end AntiRamsey
