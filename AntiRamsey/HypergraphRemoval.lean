import AntiRamsey.TaoRemovalProof
import AntiRamsey.TaoCountingComplete
import AntiRamsey.TaoAtomCountingBridge
import AntiRamsey.ErdosSimonovitsSos

/-! The partite and ordinary hypergraph removal lemmas in every uniformity. -/

namespace AntiRamsey

open Finset

set_option maxHeartbeats 1800000 in
/-- The good-atom estimate from the full strong regularity and counting lemmas. -/
theorem partiteGoodAtomTheorem (r : ℕ) : PartiteGoodAtomTheorem r := by
  classical
  intro q F hF σ hσ
  let L := 2^(2^r*q)
  let τ := taoStepError r L
  let growth := taoRegularityGrowth σ τ L
  let M := rankRegularityBound q growth r 1
  let lower := taoDensity σ M
  have hτ : 0 < τ := taoStepError_pos r L
  have hlower : 0 < lower := taoDensity_pos hσ M
  refine ⟨lower^L/2, by positivity, 1, ?_⟩
  intro n hn A
  have hnpos : 0 < n := hn
  letI : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  let top := removalTopPartitions A
  obtain ⟨D⟩ := fullBooleanFaceRegularity q r growth
    (taoRegularityGrowth_gt σ τ L) (taoRegularityGrowth_mono hσ hτ L) n hnpos F hF
    top 1 (by intro e _; simp [top, removalTopPartitions])
  let E := removalEnergyData D
  let T := E.twoBoundaryTests F A
  refine ⟨T, fun e he => removalEnergyData_badAtoms_le hσ hτ hnpos D hF A he, ?_⟩
  intro x hAllowed hGood
  let data := removalGoodAtomData D A hF x
  let B := initialTaoBundle F
  let μ (j : ℕ) := taoDensity σ (D.scales j)
  let ε (j : ℕ) := taoMeanErrorScale σ τ L (D.scales j)
  let δ := taoCutScale σ τ L (D.scales 0)
  have hscales : ∀ j ≤ r, D.scales j ≤ D.scales 0 :=
    D.scales_le_zero (fun s => (taoRegularityGrowth_gt σ τ L s).le)
  have hlen (e : Finset (Fin q)) (he : e ∈ faceClosure F) :
      (D.coarse e).length ≤ D.scales 0 :=
    (D.coarse_bound e he).trans (hscales e.card (initialTaoBundle_face_card_le hF he))
  have hp (e : Finset (Fin q)) (he : e ∈ faceClosure F) :
      μ 0 ≤ data.p e ∧ μ e.card ≤ data.p e := by
    have he' := removalPredictedWeight_floor hF D A x he (hGood e he)
    exact ⟨(taoDensity_antitone hσ.le (hscales e.card
      (initialTaoBundle_face_card_le hF he))).trans he', he'⟩
  have hEnergy (e : Finset (Fin q)) (he : e ∈ faceClosure F) :
      taoMean (fun t => data.fine e t ^ 2 * taoBoundaryIndicator data.atoms e t) ≤
        ε e.card * taoMean (taoBoundaryIndicator data.atoms e) :=
    removalGoodAtomData_energy D A hF x e (hGood e he)
  have hResidual (e : Finset (Fin q)) (he : e ∈ faceClosure F) (hpos : 0 < e.card) :
      TaoResidualBound e (data.residual e) δ := by
    have h := rankedBooleanRegularity_residual D e he hpos (fun i : e => x i.val)
    change TaoResidualBound e (fun t =>
      (packedAtomIndicator D.coarse (D.scales 0) e
        (packBooleanFaceLabel D.coarse (D.scales 0) e (fun i : e => x i.val)) t) -
      faceApproximation D.fine e
        (packedAtomIndicator D.coarse (D.scales 0) e
          (packBooleanFaceLabel D.coarse (D.scales 0) e (fun i : e => x i.val))) t) δ
    rw [packedAtomIndicator_eq _ _ _ (hlen e he)]
    intro C
    exact (h C).trans (taoRegularityGrowth_cut_budget hσ hτ L (D.scales 0))
  have horder : B.order ≤ r := Finset.sup_le fun e he => initialTaoBundle_face_card_le hF he
  have hsize : Fintype.card (Fin q) ≤ 2^(r - B.order)*q := by
    rw [Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hsmall : 2*τ*(((L+1)*r+L : ℕ) : ℝ) ≤ 1/2 := taoStepError_budget le_rfl
  have hrank (j : ℕ) (_ : j ≤ r) :
      0 ≤ μ j ∧ μ j ≤ 1 ∧ 0 ≤ ε j ∧ 4*ε j ≤ (τ*(μ j)^L)^2 := by
    refine ⟨(taoDensity_pos hσ _).le, taoDensity_le_one _ _,
      (taoMeanErrorScale_pos hσ hτ _ _).le, ?_⟩
    apply le_of_eq
    dsimp [μ, ε, taoMeanErrorScale, taoCutScale]
    ring
  have hrel := taoBundle_counting_lemma data B r q horder hsize τ δ (μ 0) μ ε hτ.le hsmall
    ⟨(taoDensity_pos hσ _).le, taoDensity_le_one _ _⟩ (le_refl _) hrank hp hEnergy hResidual
  have hPred : lower^L ≤ taoBundlePrediction data.p B := by
    rw [initialTaoBundle_prediction]
    refine taoPrediction_floor _ _ hlower.le (taoDensity_le_one _ _)
      (initialTaoBundle_card_faces_le_global F r) ?_
    intro e he
    exact (taoDensity_antitone hσ.le D.scales_bound).trans (hp e he).1
  have hMass : taoBundleMass data.atoms B =
      (partiteAtomCount F A T x : ℝ) / (n : ℝ)^q :=
    taoBundleMass_initial_eq_partiteAtomCount_of_boolean_top F A T D.coarse x hAllowed
      (fun e he => D.coarse_top e he)
      (fun e he u v => packBooleanFaceLabel_eq_iff _ _ _
        (hlen e (mem_faceClosure.mpr ⟨e, he, Subset.refl _⟩)) u v)
  have hFinal : lower^L/2 ≤ taoBundleMass data.atoms B := by
    linarith only [(abs_le.mp hrel).1, hPred]
  rw [hMass] at hFinal
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast hnpos) _)).mp hFinal

/-- Partite hypergraph removal, with no restriction on uniformity. -/
theorem partiteHypergraphRemoval (r : ℕ) : PartiteHypergraphRemoval r :=
  partiteHypergraphRemoval_of_good_atoms (partiteGoodAtomTheorem r)

/-- The non-induced hypergraph removal lemma in the form used in Theorem 2.4. -/
theorem hypergraphRemoval (r : ℕ) : HypergraphRemoval r :=
  hypergraphRemoval_of_partite (partiteHypergraphRemoval r)

/-- The Erdős–Simonovits–Sós asymptotic formula used in the introduction. -/
theorem erdosSimonovitsSos : ErdosSimonovitsSos :=
  erdosSimonovitsSos_of_removal (fun r _ => hypergraphRemoval r)

end AntiRamsey
