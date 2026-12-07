import AntiRamsey.TaoRegularity
import AntiRamsey.TaoScales

/-! Instantiate Tao's face tests with the Boolean partitions from strong regularity. -/

namespace AntiRamsey

open Finset

variable {q n r : ℕ} {F : Hypergraph (Fin q)} {P : BooleanFacePartitions q n}

/-- The top partition records whether the face is an allowed edge. -/
noncomputable def removalTopPartitions (A : PartiteEdges q n) : BooleanFacePartitions q n :=
  fun e => [fun t => decide (t ∈ A e)]

private theorem faceClosure_down (he : e ∈ faceClosure F) {f : Finset (Fin q)}
    (hf : f ⊆ e) : f ∈ faceClosure F := by
  obtain ⟨a, ha, hea⟩ := mem_faceClosure.mp he
  exact mem_faceClosure.mpr ⟨a, ha, hf.trans hea⟩

private theorem faceClosure_rank_le (hF : Uniform r F) {e : Finset (Fin q)}
    (he : e ∈ faceClosure F) : e.card ≤ r := by
  obtain ⟨a, ha, sub⟩ := mem_faceClosure.mp he
  exact (card_le_card sub).trans_eq (hF a ha)

noncomputable def packedAtomIndicator (P : BooleanFacePartitions q n) (M : ℕ)
    (e : Finset (Fin q)) (a : Fin (2^M)) (t : e → Fin n) : ℝ :=
  if packBooleanFaceLabel P M e t = a then 1 else 0

theorem packedAtomIndicator_eq (P : BooleanFacePartitions q n) (M : ℕ)
    (e : Finset (Fin q)) (hM : (P e).length ≤ M) (u : e → Fin n) :
    packedAtomIndicator P M e (packBooleanFaceLabel P M e u) =
      faceAtomIndicator P e (faceLabel P e u) := by
  funext t
  simp only [packedAtomIndicator, faceAtomIndicator, packBooleanFaceLabel_eq_iff P M e hM]

private theorem emptyFaceTuple_eq (s t : (∅ : Finset (Fin q)) → Fin n) : s = t := by
  funext v
  exact (notMem_empty v.val v.property).elim

private theorem faceApproximation_empty (Q : BooleanFacePartitions q n)
    (a : ((∅ : Finset (Fin q)) → Fin n) → ℝ) (t : (∅ : Finset (Fin q)) → Fin n) :
    faceApproximation Q ∅ a t = a t := by
  have hcell : (univ.filter (fun y => faceBoundaryKey Q ∅ y = faceBoundaryKey Q ∅ t)) = {t} := by
    ext y
    rw [emptyFaceTuple_eq y t]
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
  simp only [faceApproximation, finiteFiberMean, hcell, sum_singleton, card_singleton,
    Nat.cast_one, div_one]

private theorem faceApproximation_bounds (Q : BooleanFacePartitions q n)
    (e : Finset (Fin q)) (a : (e → Fin n) → ℝ) (t : e → Fin n)
    (ha : ∀ y, 0 ≤ a y ∧ a y ≤ 1) :
    0 ≤ faceApproximation Q e a t ∧ faceApproximation Q e a t ≤ 1 := by
  let S := univ.filter (fun y => faceBoundaryKey Q e y = faceBoundaryKey Q e t)
  have ht : t ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨t, ht⟩
  change 0 ≤ (∑ y ∈ S, a y) / (S.card : ℝ) ∧ (∑ y ∈ S, a y) / (S.card : ℝ) ≤ 1
  refine ⟨div_nonneg (sum_nonneg fun y _ => (ha y).1) hcard.le,
    (div_le_iff₀ hcard).mpr ?_⟩
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum fun y _ => (ha y).2
    _ = _ := by simp

/-- Select the fine and coarse errors using actual labels of tuples on each
face. The uniform bound on partition sizes determines the deletion budget. -/
noncomputable def removalEnergyData (D : RankedBooleanRegularity r F P
    (taoRegularityGrowth σ τ L) m) : PartiteEnergyAtoms q n where
  labels := 2^(D.scales 0)
  classify := packBooleanFaceLabel D.coarse (D.scales 0)
  activeLabels := packedFaceLabels D.coarse (D.scales 0)
  minDensity := fun e => taoDensity σ (D.scales e.card)
  maxMeanError := fun e => taoMeanErrorScale σ τ L (D.scales e.card)
  energyBound := fun e => (1 / (taoRegularityGrowth σ τ L (D.scales e.card) : ℝ))^2
  sqError := fun e a t =>
    let u := packedAtomIndicator D.coarse (D.scales 0) e a
    (faceApproximation D.fine e u t - faceApproximation D.coarse e u t)^2

private theorem removalEnergyData_sqError_le {σ τ : ℝ} {L m : ℕ} (hn : 0 < n)
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (hF : Uniform r F) {e : Finset (Fin q)} (he : e ∈ faceClosure F)
    {z : Fin (2^(D.scales 0))} (hz : z ∈ (removalEnergyData D).activeLabels e) :
    ∑ t : e → Fin n, (removalEnergyData D).sqError e z t ≤
      (removalEnergyData D).energyBound e * (n : ℝ)^e.card := by
  classical
  by_cases hempty : e = ∅
  · subst e
    simp only [removalEnergyData, faceApproximation_empty, sub_self, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero]
    positivity
  · obtain ⟨u, rfl⟩ := mem_packedFaceLabels.mp hz
    have hsize := (D.coarse_bound e he).trans (D.scales_le_zero
      (fun s => (taoRegularityGrowth_gt σ τ L s).le) e.card (faceClosure_rank_le hF he))
    have h := D.gap e he (card_pos.mpr (nonempty_iff_ne_empty.mpr hempty))
      (faceLabel D.coarse e u) (faceLabel_mem_space _ _ _)
    have hnum := (div_le_iff₀ (show 0 <
      (((univ : Finset (e → Fin n)).card : ℕ) : ℝ) from by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
      exact pow_pos (by exact_mod_cast hn) _)).mp h
    simpa only [removalEnergyData, packedAtomIndicator_eq _ _ _ hsize,
      card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow] using hnum

/-- The strong regularity output satisfies every deletion estimate. -/
theorem removalEnergyData_badAtoms_le {σ τ : ℝ} {L m : ℕ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hn : 0 < n)
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (hF : Uniform r F) (A : PartiteEdges q n) {e : Finset (Fin q)} (he : e ∈ faceClosure F) :
    ((badPartiteFaceTuples F A ((removalEnergyData D).twoBoundaryTests F A) e).card : ℝ) ≤
      σ * (n : ℝ)^e.card := by
  let E := removalEnergyData D
  have hρ : 0 < E.minDensity e := taoDensity_pos hσ _
  have hε : 0 < E.maxMeanError e := taoMeanErrorScale_pos hσ hτ _ _
  have hlocal := badPartiteFaceTuples_le_of_two_boundary_energy F A E e hρ.le hε
    (fun t => packBooleanFaceLabel_mem _ _ _ _) (fun a _ t => sq_nonneg _)
    (fun a ha => removalEnergyData_sqError_le hn D hF he ha)
  have hcard : ((E.activeLabels e).card : ℝ) ≤ (2 : ℝ)^(D.scales e.card) := by
    have hnat : (E.activeLabels e).card ≤ 2^(D.scales e.card) :=
      (packedFaceLabels_card_le _ _ _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (D.coarse_bound e he))
    exact_mod_cast hnat
  have hsum : 0 ≤ E.minDensity e + E.energyBound e / E.maxMeanError e :=
    add_nonneg hρ.le (div_nonneg (sq_nonneg _) hε.le)
  have hbudget : (2 : ℝ)^(D.scales e.card) *
      (E.minDensity e + E.energyBound e / E.maxMeanError e) ≤ σ := by
    dsimp only [E, removalEnergyData]
    rw [div_pow, one_pow]
    exact taoRegularityGrowth_deletion_budget hσ hτ L (D.scales e.card)
  exact hlocal.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hcard hsum).trans hbudget) (by positivity))

/-- The joint atom selected by a full assignment. -/
noncomputable def selectedRemovalAtoms (P : BooleanFacePartitions q n) (M : ℕ)
    (x : Fin q → Fin n) : PartiteEdges q n :=
  fun e => univ.filter fun t =>
    packBooleanFaceLabel P M e t = packBooleanFaceLabel P M e (fun i : e => x i.val)

private theorem selectedRemovalAtoms_empty (P : BooleanFacePartitions q n) (M : ℕ)
    (x : Fin q → Fin n) (t : (∅ : Finset (Fin q)) → Fin n) :
    t ∈ selectedRemovalAtoms P M x ∅ := by
  exact mem_filter.mpr ⟨mem_univ _, congrArg (packBooleanFaceLabel P M ∅)
    (emptyFaceTuple_eq t (fun i : (∅ : Finset (Fin q)) => x i.val))⟩

private theorem faceSubset_of_codimOne {e f : Finset (Fin q)} (hf : f ∈ codimOneFaces e) :
    f ⊆ e := by
  rw [codimOneFaces_eq_codimensionOneFaces] at hf
  exact mem_powerset.mp (mem_filter.mp hf).1

private theorem packed_boundary_label_iff {σ τ : ℝ} {L m : ℕ} (hF : Uniform r F)
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (A : PartiteEdges q n) {e : Finset (Fin q)} (he : e ∈ faceClosure F)
    (f : Finset (Fin q)) (hf : f ∈ codimOneFaces e) (u v : f → Fin n) :
    ((removalEnergyData D).tests F A).classify f u =
        ((removalEnergyData D).tests F A).classify f v ↔
      faceLabel D.coarse f u = faceLabel D.coarse f v := by
  have hfc := faceClosure_down he (faceSubset_of_codimOne hf)
  have hlen := (D.coarse_bound f hfc).trans (D.scales_le_zero
    (fun s => (taoRegularityGrowth_gt σ τ L s).le) _ (faceClosure_rank_le hF hfc))
  exact packBooleanFaceLabel_eq_iff _ _ _ hlen _ _

noncomputable def removalPredictedWeight (P : BooleanFacePartitions q n) (M : ℕ)
    (x : Fin q → Fin n) (e : Finset (Fin q)) : ℝ :=
  let xe : e → Fin n := fun i => x i.val
  faceApproximation P e (packedAtomIndicator P M e (packBooleanFaceLabel P M e xe)) xe

private theorem removalPredictedWeight_bounds (P : BooleanFacePartitions q n) (M : ℕ)
    (x : Fin q → Fin n) (e : Finset (Fin q)) :
    0 ≤ removalPredictedWeight P M x e ∧ removalPredictedWeight P M x e ≤ 1 := by
  apply faceApproximation_bounds
  intro y
  unfold packedAtomIndicator
  split_ifs <;> norm_num

private theorem removalPredictedWeight_empty (P : BooleanFacePartitions q n) (M : ℕ)
    (x : Fin q → Fin n) : removalPredictedWeight P M x ∅ = 1 := by
  simp only [removalPredictedWeight, faceApproximation_empty, packedAtomIndicator, if_true]

set_option maxHeartbeats 1800000 in
/-- Passing the density test gives the lower bound on the coarse conditional mean. -/
theorem removalPredictedWeight_floor {σ τ : ℝ} {L m : ℕ} (hF : Uniform r F)
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (A : PartiteEdges q n) (x : Fin q → Fin n) {e : Finset (Fin q)} (he : e ∈ faceClosure F)
    (hg : partiteFaceGood ((removalEnergyData D).twoBoundaryTests F A) e
      (fun i : e => x i.val)) :
    taoDensity σ (D.scales e.card) ≤ removalPredictedWeight D.coarse (D.scales 0) x e := by
  classical
  let E := removalEnergyData D
  let xe : e → Fin n := fun i => x i.val
  let key (t : e → Fin n) := codimensionOneLabels (partiteFaceSignature (E.tests F A) e t)
  let fiber : Finset (e → Fin n) := univ.filter fun t => key t = key xe
  let a := packedAtomIndicator D.coarse (D.scales 0) e (E.classify e xe)
  have hkey :
      finiteFiberMean univ key a (key xe) = removalPredictedWeight D.coarse (D.scales 0) x e :=
    codimensionOneLabels_mean_eq_faceApproximation (E.tests F A) _ e
      (packed_boundary_label_iff hF D A he) a xe
  have hcard : 0 < (fiber.card : ℝ) := by
    have hpos : 0 < fiber.card := card_pos.mpr ⟨xe, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast hpos
  have hd : E.minDensity e * (fiber.card : ℝ) ≤
      ((candidatesOnFace F A e).filter fun t =>
        E.classify e t = E.classify e xe ∧ key t = key xe).card := hg.1
  rw [← hkey]
  change _ ≤ (∑ t ∈ fiber, a t) / (fiber.card : ℝ)
  apply (le_div_iff₀ hcard).mpr
  refine hd.trans ?_
  have hsub : ((candidatesOnFace F A e).filter fun t =>
      E.classify e t = E.classify e xe ∧ key t = key xe) ⊆
        fiber.filter fun t => E.classify e t = E.classify e xe := by
    intro t ht
    obtain ⟨_, ha, hk⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hk⟩, ha⟩
  calc
    _ ≤ ((fiber.filter fun t => E.classify e t = E.classify e xe).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ = _ := by
      change (((fiber.filter fun t => E.classify e t = E.classify e xe).card : ℕ) : ℝ) =
        ∑ t ∈ fiber, if E.classify e t = E.classify e xe then (1 : ℝ) else 0
      rw [← sum_filter]
      simp

private noncomputable def removalProperCell (P : BooleanFacePartitions q n) (M : ℕ)
    (e : Finset (Fin q)) (t : e → Fin n) : Finset (e → Fin n) := by
  classical
  exact univ.filter fun u => ∀ f : ↥(e.powerset.erase e),
    packBooleanFaceLabel P M f.val (restrictFaceTuple (mem_powerset.mp (mem_erase.mp f.property).2) u) =
      packBooleanFaceLabel P M f.val (restrictFaceTuple (mem_powerset.mp (mem_erase.mp f.property).2) t)

private theorem removalProperCell_eq (D : PartiteAtomTests q n) (P : BooleanFacePartitions q n)
    (M : ℕ) (hc : ∀ (f : Finset (Fin q)) (u v : f → Fin n),
      D.classify f u = D.classify f v ↔
        packBooleanFaceLabel P M f u = packBooleanFaceLabel P M f v)
    (e : Finset (Fin q)) (xe : e → Fin n) :
    removalProperCell P M e xe = univ.filter fun t =>
      boundaryLabels (partiteFaceSignature D e t) = boundaryLabels (partiteFaceSignature D e xe) := by
  classical
  ext t
  simp only [removalProperCell, mem_filter, mem_univ, true_and, funext_iff, boundaryLabels,
    partiteFaceSignature, hc]

set_option maxHeartbeats 1600000 in
private theorem removalProperCell_energy {σ τ : ℝ} {L m : ℕ}
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (A : PartiteEdges q n) (x : Fin q → Fin n) (e : Finset (Fin q))
    (hg : partiteFaceGood ((removalEnergyData D).twoBoundaryTests F A) e
      (fun i : e => x i.val)) :
    let xe : e → Fin n := fun i => x i.val
    let E := removalEnergyData D
    let S := removalProperCell D.coarse (D.scales 0) e xe
    (∑ t ∈ S, E.sqError e (E.classify e xe) t) ≤ E.maxMeanError e * (S.card : ℝ) := by
  classical
  let xe : e → Fin n := fun i => x i.val
  let E := removalEnergyData D
  let key (t : e → Fin n) := boundaryLabels (partiteFaceSignature (E.tests F A) e t)
  have he : (∑ t ∈ univ.filter (fun t => key t = key xe), E.sqError e (E.classify e xe) t) ≤
      E.maxMeanError e * ((univ.filter fun t => key t = key xe).card : ℝ) := hg.2
  have hcell : removalProperCell D.coarse (D.scales 0) e xe =
      univ.filter (fun t => key t = key xe) :=
    removalProperCell_eq (E.tests F A) D.coarse (D.scales 0) (fun _ _ _ => Iff.rfl) e xe
  rw [← hcell] at he
  exact he

private theorem selectedAtomIndicator_eq (Q : BooleanFacePartitions q n) (M : ℕ)
    (x : Fin q → Fin n) (e : Finset (Fin q)) (t : e → Fin n) :
    taoAtomIndicator (selectedRemovalAtoms Q M x) e t =
      packedAtomIndicator Q M e (packBooleanFaceLabel Q M e (fun i : e => x i.val)) t := by
  unfold taoAtomIndicator packedAtomIndicator
  simp only [selectedRemovalAtoms, mem_filter, mem_univ, true_and]

private theorem selectedBoundaryIndicator_eq (Q : BooleanFacePartitions q n) (M : ℕ)
    (x : Fin q → Fin n) (e : Finset (Fin q)) (t : e → Fin n) :
    taoBoundaryIndicator (selectedRemovalAtoms Q M x) e t =
      if t ∈ removalProperCell Q M e (fun i : e => x i.val) then 1 else 0 := by
  classical
  have hmem : t ∈ removalProperCell Q M e (fun i : e => x i.val) ↔
      ∀ f : ↥(e.powerset.erase e),
        taoRestrict (mem_powerset.mp (mem_erase.mp f.property).2) t ∈
          selectedRemovalAtoms Q M x f.val := by
    simp only [removalProperCell, selectedRemovalAtoms, mem_filter, mem_univ, true_and]
    rfl
  unfold taoBoundaryIndicator
  by_cases ht : t ∈ removalProperCell Q M e (fun i : e => x i.val)
  · rw [if_pos ht]
    exact prod_eq_one fun f _ => if_pos (hmem.mp ht f)
  · rw [if_neg ht]
    obtain ⟨f, hf⟩ := not_forall.mp (fun h => ht (hmem.mpr h))
    exact prod_eq_zero (mem_univ f) (if_neg hf)

private theorem selectedRegion_approximation_eq {σ τ : ℝ} {L m : ℕ}
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (A : PartiteEdges q n) (hF : Uniform r F) (x : Fin q → Fin n) (e : Finset (Fin q))
    (he : e ∈ faceClosure F) (t : e → Fin n)
    (ht : t ∈ removalProperCell D.coarse (D.scales 0) e (fun i : e => x i.val)) :
    let a := packedAtomIndicator D.coarse (D.scales 0) e
      (packBooleanFaceLabel D.coarse (D.scales 0) e (fun i : e => x i.val))
    faceApproximation D.coarse e a t = removalPredictedWeight D.coarse (D.scales 0) x e := by
  classical
  let E := removalEnergyData D
  let T := E.tests F A
  let xe : e → Fin n := fun i => x i.val
  have hp : boundaryLabels (partiteFaceSignature T e t) =
      boundaryLabels (partiteFaceSignature T e xe) := by
    rw [removalProperCell_eq T D.coarse (D.scales 0) (fun _ _ _ => Iff.rfl)] at ht
    exact (mem_filter.mp ht).2
  have hc : codimensionOneLabels (partiteFaceSignature T e t) =
      codimensionOneLabels (partiteFaceSignature T e xe) := by
    funext f
    have hf := mem_filter.mp f.property
    have hne : f.val ≠ e := by
      intro h
      have := hf.2
      rw [h] at this
      omega
    exact congrFun hp ⟨f.val, mem_erase.mpr ⟨hne, hf.1⟩⟩
  have hb : faceBoundaryKey D.coarse e t = faceBoundaryKey D.coarse e xe :=
    (codimensionOneLabels_signature_eq_iff T _ e (packed_boundary_label_iff hF D A he) t xe).mp hc
  simp only [removalPredictedWeight, faceApproximation, hb]
  rfl

/-- The local decomposition used in the counting induction on a single
joint coarse atom. -/
noncomputable def removalGoodAtomData {σ τ : ℝ} {L m : ℕ}
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (A : PartiteEdges q n) (hF : Uniform r F) (x : Fin q → Fin n) :
    TaoGoodAtomData (faceClosure F) (Fin n) := by
  classical
  let signal (e : Finset (Fin q)) :=
    packedAtomIndicator D.coarse (D.scales 0) e
      (packBooleanFaceLabel D.coarse (D.scales 0) e (fun i : e => x i.val))
  refine
    { atoms := selectedRemovalAtoms D.coarse (D.scales 0) x
      p := removalPredictedWeight D.coarse (D.scales 0) x
      fine := fun e t => faceApproximation D.fine e (signal e) t -
        faceApproximation D.coarse e (signal e) t
      residual := fun e t => signal e t - faceApproximation D.fine e (signal e) t
      p_range := fun e _ => removalPredictedWeight_bounds _ _ _ e
      empty_atoms := selectedRemovalAtoms_empty _ _ _
      empty_weight := removalPredictedWeight_empty _ _ _
      pointwise_split := ?_ }
  intro e he t ht
  rw [selectedBoundaryIndicator_eq] at ht
  have hcell : t ∈ removalProperCell D.coarse (D.scales 0) e (fun i : e => x i.val) := by
    by_contra h
    rw [if_neg h] at ht
    norm_num at ht
  have happrox : faceApproximation D.coarse e (signal e) t =
      removalPredictedWeight D.coarse (D.scales 0) x e :=
    selectedRegion_approximation_eq D A hF x e he t hcell
  rw [selectedAtomIndicator_eq]
  change signal e t = removalPredictedWeight D.coarse (D.scales 0) x e +
    (faceApproximation D.fine e (signal e) t - faceApproximation D.coarse e (signal e) t) +
      (signal e t - faceApproximation D.fine e (signal e) t)
  rw [happrox]
  ring

private theorem taoMean_mul_finset_indicator {X : Type*} [Fintype X] (S : Finset X)
    (f : X → ℝ) :
    taoMean (fun t => f t * @ite ℝ (t ∈ S) (Classical.propDecidable _) 1 0) =
      (∑ t ∈ S, f t) / (Fintype.card X : ℝ) := by
  classical
  unfold taoMean
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private theorem taoMean_finset_indicator {X : Type*} [Fintype X] (S : Finset X) :
    taoMean (fun t : X => @ite ℝ (t ∈ S) (Classical.propDecidable _) 1 0) =
      (S.card : ℝ) / (Fintype.card X : ℝ) := by
  simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one] using
    (taoMean_mul_finset_indicator S (fun _ => (1 : ℝ)))

set_option maxHeartbeats 1100000 in
/-- The second good-atom test gives the conditional mean-square bound used
after Cauchy–Schwarz in the doubled-bundle calculation. -/
theorem removalGoodAtomData_energy {σ τ : ℝ} {L m : ℕ}
    (D : RankedBooleanRegularity r F P (taoRegularityGrowth σ τ L) m)
    (A : PartiteEdges q n) (hF : Uniform r F) (x : Fin q → Fin n) (e : Finset (Fin q))
    (hg : partiteFaceGood ((removalEnergyData D).twoBoundaryTests F A) e
      (fun i : e => x i.val)) :
    let data := removalGoodAtomData D A hF x
    taoMean (fun t => (data.fine e t)^2 * taoBoundaryIndicator data.atoms e t) ≤
      taoMeanErrorScale σ τ L (D.scales e.card) * taoMean (taoBoundaryIndicator data.atoms e) := by
  classical
  let E := removalEnergyData D
  let xe : e → Fin n := fun i => x i.val
  let S := removalProperCell D.coarse (D.scales 0) e xe
  have hS : (∑ t ∈ S, E.sqError e (E.classify e xe) t) ≤ E.maxMeanError e * (S.card : ℝ) :=
    removalProperCell_energy D A x e hg
  change taoMean (fun t => E.sqError e (E.classify e xe) t *
        taoBoundaryIndicator (selectedRemovalAtoms D.coarse (D.scales 0) x) e t) ≤
    E.maxMeanError e * taoMean (taoBoundaryIndicator (selectedRemovalAtoms D.coarse (D.scales 0) x) e)
  have hI (t : e → Fin n) :
      taoBoundaryIndicator (selectedRemovalAtoms D.coarse (D.scales 0) x) e t =
        (if t ∈ S then 1 else 0) := selectedBoundaryIndicator_eq _ _ _ _ _
  let I (t : e → Fin n) : ℝ := @ite ℝ (t ∈ S) (Classical.propDecidable _) 1 0
  have hI' : taoBoundaryIndicator (selectedRemovalAtoms D.coarse (D.scales 0) x) e = I := by
    funext t
    rw [hI]
    unfold I
    by_cases ht : t ∈ S
    · simp only [if_pos ht]
    · simp only [if_neg ht]
  have hleft : taoMean (fun t => E.sqError e (E.classify e xe) t * I t) =
      (∑ t ∈ S, E.sqError e (E.classify e xe) t) / (Fintype.card (e → Fin n) : ℝ) :=
    taoMean_mul_finset_indicator S (E.sqError e (E.classify e xe))
  have hright : taoMean I = (S.card : ℝ) / (Fintype.card (e → Fin n) : ℝ) :=
    taoMean_finset_indicator S
  rw [hI', hleft, hright, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hS (Nat.cast_nonneg _)

end AntiRamsey
