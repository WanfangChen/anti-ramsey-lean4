import AntiRamsey.TaoRegularity
import AntiRamsey.TaoCounting

/-! Connect the Boolean regularity partitions and the initial partite
assignment space to Tao's bundle counting argument. -/

namespace AntiRamsey

open Finset

variable {q n r : ℕ}

open Classical in
theorem taoResidualMean_le_of_faceDiscrepancy (P : BooleanFacePartitions q n)
    (e : Finset (Fin q)) (a : (e → Fin n) → ℝ) (δ : ℝ)
    (hδ : ∀ w : FaceCutTests e n, faceDiscrepancy P e a w ≤ δ)
    (C : (v : ↥e) → Finset (↥(e.erase v.val) → Fin n)) :
    |taoMean (fun t => (∏ v : ↥e,
      if restrictFaceTuple (erase_subset v.val e) t ∈ C v then (1 : ℝ) else 0) *
      (a t - faceApproximation P e a t))| ≤ δ := by
  classical
  obtain ⟨w, hw⟩ := exists_faceCutIndicator_of_erase_tests e
    (fun v t => decide (t ∈ C v))
  have hprod (t : e → Fin n) : faceCutIndicator e w t =
      ∏ v : ↥e, if restrictFaceTuple (erase_subset v.val e) t ∈ C v then (1 : ℝ) else 0 := by
    simpa only [decide_eq_true_eq] using hw t
  have hMeanEq : taoMean (fun t => (∏ v : ↥e,
      if restrictFaceTuple (erase_subset v.val e) t ∈ C v then (1 : ℝ) else 0) *
      (a t - faceApproximation P e a t)) =
      taoMean (fun t => (a t - faceApproximation P e a t) * faceCutIndicator e w t) :=
    taoMean_congr (fun t => by rw [hprod, mul_comm])
  rw [hMeanEq]
  unfold taoMean
  have hn : (0 : ℝ) ≤ Fintype.card (e → Fin n) := by positivity
  rw [abs_div, abs_of_nonneg hn, ← card_univ]
  exact hδ w

theorem taoResidualBound_of_faceDiscrepancy (P : BooleanFacePartitions q n)
    (e : Finset (Fin q)) (a : (e → Fin n) → ℝ) (δ : ℝ)
    (hδ : ∀ w : FaceCutTests e n, faceDiscrepancy P e a w ≤ δ) :
    TaoResidualBound e (fun t => a t - faceApproximation P e a t) δ := by
  classical
  intro C
  calc
    _ = |taoMean (fun t => (∏ v : ↥e,
          if restrictFaceTuple (erase_subset v.val e) t ∈ C v then (1 : ℝ) else 0) *
          (a t - faceApproximation P e a t))| := by
      apply congrArg abs
      apply taoMean_congr
      intro t
      apply congrArg (fun z : ℝ => z * (a t - faceApproximation P e a t))
      apply prod_congr rfl
      intro v _
      by_cases hv : restrictFaceTuple (erase_subset v.val e) t ∈ C v
      · have hv' : taoRestrict (erase_subset v.val e) t ∈ C v := hv
        simp only [if_pos hv, if_pos hv']
      · have hv' : taoRestrict (erase_subset v.val e) t ∉ C v := hv
        simp only [if_neg hv, if_neg hv']
    _ ≤ δ := taoResidualMean_le_of_faceDiscrepancy P e a δ hδ C

theorem rankedBooleanRegularity_residual {F : Hypergraph (Fin q)}
    {top : BooleanFacePartitions q n} {growth : ℕ → ℕ} {m : ℕ}
    (D : RankedBooleanRegularity r F top growth m)
    (e : Finset (Fin q)) (he : e ∈ faceClosure F) (hcard : 0 < e.card) (t : e → Fin n) :
    let a := faceAtomIndicator D.coarse e (faceLabel D.coarse e t)
    TaoResidualBound e (fun u => a u - faceApproximation D.fine e a u)
      (1 / (growth (D.scales 0) : ℝ)) :=
  taoResidualBound_of_faceDiscrepancy D.fine e _ _
    (D.regular e he hcard _ (faceLabel_mem_space D.coarse e t))

/-- The initial counting bundle uses the ambient partite coordinates
without duplicating any of them. -/
def initialTaoBundle (F : Hypergraph (Fin q)) : TaoBundle (faceClosure F) (Fin q) where
  faces := faceClosure F
  projection := id
  down := by
    intro e he f hf
    obtain ⟨g, hg, heG⟩ := mem_faceClosure.mp he
    exact mem_faceClosure.mpr ⟨g, hg, hf.trans heG⟩
  face_inj := fun _ _ x _ y _ h => h
  face_image := fun e he => by simpa using he

@[simp] theorem initialTaoBundle_faces (F : Hypergraph (Fin q)) :
    (initialTaoBundle F).faces = faceClosure F := rfl

@[simp] theorem initialTaoBundle_projection (F : Hypergraph (Fin q)) :
    (initialTaoBundle F).projection = id := rfl

theorem initialTaoBundle_card_faces_le (F : Hypergraph (Fin q)) :
    (initialTaoBundle F).faces.card ≤ 2^q := by
  have h := card_le_card (show faceClosure F ⊆ (univ : Finset (Fin q)).powerset by
    intro e _
    exact mem_powerset.mpr (subset_univ _))
  simpa only [initialTaoBundle_faces, card_powerset, card_univ, Fintype.card_fin] using h

theorem initialTaoBundle_card_faces_le_global (F : Hypergraph (Fin q)) (r : ℕ) :
    (initialTaoBundle F).faces.card ≤ 2^(2^r * q) := by
  apply (initialTaoBundle_card_faces_le F).trans
  apply Nat.pow_le_pow_right (by decide)
  have h : 1 ≤ (2 : ℕ)^r := Nat.succ_le_of_lt (pow_pos (by decide) r)
  simpa only [one_mul] using Nat.mul_le_mul_right q h

theorem initialTaoBundle_face_card_le {F : Hypergraph (Fin q)} (hF : Uniform r F)
    {e : Finset (Fin q)} (he : e ∈ (initialTaoBundle F).faces) : e.card ≤ r := by
  obtain ⟨g, hg, hSub⟩ := mem_faceClosure.mp he
  exact (card_le_card hSub).trans_eq (hF g hg)

theorem initialTaoBundle_prediction (F : Hypergraph (Fin q)) (p : Finset (Fin q) → ℝ) :
    taoBundlePrediction p (initialTaoBundle F) = ∏ e ∈ faceClosure F, p e := by
  simp [taoBundlePrediction, initialTaoBundle]

private theorem taoFaceTuple_id_eq (e : Finset (Fin q)) (t : Fin q → Fin n) :
    taoFaceTuple id e t = fun i : e.image id => t i.val := by
  funext i
  obtain ⟨j, hj, hi⟩ := mem_image.mp i.property
  have heq : i = ⟨id j, mem_image_of_mem id hj⟩ := Subtype.ext hi.symm
  rw [heq]
  exact taoFaceTuple_apply (fun _ _ _ _ h => h) t hj

private theorem restrict_membership_congr (A : PartiteEdges q n)
    (t : Fin q → Fin n) {e g : Finset (Fin q)} (h : e = g) :
    (fun i : e => t i.val) ∈ A e ↔ (fun i : g => t i.val) ∈ A g := by
  subst g
  rfl

theorem initialTaoBundle_event_eq_indicator (F : Hypergraph (Fin q)) (A : PartiteEdges q n)
    (t : Fin q → Fin n) :
    taoBundleEvent A (initialTaoBundle F) t =
      if ∀ e ∈ faceClosure F, (fun i : e => t i.val) ∈ A e then 1 else 0 := by
  classical
  rw [taoBundleEvent_eq_indicator]
  have h (e : Finset (Fin q)) :
      taoFaceTuple (initialTaoBundle F).projection e t ∈ A (e.image (initialTaoBundle F).projection) ↔
        (fun i : e => t i.val) ∈ A e := by
    rw [initialTaoBundle_projection, taoFaceTuple_id_eq]
    exact restrict_membership_congr A t image_id
  by_cases he : ∀ e ∈ faceClosure F, (fun i : e => t i.val) ∈ A e
  · have hb : ∀ e ∈ (initialTaoBundle F).faces,
        taoFaceTuple (initialTaoBundle F).projection e t ∈ A (e.image (initialTaoBundle F).projection) :=
      fun e hmem => (h e).mpr (he e hmem)
    rw [if_pos he, if_pos hb]
  · have hb : ¬ ∀ e ∈ (initialTaoBundle F).faces,
        taoFaceTuple (initialTaoBundle F).projection e t ∈ A (e.image (initialTaoBundle F).projection) :=
      fun hh => he fun e hmem => (h e).mp (hh e hmem)
    rw [if_neg he, if_neg hb]

/-- At every face take the class of the reference assignment's
restriction. -/
noncomputable def selectedPartiteFaceAtoms (D : PartiteAtomTests q n) (x : Fin q → Fin n) :
    PartiteEdges q n :=
  fun e => univ.filter (fun t => D.classify e t = D.classify e (fun i : e => x i.val))

@[simp] theorem mem_selectedPartiteFaceAtoms (D : PartiteAtomTests q n) (x : Fin q → Fin n)
    (e : Finset (Fin q)) (t : e → Fin n) :
    t ∈ selectedPartiteFaceAtoms D x e ↔
      D.classify e t = D.classify e (fun i : e => x i.val) := by
  simp [selectedPartiteFaceAtoms]

theorem selectedPartiteFaceAtoms_indicator_eq (D : PartiteAtomTests q n)
    (P : BooleanFacePartitions q n) (x : Fin q → Fin n) (e : Finset (Fin q))
    (hEncode : ∀ s t : e → Fin n, D.classify e s = D.classify e t ↔ faceLabel P e s = faceLabel P e t) :
    (fun t : e → Fin n => if t ∈ selectedPartiteFaceAtoms D x e then (1 : ℝ) else 0) =
      faceAtomIndicator P e (faceLabel P e (fun i : e => x i.val)) := by
  funext t
  have h := (mem_selectedPartiteFaceAtoms D x e t).trans (hEncode t _)
  by_cases ht : faceLabel P e t = faceLabel P e (fun i : e => x i.val)
  · rw [faceAtomIndicator, if_pos ht, if_pos (h.mpr ht)]
  · rw [faceAtomIndicator, if_neg ht, if_neg (fun ht' => ht (h.mp ht'))]

/-- The top family has the single generator indicating membership in the
allowed edge set. A class selected by an allowed assignment therefore
consists entirely of allowed tuples. -/
theorem selectedPartiteFaceAtoms_subset_of_boolean_top
    (F : Hypergraph (Fin q)) (A : PartiteEdges q n) (D : PartiteAtomTests q n)
    (P : BooleanFacePartitions q n) (x : Fin q → Fin n)
    (hAllowed : ∀ e ∈ F, (fun i : e => x i.val) ∈ A e)
    (hTop : ∀ e ∈ F, P e = [fun t => decide (t ∈ A e)])
    (hEncode : ∀ e ∈ F, ∀ s t : e → Fin n,
      D.classify e s = D.classify e t ↔ faceLabel P e s = faceLabel P e t) :
    ∀ e ∈ F, selectedPartiteFaceAtoms D x e ⊆ A e := by
  intro e he t ht
  have hLabel := (hEncode e he t _).mp ((mem_selectedPartiteFaceAtoms D x e t).mp ht)
  have hBool : decide (t ∈ A e) = decide ((fun i : e => x i.val) ∈ A e) :=
    (List.cons.inj (by simpa only [faceLabel, hTop e he, List.map_cons, List.map_nil] using hLabel)).1
  have hTrue : decide ((fun i : e => x i.val) ∈ A e) = true :=
    decide_eq_true_eq.mpr (hAllowed e he)
  exact decide_eq_true_eq.mp (hBool.trans hTrue)

/-- The mean of the selected joint atom in the initial bundle is its
normalized partite count. At a top face, the selected class lies
inside the corresponding allowed edge set. -/
theorem taoMean_initialBundle_eq_partiteAtomCount (F : Hypergraph (Fin q)) (A : PartiteEdges q n)
    (D : PartiteAtomTests q n) (x : Fin q → Fin n)
    (hTop : ∀ e ∈ F, selectedPartiteFaceAtoms D x e ⊆ A e) :
    taoMean (taoBundleEvent (selectedPartiteFaceAtoms D x) (initialTaoBundle F)) =
      (partiteAtomCount F A D x : ℝ) / (n : ℝ)^q := by
  classical
  let pred (y : Fin q → Fin n) :=
    (∀ e ∈ F, (fun i : e => y i.val) ∈ A e) ∧
      ∀ e ∈ faceClosure F, D.classify e (fun i : e => y i.val) =
        D.classify e (fun i : e => x i.val)
  have hPred (y : Fin q → Fin n) :
      (∀ e ∈ faceClosure F, (fun i : e => y i.val) ∈ selectedPartiteFaceAtoms D x e) ↔ pred y := by
    simp only [mem_selectedPartiteFaceAtoms]
    constructor
    · intro h
      refine ⟨?_, h⟩
      intro e he
      have hm : e ∈ faceClosure F := mem_faceClosure.mpr ⟨e, he, Subset.refl _⟩
      exact hTop e he ((mem_selectedPartiteFaceAtoms D x e _).mpr (h e hm))
    · intro h
      exact h.2
  have hPoint (y : Fin q → Fin n) :
      taoBundleEvent (selectedPartiteFaceAtoms D x) (initialTaoBundle F) y =
        if pred y then 1 else 0 := by
    rw [initialTaoBundle_event_eq_indicator]
    by_cases h : pred y
    · rw [if_pos h, if_pos ((hPred y).mpr h)]
    · rw [if_neg h, if_neg (fun hh => h ((hPred y).mp hh))]
  have hSum : (∑ y : Fin q → Fin n, if pred y then (1 : ℝ) else 0) =
      (partiteAtomCount F A D x : ℝ) := by
    unfold partiteAtomCount
    change _ = ((univ.filter pred).card : ℝ)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [taoMean_congr hPoint]
  unfold taoMean
  simp only [hSum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem taoBundleMass_initial_eq_partiteAtomCount [Nonempty (Fin n)]
    (F : Hypergraph (Fin q)) (A : PartiteEdges q n)
    (D : PartiteAtomTests q n) (x : Fin q → Fin n)
    (hTop : ∀ e ∈ F, selectedPartiteFaceAtoms D x e ⊆ A e) :
    taoBundleMass (selectedPartiteFaceAtoms D x) (initialTaoBundle F) =
      (partiteAtomCount F A D x : ℝ) / (n : ℝ)^q :=
  taoMean_initialBundle_eq_partiteAtomCount F A D x hTop

theorem taoBundleMass_initial_eq_partiteAtomCount_of_boolean_top [Nonempty (Fin n)]
    (F : Hypergraph (Fin q)) (A : PartiteEdges q n) (D : PartiteAtomTests q n)
    (P : BooleanFacePartitions q n) (x : Fin q → Fin n)
    (hAllowed : ∀ e ∈ F, (fun i : e => x i.val) ∈ A e)
    (hTop : ∀ e ∈ F, P e = [fun t => decide (t ∈ A e)])
    (hEncode : ∀ e ∈ F, ∀ s t : e → Fin n,
      D.classify e s = D.classify e t ↔ faceLabel P e s = faceLabel P e t) :
    taoBundleMass (selectedPartiteFaceAtoms D x) (initialTaoBundle F) =
      (partiteAtomCount F A D x : ℝ) / (n : ℝ)^q :=
  taoBundleMass_initial_eq_partiteAtomCount F A D x
    (selectedPartiteFaceAtoms_subset_of_boolean_top F A D P x hAllowed hTop hEncode)

end AntiRamsey
