import AntiRamsey.TaoRemoval
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounded finite partition refinements for Tao's strong regularity
argument. -/

namespace AntiRamsey

open Finset

section EnergyIteration

variable {State Target : Type*}

/-- A prospective energy gain cannot occur in every round of a bounded
refinement process. The size schedule is fixed before choosing the states. -/
theorem bounded_energy_iteration (refines : State → State → Prop)
    (hRefl : ∀ x, refines x x) (hTrans : ∀ ⦃x y z⦄, refines x y → refines y z → refines x z)
    (size : State → ℕ) (energy : State → ℝ) (budget gain : ℝ)
    (hEnergy : ∀ x, 0 ≤ energy x ∧ energy x ≤ budget)
    (M : ℕ → ℕ) (rounds : ℕ) (hRounds : budget < (rounds : ℝ) * gain)
    (good : ℕ → State → Prop) (initial : State) (hSize : size initial ≤ M 0)
    (hStep : ∀ j < rounds, ∀ x, size x ≤ M j → ¬ good j x →
      ∃ y, refines x y ∧ size y ≤ M (j + 1) ∧ energy x + gain ≤ energy y) :
    ∃ j < rounds, ∃ x, refines initial x ∧ size x ≤ M j ∧ good j x := by
  by_contra h
  have pass : ∀ j ≤ rounds, ∃ x, refines initial x ∧ size x ≤ M j ∧
      energy initial + (j : ℝ) * gain ≤ energy x := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨initial, hRefl initial, hSize, by simp⟩
    | succ j ind =>
        intro hj
        have hlt : j < rounds := by omega
        obtain ⟨x, hRef, hs, he⟩ := ind hlt.le
        have hb : ¬ good j x := fun hg => h ⟨j, hlt, x, hRef, hs, hg⟩
        obtain ⟨y, hxy, hSy, hEy⟩ := hStep j hlt x hs hb
        refine ⟨y, hTrans hRef hxy, hSy, ?_⟩
        push_cast
        linarith only [he, hEy]
  obtain ⟨x, _, _, hx⟩ := pass rounds le_rfl
  linarith only [hx, hRounds, (hEnergy initial).1, (hEnergy x).2]

/-- Coordinatewise energy monotonicity and one improved coordinate give
the same increment for the aggregate energy. -/
theorem energy_sum_increment {I : Finset Target} (E F : Target → ℝ)
    {i : Target} (hi : i ∈ I) (gain : ℝ)
    (hMono : ∀ j ∈ I, E j ≤ F j) (hGain : E i + gain ≤ F i) :
    (∑ j ∈ I, E j) + gain ≤ ∑ j ∈ I, F j := by
  classical
  have h0 : (∑ j ∈ I.erase i, E j) ≤ ∑ j ∈ I.erase i, F j :=
    Finset.sum_le_sum fun j hj => hMono j (mem_of_mem_erase hj)
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hi]
  linarith only [h0, hGain]

/-- The weak regularity loop, with explicit step and size bounds. -/
theorem weak_refinement_of_energy_increment (refines : State → State → Prop)
    (hRefl : ∀ x, refines x x) (hTrans : ∀ ⦃x y z⦄, refines x y → refines y z → refines x z)
    (size : State → ℕ) (energy : State → ℝ) (budget gain : ℝ)
    (hEnergy : ∀ x, 0 ≤ energy x ∧ energy x ≤ budget)
    (hGain : 0 < gain) (good : State → Prop)
    (hStep : ∀ x, ¬ good x →
      ∃ y, refines x y ∧ size y ≤ size x + 1 ∧ energy x + gain ≤ energy y) :
    ∀ x, ∃ y, refines x y ∧ size y ≤ size x + ⌈budget / gain⌉₊ + 1 ∧ good y := by
  intro x
  let N := ⌈budget / gain⌉₊ + 1
  have hN : budget < (N : ℝ) * gain := by
    apply (div_lt_iff₀ hGain).mp
    have h := Nat.le_ceil (budget / gain)
    unfold N
    push_cast
    linarith
  obtain ⟨j, hj, y, hxy, hsy, hg⟩ :=
    bounded_energy_iteration refines hRefl hTrans size energy budget gain hEnergy
      (fun j => size x + j) N hN (fun _ y => good y) x (by simp) (by
        intro i _ y hy hn
        obtain ⟨z, hz, hsz, he⟩ := hStep y hn
        change size y ≤ size x + i at hy
        exact ⟨z, hz, by change size z ≤ size x + (i + 1); omega, he⟩)
  exact ⟨y, hxy, by omega, hg⟩

end EnergyIteration

variable {q n : ℕ}

/-- A face partition is specified by a finite list of Boolean generators. -/
abbrev BooleanFacePartitions (q n : ℕ) :=
  (e : Finset (Fin q)) → List ((e → Fin n) → Bool)

def faceLabel (P : BooleanFacePartitions q n) (e : Finset (Fin q)) (t : e → Fin n) : List Bool :=
  (P e).map (fun test => test t)

def codimOneFaces (e : Finset (Fin q)) : Finset (Finset (Fin q)) :=
  e.powersetCard (e.card - 1) \ {e}

private theorem subset_of_mem_codimOneFaces {e f : Finset (Fin q)}
    (hf : f ∈ codimOneFaces e) : f ⊆ e :=
  (mem_powersetCard.mp (mem_sdiff.mp hf).1).1

def faceBoundaryKey (P : BooleanFacePartitions q n) (e : Finset (Fin q)) (t : e → Fin n) :
    (f : ↥(codimOneFaces e)) → List Bool :=
  fun f => faceLabel P f.val (restrictFaceTuple (subset_of_mem_codimOneFaces f.property) t)

abbrev FaceCutTests (e : Finset (Fin q)) (n : ℕ) :=
  (f : ↥(codimOneFaces e)) → (f.val → Fin n) → Bool

def faceCutIndicator (e : Finset (Fin q)) (w : FaceCutTests e n) (t : e → Fin n) : ℝ :=
  if ∀ f : ↥(codimOneFaces e), w f (restrictFaceTuple (subset_of_mem_codimOneFaces f.property) t) =
    true then 1 else 0

def faceAtomIndicator (P : BooleanFacePartitions q n) (e : Finset (Fin q)) (u : List Bool)
    (t : e → Fin n) : ℝ := if faceLabel P e t = u then 1 else 0

/-- Refine all boundary faces in one cut by adding its local generators. -/
def joinFaceCut (P : BooleanFacePartitions q n) (e : Finset (Fin q)) (w : FaceCutTests e n) :
    BooleanFacePartitions q n :=
  fun f => if h : f ∈ codimOneFaces e then P f ++ [w ⟨f, h⟩] else P f

def FacePartitionsRefine (P P' : BooleanFacePartitions q n) : Prop :=
  ∀ e, ∃ extra, P' e = P e ++ extra

theorem FacePartitionsRefine.refl (P : BooleanFacePartitions q n) : FacePartitionsRefine P P :=
  fun _ => ⟨[], by simp⟩

theorem FacePartitionsRefine.trans {P P' P'' : BooleanFacePartitions q n}
    (h : FacePartitionsRefine P P') (h' : FacePartitionsRefine P' P'') :
    FacePartitionsRefine P P'' := by
  intro e
  obtain ⟨a, ha⟩ := h e
  obtain ⟨b, hb⟩ := h' e
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

theorem joinFaceCut_refines (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (w : FaceCutTests e n) : FacePartitionsRefine P (joinFaceCut P e w) := by
  intro f
  by_cases h : f ∈ codimOneFaces e
  · exact ⟨[w ⟨f, h⟩], by simp [joinFaceCut, h]⟩
  · exact ⟨[], by simp [joinFaceCut, h]⟩

theorem joinFaceCut_length_le (P : BooleanFacePartitions q n) (e f : Finset (Fin q))
    (w : FaceCutTests e n) : ((joinFaceCut P e w) f).length ≤ (P f).length + 1 := by
  by_cases h : f ∈ codimOneFaces e <;> simp [joinFaceCut, h]

def facePartitionComplexity (P : BooleanFacePartitions q n) : ℕ :=
  (univ : Finset (Finset (Fin q))).sup fun e => (P e).length

theorem facePartition_length_le_complexity (P : BooleanFacePartitions q n) (e : Finset (Fin q)) :
    (P e).length ≤ facePartitionComplexity P := by
  unfold facePartitionComplexity
  exact Finset.le_sup (s := (univ : Finset (Finset (Fin q)))) (f := fun f => (P f).length) (mem_univ e)

theorem joinFaceCut_complexity_le (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (w : FaceCutTests e n) :
    facePartitionComplexity (joinFaceCut P e w) ≤ facePartitionComplexity P + 1 := by
  unfold facePartitionComplexity
  refine Finset.sup_le_iff.mpr fun f _ => ?_
  exact (joinFaceCut_length_le P e f w).trans (Nat.add_le_add_right (facePartition_length_le_complexity P f) 1)

theorem boundaryKey_refinement {P P' : BooleanFacePartitions q n} (h : FacePartitionsRefine P P')
    (e : Finset (Fin q)) :
    faceBoundaryKey P e = (fun z f => (z f).take (P f.val).length) ∘ faceBoundaryKey P' e := by
  funext t f
  obtain ⟨a, ha⟩ := h f.val
  simp [faceBoundaryKey, faceLabel, ha, List.map_append]

def joinedCutWeight (e : Finset (Fin q)) (z : (f : ↥(codimOneFaces e)) → List Bool) : ℝ :=
  if ∀ f, (z f).getLast? = some true then 1 else 0

theorem joinedCutWeight_eq (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (w : FaceCutTests e n) (t : e → Fin n) :
    joinedCutWeight e (faceBoundaryKey (joinFaceCut P e w) e t) = faceCutIndicator e w t := by
  simp [joinedCutWeight, faceCutIndicator, faceBoundaryKey, faceLabel, joinFaceCut,
    List.map_append, List.getLast?_append, Subtype.property]

section LocalEnergy

private theorem fiber_mean_nonnegative {T K : Type*} [DecidableEq K]
    (S : Finset T) (key : T → K) (a : T → ℝ) (ha : ∀ t ∈ S, 0 ≤ a t) (k : K) :
    0 ≤ finiteFiberMean S key a k := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun t ht => ha t (mem_filter.mp ht).1
  · positivity

private theorem fiber_mean_le_one {T K : Type*} [DecidableEq K]
    (S : Finset T) (key : T → K) (a : T → ℝ) (ha : ∀ t ∈ S, a t ≤ 1) (k : K) :
    finiteFiberMean S key a k ≤ 1 := by
  let cell := S.filter (fun t => key t = k)
  change (∑ t ∈ cell, a t) / (cell.card : ℝ) ≤ _
  by_cases h : cell.Nonempty
  · have hc : (0 : ℝ) < cell.card := by exact_mod_cast card_pos.mpr h
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ _ ∈ cell, (1 : ℝ) := Finset.sum_le_sum fun t ht => ha t (mem_filter.mp ht).1
      _ = _ := by simp [nsmul_eq_mul]
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem tuple_space_positive {q n : ℕ} (hn : 0 < n) (e : Finset (Fin q)) :
    (0 : ℝ) < ((univ : Finset (e → Fin n)).card : ℝ) := by
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

noncomputable def faceApproximation (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (a : (e → Fin n) → ℝ) (t : e → Fin n) : ℝ :=
  finiteFiberMean univ (faceBoundaryKey P e) a (faceBoundaryKey P e t)

noncomputable def faceEnergy (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (a : (e → Fin n) → ℝ) : ℝ :=
  (∑ t : e → Fin n, (faceApproximation P e a t)^2) / ((univ : Finset (e → Fin n)).card : ℝ)

noncomputable def faceSquaredGap (P Q : BooleanFacePartitions q n) (e : Finset (Fin q))
    (a : (e → Fin n) → ℝ) : ℝ :=
  (∑ t : e → Fin n, (faceApproximation Q e a t - faceApproximation P e a t)^2) /
    ((univ : Finset (e → Fin n)).card : ℝ)

noncomputable def faceDiscrepancy (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (a : (e → Fin n) → ℝ) (w : FaceCutTests e n) : ℝ :=
  |∑ t : e → Fin n, (a t - faceApproximation P e a t) * faceCutIndicator e w t| /
    ((univ : Finset (e → Fin n)).card : ℝ)

theorem faceEnergy_bounds (hn : 0 < n) (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (a : (e → Fin n) → ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1) :
    0 ≤ faceEnergy P e a ∧ faceEnergy P e a ≤ 1 := by
  constructor
  · unfold faceEnergy
    positivity
  · unfold faceEnergy
    apply (div_le_iff₀ (tuple_space_positive hn e)).mpr
    calc
      _ ≤ ∑ _ : e → Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        have h₀ := fiber_mean_nonnegative univ (faceBoundaryKey P e) a (fun t _ => (ha t).1)
          (faceBoundaryKey P e t)
        have h₁ := fiber_mean_le_one univ (faceBoundaryKey P e) a (fun t _ => (ha t).2)
          (faceBoundaryKey P e t)
        simpa only [faceApproximation, one_pow] using pow_le_pow_left₀ h₀ h₁ 2
      _ = _ := by simp [nsmul_eq_mul]

theorem faceEnergy_eq_of_boundary {P Q : BooleanFacePartitions q n} (e : Finset (Fin q))
    (h : ∀ f ∈ codimOneFaces e, P f = Q f) (a : (e → Fin n) → ℝ) :
    faceEnergy P e a = faceEnergy Q e a := by
  have hKey : faceBoundaryKey P e = faceBoundaryKey Q e := by
    funext t f
    simp [faceBoundaryKey, faceLabel, h f.val f.property]
  simp [faceEnergy, faceApproximation, hKey]

theorem faceSquaredGap_eq_of_boundary {P P' Q Q' : BooleanFacePartitions q n} (e : Finset (Fin q))
    (h : ∀ f ∈ codimOneFaces e, P f = P' f)
    (h' : ∀ f ∈ codimOneFaces e, Q f = Q' f) (a : (e → Fin n) → ℝ) :
    faceSquaredGap P Q e a = faceSquaredGap P' Q' e a := by
  have hKey (U V : BooleanFacePartitions q n) (hs : ∀ f ∈ codimOneFaces e, U f = V f) :
      faceBoundaryKey U e = faceBoundaryKey V e := by
    funext t f
    simp [faceBoundaryKey, faceLabel, hs f.val f.property]
  simp [faceSquaredGap, faceApproximation, hKey P P' h, hKey Q Q' h']

theorem faceDiscrepancy_eq_of_boundary {P Q : BooleanFacePartitions q n} (e : Finset (Fin q))
    (h : ∀ f ∈ codimOneFaces e, P f = Q f) (a : (e → Fin n) → ℝ) (w : FaceCutTests e n) :
    faceDiscrepancy P e a w = faceDiscrepancy Q e a w := by
  have hKey : faceBoundaryKey P e = faceBoundaryKey Q e := by
    funext t f
    simp [faceBoundaryKey, faceLabel, h f.val f.property]
  simp [faceDiscrepancy, faceApproximation, hKey]

theorem faceEnergy_refinement {P Q : BooleanFacePartitions q n} (h : FacePartitionsRefine P Q)
    (e : Finset (Fin q)) (a : (e → Fin n) → ℝ) :
    faceEnergy Q e a = faceEnergy P e a + faceSquaredGap P Q e a := by
  unfold faceEnergy faceSquaredGap faceApproximation
  rw [← add_div]
  congr 1
  let C : ((f : ↥(codimOneFaces e)) → List Bool) → ((f : ↥(codimOneFaces e)) → List Bool) :=
    fun z f => (z f).take (P f.val).length
  have hkey : faceBoundaryKey P e = C ∘ faceBoundaryKey Q e := boundaryKey_refinement h e
  rw [hkey]
  exact finiteFiberMean_energy_refinement univ (faceBoundaryKey Q e) C a

theorem faceEnergy_mono {P Q : BooleanFacePartitions q n} (h : FacePartitionsRefine P Q)
    (e : Finset (Fin q)) (a : (e → Fin n) → ℝ) :
    faceEnergy P e a ≤ faceEnergy Q e a := by
  rw [faceEnergy_refinement h e a]
  exact le_add_of_nonneg_right (by unfold faceSquaredGap; positivity)

set_option maxHeartbeats 400000 in
theorem faceEnergy_joinCut_increment (hn : 0 < n) (P : BooleanFacePartitions q n)
    (e : Finset (Fin q)) (a : (e → Fin n) → ℝ) (w : FaceCutTests e n)
    (δ : ℝ) (hδ : 0 ≤ δ) (hDisc : δ ≤ faceDiscrepancy P e a w) :
    faceEnergy P e a + δ^2 ≤ faceEnergy (joinFaceCut P e w) e a := by
  let Q := joinFaceCut P e w
  let C : ((f : ↥(codimOneFaces e)) → List Bool) → ((f : ↥(codimOneFaces e)) → List Bool) :=
    fun z f => (z f).take (P f.val).length
  let X := (univ : Finset (e → Fin n))
  have hc : (0 : ℝ) < X.card := tuple_space_positive hn e
  have hkey : faceBoundaryKey P e = C ∘ faceBoundaryKey Q e := boundaryKey_refinement (joinFaceCut_refines P e w) e
  have hcorr : δ * (X.card : ℝ) ≤
      |∑ t ∈ X, (a t - finiteFiberMean X (faceBoundaryKey P e) a (faceBoundaryKey P e t)) *
        faceCutIndicator e w t| :=
    (le_div_iff₀ hc).mp hDisc
  have hW : ∀ t ∈ X, (joinedCutWeight e (faceBoundaryKey Q e t))^2 ≤ 1 := by
    intro t _
    rw [joinedCutWeight_eq P e w t]
    simp only [faceCutIndicator]
    split <;> norm_num
  have hStep := finiteFiberMean_energy_increment X (faceBoundaryKey Q e) C a
    (joinedCutWeight e) δ hδ hW (by
      have ht (t : e → Fin n) : joinedCutWeight e (faceBoundaryKey Q e t) = faceCutIndicator e w t :=
        joinedCutWeight_eq P e w t
      simp_rw [ht]
      rw [hkey] at hcorr
      exact hcorr)
  have hStep' : (∑ t ∈ X, (faceApproximation P e a t)^2) + δ^2 * (X.card : ℝ) ≤
      ∑ t ∈ X, (faceApproximation Q e a t)^2 := by
    simp only [faceApproximation, hkey]
    exact hStep
  unfold faceEnergy
  change (∑ t ∈ X, (faceApproximation P e a t)^2) / (X.card : ℝ) + _ ≤ _
  rw [← mul_div_cancel_right₀ (δ^2) hc.ne', ← add_div]
  exact div_le_div_of_nonneg_right hStep' hc.le

end LocalEnergy

/-- All Boolean labels at a face, including labels with empty fibers. -/
def faceLabelSpace (P : BooleanFacePartitions q n) (e : Finset (Fin q)) : Finset (List Bool) :=
  (univ : Finset (Fin (P e).length → Bool)).image List.ofFn

theorem faceLabelSpace_eq {P Q : BooleanFacePartitions q n} (e : Finset (Fin q)) (h : P e = Q e) :
    faceLabelSpace P e = faceLabelSpace Q e :=
  congrArg (fun L : List ((e → Fin n) → Bool) =>
    (univ : Finset (Fin L.length → Bool)).image List.ofFn) h

theorem faceLabel_mem_space (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (t : e → Fin n) : faceLabel P e t ∈ faceLabelSpace P e := by
  let l := faceLabel P e t
  have hLen : l.length = (P e).length := List.length_map ..
  refine mem_image.mpr ⟨fun i => l.get (Fin.cast hLen.symm i), mem_univ _, ?_⟩
  change List.ofFn (fun i => l.get (Fin.cast hLen.symm i)) = l
  exact (List.ofFn_congr hLen l.get).symm.trans (List.ofFn_get l)

theorem card_faceLabelSpace_le (P : BooleanFacePartitions q n) (e : Finset (Fin q)) :
    (faceLabelSpace P e).card ≤ 2 ^ (P e).length := by
  apply card_image_le.trans_eq
  simp

private def targetAtoms (F : Hypergraph (Fin q)) (top : BooleanFacePartitions q n) :
    Finset (Σ _ : ↥F, List Bool) :=
  F.attach.sigma (fun e => faceLabelSpace top e.val)

private theorem card_targetAtoms_le (F : Hypergraph (Fin q)) (top : BooleanFacePartitions q n)
    {m : ℕ} (hm : ∀ e ∈ F, (top e).length ≤ m) :
    (targetAtoms F top).card ≤ 2^q * 2^m := by
  have hF : F.card ≤ 2^q := by
    have h := card_le_card (show F ⊆ (univ : Finset (Fin q)).powerset by
      intro e _
      exact mem_powerset.mpr (subset_univ _))
    simpa only [card_powerset, card_univ, Fintype.card_fin] using h
  unfold targetAtoms
  rw [card_sigma]
  calc
    _ ≤ ∑ _ ∈ F.attach, (2 : ℕ)^m := by
      apply Finset.sum_le_sum
      intro e _
      exact (card_faceLabelSpace_le top e.val).trans (Nat.pow_le_pow_right (by decide)
        (hm e.val e.property))
    _ = F.card * 2^m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hF

def FaceAtomRegularOn (F : Hypergraph (Fin q)) (top P : BooleanFacePartitions q n) (δ : ℝ) : Prop :=
  ∀ e ∈ F, ∀ a ∈ faceLabelSpace top e, ∀ w : FaceCutTests e n,
    faceDiscrepancy P e (faceAtomIndicator top e a) w ≤ δ

def FaceAtomCloseOn (F : Hypergraph (Fin q)) (top P Q : BooleanFacePartitions q n) (ε : ℝ) : Prop :=
  ∀ e ∈ F, ∀ a ∈ faceLabelSpace top e, faceSquaredGap P Q e (faceAtomIndicator top e a) ≤ ε^2

private noncomputable def targetAtomEnergy (F : Hypergraph (Fin q))
    (top P : BooleanFacePartitions q n) (x : Σ _ : ↥F, List Bool) : ℝ :=
  faceEnergy P x.1.val (faceAtomIndicator top x.1.val x.2)

private noncomputable def aggregateAtomEnergy (F : Hypergraph (Fin q))
    (top P : BooleanFacePartitions q n) : ℝ :=
  ∑ x ∈ targetAtoms F top, targetAtomEnergy F top P x

private theorem aggregateAtomEnergy_bounds (hn : 0 < n) (F : Hypergraph (Fin q))
    (top P : BooleanFacePartitions q n) {m : ℕ} (hm : ∀ e ∈ F, (top e).length ≤ m) :
    0 ≤ aggregateAtomEnergy F top P ∧ aggregateAtomEnergy F top P ≤ (2^q * 2^m : ℕ) := by
  have hterm (x : Σ _ : ↥F, List Bool) :
      0 ≤ targetAtomEnergy F top P x ∧ targetAtomEnergy F top P x ≤ 1 :=
    faceEnergy_bounds hn P x.1.val (faceAtomIndicator top x.1.val x.2) (by
      intro t
      unfold faceAtomIndicator
      split <;> norm_num)
  constructor
  · unfold aggregateAtomEnergy
    exact Finset.sum_nonneg fun x _ => (hterm x).1
  · unfold aggregateAtomEnergy
    calc
      _ ≤ ∑ _ ∈ targetAtoms F top, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hterm x).2
      _ = ((targetAtoms F top).card : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast card_targetAtoms_le F top hm

private theorem nonregular_cut_increment (hn : 0 < n) (F : Hypergraph (Fin q))
    (top P : BooleanFacePartitions q n) (δ : ℝ) (hδ : 0 < δ)
    (h : ¬ FaceAtomRegularOn F top P δ) :
    ∃ Q, FacePartitionsRefine P Q ∧ facePartitionComplexity Q ≤ facePartitionComplexity P + 1 ∧
      aggregateAtomEnergy F top P + δ^2 ≤ aggregateAtomEnergy F top Q := by
  classical
  unfold FaceAtomRegularOn at h
  push_neg at h
  obtain ⟨e, he, a, ha, w, hw⟩ := h
  let Q := joinFaceCut P e w
  refine ⟨Q, joinFaceCut_refines P e w, joinFaceCut_complexity_le P e w, ?_⟩
  let x : Σ _ : ↥F, List Bool := ⟨⟨e, he⟩, a⟩
  have hx : x ∈ targetAtoms F top := mem_sigma.mpr ⟨mem_attach _ _, ha⟩
  have hI : targetAtomEnergy F top P x + δ^2 ≤ targetAtomEnergy F top Q x :=
    faceEnergy_joinCut_increment hn P e (faceAtomIndicator top e a) w δ hδ.le hw.le
  exact energy_sum_increment (targetAtomEnergy F top P) (targetAtomEnergy F top Q) hx _ (by
    intro y _
    exact faceEnergy_mono (joinFaceCut_refines P e w) y.1.val _) hI

noncomputable def weakFaceComplexityIncrement (q m : ℕ) (δ : ℝ) : ℕ :=
  ⌈((2^q * 2^m : ℕ) : ℝ) / δ^2⌉₊ + 1

/-- Simultaneous weak regularity for all coarse atoms on the prescribed faces. -/
theorem weakBooleanFaceRegularity (hn : 0 < n) (F : Hypergraph (Fin q))
    (top P : BooleanFacePartitions q n) {m : ℕ} (hm : ∀ e ∈ F, (top e).length ≤ m)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q, FacePartitionsRefine P Q ∧
      facePartitionComplexity Q ≤ facePartitionComplexity P + weakFaceComplexityIncrement q m δ ∧
      FaceAtomRegularOn F top Q δ := by
  obtain ⟨Q, hR, hS, hReg⟩ := weak_refinement_of_energy_increment
    FacePartitionsRefine FacePartitionsRefine.refl (fun ⦃_ _ _⦄ h h' => h.trans h')
      facePartitionComplexity (aggregateAtomEnergy F top) (2^q * 2^m : ℕ) (δ^2)
      (fun Q => aggregateAtomEnergy_bounds hn F top Q hm) (by positivity)
      (fun Q => FaceAtomRegularOn F top Q δ) (fun Q h => nonregular_cut_increment hn F top Q δ hδ h) P
  exact ⟨Q, hR, by simpa only [weakFaceComplexityIncrement, Nat.add_assoc] using hS, hReg⟩

private theorem nonclose_gain {F : Hypergraph (Fin q)} {top P Q : BooleanFacePartitions q n}
    (hRef : FacePartitionsRefine P Q) (ε : ℝ) (h : ¬ FaceAtomCloseOn F top P Q ε) :
    aggregateAtomEnergy F top P + ε^2 ≤ aggregateAtomEnergy F top Q := by
  classical
  unfold FaceAtomCloseOn at h
  push_neg at h
  obtain ⟨e, he, a, ha, hGap⟩ := h
  let x : Σ _ : ↥F, List Bool := ⟨⟨e, he⟩, a⟩
  have hx : x ∈ targetAtoms F top := mem_sigma.mpr ⟨mem_attach _ _, ha⟩
  have hI : targetAtomEnergy F top P x + ε^2 ≤ targetAtomEnergy F top Q x := by
    change faceEnergy P e _ + ε^2 ≤ faceEnergy Q e _
    rw [faceEnergy_refinement hRef e _]
    exact add_le_add le_rfl hGap.le
  exact energy_sum_increment (targetAtomEnergy F top P) (targetAtomEnergy F top Q) hx _ (by
    intro y _
    exact faceEnergy_mono hRef y.1.val _) hI

noncomputable def faceRegularitySchedule (q m : ℕ) (δ : ℕ → ℝ) (starting : ℕ) : ℕ → ℕ
  | 0 => starting
  | j + 1 =>
    let current := faceRegularitySchedule q m δ starting j
    current + weakFaceComplexityIncrement q m (δ current)

private theorem faceRegularitySchedule_mono (q m : ℕ) (δ : ℕ → ℝ) (starting : ℕ) :
    Monotone (faceRegularitySchedule q m δ starting) := by
  apply monotone_nat_of_le_succ
  intro j
  simp [faceRegularitySchedule]

noncomputable def strongFaceComplexityBound (q m : ℕ) (δ : ℕ → ℝ) (starting : ℕ)
    (ε : ℝ) : ℕ :=
  faceRegularitySchedule q m δ starting (⌈((2^q * 2^m : ℕ) : ℝ) / ε^2⌉₊ + 1)

/-- The two-scale refinement with a uniform bound (Tao, Lemma 2.6). The
arbitrary tolerance function is evaluated at the coarse scale. -/
theorem strongBooleanFaceRegularity (hn : 0 < n) (F : Hypergraph (Fin q))
    (top : BooleanFacePartitions q n) {m : ℕ} (hm : ∀ e ∈ F, (top e).length ≤ m)
    (δ : ℕ → ℝ) (hδ : ∀ s, 0 < δ s) (starting : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ s, starting ≤ s ∧ s ≤ strongFaceComplexityBound q m δ starting ε ∧
      ∃ P Q, facePartitionComplexity P ≤ s ∧ FacePartitionsRefine P Q ∧
        FaceAtomCloseOn F top P Q ε ∧ FaceAtomRegularOn F top Q (δ s) := by
  classical
  let seed : BooleanFacePartitions q n := fun _ => []
  let M := faceRegularitySchedule q m δ starting
  let N := ⌈((2^q * 2^m : ℕ) : ℝ) / ε^2⌉₊ + 1
  let cap : ℝ := (2^q * 2^m : ℕ)
  have hN : cap < (N : ℝ) * ε^2 := by
    apply (div_lt_iff₀ (show 0 < ε^2 by positivity)).mp
    have h := Nat.le_ceil (cap / ε^2)
    change cap / ε^2 < ((⌈cap / ε^2⌉₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h]
  let good (j : ℕ) (P : BooleanFacePartitions q n) := ∃ Q,
    FacePartitionsRefine P Q ∧ FaceAtomCloseOn F top P Q ε ∧ FaceAtomRegularOn F top Q (δ (M j))
  obtain ⟨j, hj, P, _, hP, Q, hPQ, hClose, hReg⟩ :=
    bounded_energy_iteration FacePartitionsRefine FacePartitionsRefine.refl
      (fun ⦃_ _ _⦄ h h' => h.trans h')
      facePartitionComplexity (aggregateAtomEnergy F top) cap (ε^2)
      (fun Q => aggregateAtomEnergy_bounds hn F top Q hm) M N hN good seed (by
        change facePartitionComplexity seed ≤ starting
        exact Finset.sup_le_iff.mpr fun e _ => by simp [seed]) (by
      intro i _ P hP hBad
      obtain ⟨Q, hQ, hSize, hReg⟩ := weakBooleanFaceRegularity hn F top P hm (δ (M i)) (hδ _)
      have hC : ¬ FaceAtomCloseOn F top P Q ε := fun h => hBad ⟨Q, hQ, h, hReg⟩
      refine ⟨Q, hQ, ?_, nonclose_gain hQ ε hC⟩
      change facePartitionComplexity Q ≤ M i + weakFaceComplexityIncrement q m (δ (M i))
      exact hSize.trans (Nat.add_le_add_right hP _))
  have mono := faceRegularitySchedule_mono q m δ starting
  exact ⟨M j, mono (Nat.zero_le _), mono hj.le, P, Q, hP, hPQ, hClose, hReg⟩

section RankHierarchy

def shadowFamily (F : Hypergraph (Fin q)) : Hypergraph (Fin q) :=
  F.biUnion codimOneFaces

private theorem mem_codimOneFaces_iff {e f : Finset (Fin q)} :
    f ∈ codimOneFaces e ↔ f ⊆ e ∧ f.card = e.card - 1 ∧ f ≠ e := by
  simp [codimOneFaces, and_assoc]

theorem card_lt_of_mem_codimOneFaces {e f : Finset (Fin q)} (h : f ∈ codimOneFaces e) :
    f.card < e.card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(mem_codimOneFaces_iff.mp h).1, (mem_codimOneFaces_iff.mp h).2.2⟩)

theorem uniform_shadowFamily {F : Hypergraph (Fin q)} {r : ℕ} (h : Uniform r F) :
    Uniform (r - 1) (shadowFamily F) := by
  intro f hf
  obtain ⟨e, he, hf⟩ := mem_biUnion.mp hf
  exact (mem_codimOneFaces_iff.mp hf).2.1.trans (congrArg (fun j : ℕ => j - 1) (h e he))

theorem mem_faceClosure_shadowFamily {F : Hypergraph (Fin q)} {r : ℕ}
    (h : Uniform r F) (f : Finset (Fin q)) :
    f ∈ faceClosure (shadowFamily F) ↔ f ∈ faceClosure F ∧ f.card < r := by
  constructor
  · intro hf
    obtain ⟨d, hd, hfd⟩ := mem_faceClosure.mp hf
    obtain ⟨e, he, hde⟩ := mem_biUnion.mp hd
    exact ⟨mem_faceClosure.mpr ⟨e, he, hfd.trans (subset_of_mem_codimOneFaces hde)⟩,
      (card_le_card hfd).trans_lt ((card_lt_of_mem_codimOneFaces hde).trans_eq (h e he))⟩
  · rintro ⟨hf, hlt⟩
    obtain ⟨e, he, hfe⟩ := mem_faceClosure.mp hf
    have hex : ∃ z ∈ e, z ∉ f := by
      apply not_subset.mp
      intro hn
      have hc := card_le_card hn
      rw [h e he] at hc
      omega
    obtain ⟨z, hz, hzf⟩ := hex
    let d := e.erase z
    have hd : d ∈ codimOneFaces e :=
      mem_codimOneFaces_iff.mpr ⟨erase_subset _ _, card_erase_of_mem hz, by
        intro hn
        have hznot : z ∉ d := notMem_erase _ _
        exact hznot (by rwa [hn])⟩
    exact mem_faceClosure.mpr ⟨d, mem_biUnion.mpr ⟨e, he, hd⟩, fun x hx =>
      mem_erase.mpr ⟨fun eq => hzf (eq ▸ hx), hfe hx⟩⟩

private theorem mem_of_maximal_face {F : Hypergraph (Fin q)} {r : ℕ}
    (h : Uniform r F) {f : Finset (Fin q)} (hf : f ∈ faceClosure F) (hc : f.card = r) :
    f ∈ F := by
  obtain ⟨e, he, hfe⟩ := mem_faceClosure.mp hf
  have eq : f = e := eq_of_subset_of_card_le hfe (by rw [hc, h e he])
  exact eq.symm ▸ he

private theorem faceClosure_card_le {F : Hypergraph (Fin q)} {r : ℕ} (h : Uniform r F)
    {f : Finset (Fin q)} (hf : f ∈ faceClosure F) : f.card ≤ r := by
  obtain ⟨e, he, hfe⟩ := mem_faceClosure.mp hf
  exact (card_le_card hfe).trans_eq (h e he)

/-- A numerical uniform upper bound for the bottom scale in the rank
recursion. Taking a finite maximum avoids requiring monotonicity of the
recursive bound itself. -/
noncomputable def rankRegularityBound (q : ℕ) (growth : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | d + 1, m =>
    let fast (s : ℕ) := max (growth s) (growth (rankRegularityBound q growth d s))
    let cap := strongFaceComplexityBound q m (fun s => 1 / (fast s : ℝ)) (fast m)
      (1 / (growth m : ℝ))
    (range (cap + 1)).sup (rankRegularityBound q growth d)

/-- The coarse and fine partitions at every rank, with one common
discrepancy scale across all positive ranks. -/
structure RankedBooleanRegularity (r : ℕ) (F : Hypergraph (Fin q))
    (top : BooleanFacePartitions q n) (growth : ℕ → ℕ) (m : ℕ) where
  scales : ℕ → ℕ
  coarse : BooleanFacePartitions q n
  fine : BooleanFacePartitions q n
  scales_top : scales r = m
  scales_bound : scales 0 ≤ rankRegularityBound q growth r m
  scales_step : ∀ j < r, growth (scales (j + 1)) ≤ scales j
  coarse_top : ∀ e ∈ F, coarse e = top e
  coarse_bound : ∀ e ∈ faceClosure F, (coarse e).length ≤ scales e.card
  refines : FacePartitionsRefine coarse fine
  gap : ∀ e ∈ faceClosure F, 0 < e.card → ∀ a ∈ faceLabelSpace coarse e,
    faceSquaredGap coarse fine e (faceAtomIndicator coarse e a) ≤
      (1 / (growth (scales e.card) : ℝ))^2
  regular : ∀ e ∈ faceClosure F, 0 < e.card → ∀ a ∈ faceLabelSpace coarse e,
    ∀ w : FaceCutTests e n, faceDiscrepancy fine e (faceAtomIndicator coarse e a) w ≤
      1 / (growth (scales 0) : ℝ)

theorem RankedBooleanRegularity.scales_le_zero {r m : ℕ} {F : Hypergraph (Fin q)}
    {top : BooleanFacePartitions q n} {growth : ℕ → ℕ}
    (D : RankedBooleanRegularity r F top growth m) (hg : ∀ s, s ≤ growth s) :
    ∀ j ≤ r, D.scales j ≤ D.scales 0 := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
      intro hj
      have hlt : j < r := by omega
      exact ((hg _).trans (D.scales_step j hlt)).trans (ih hlt.le)

/-- The full rank recursion for the Boolean partition version of Tao
Lemma 2.9. Only the atoms of the prescribed face partitions are used as
targets, which suffices for counting a joint coarse atom. -/
theorem fullBooleanFaceRegularity (q r : ℕ) (growth : ℕ → ℕ)
    (hInc : ∀ s, s < growth s) (hMono : Monotone growth) :
    ∀ n, 0 < n → ∀ (F : Hypergraph (Fin q)), Uniform r F →
      ∀ (top : BooleanFacePartitions q n) (m : ℕ), (∀ e ∈ F, (top e).length ≤ m) →
      Nonempty (RankedBooleanRegularity r F top growth m) := by
  classical
  have hg : ∀ s, (0 : ℝ) < (growth s : ℝ) := fun s => by
    exact_mod_cast (show 0 < growth s from (Nat.zero_le s).trans_lt (hInc s))
  induction r with
  | zero =>
      intro n _ F hF top m hm
      refine ⟨⟨fun _ => m, top, top, rfl, le_rfl, ?_, ?_, ?_,
        FacePartitionsRefine.refl top, ?_, ?_⟩⟩
      · intro j hj
        omega
      · intro _ _
        rfl
      · intro e he
        have hcard := faceClosure_card_le hF he
        exact hm e (mem_of_maximal_face hF he (by omega))
      · intro e he hn
        have hcard := faceClosure_card_le hF he
        omega
      · intro e he hn
        have hcard := faceClosure_card_le hF he
        omega
  | succ d ih =>
      intro n hn F hF top m hm
      let fast (s : ℕ) := max (growth s) (growth (rankRegularityBound q growth d s))
      let δ (s : ℕ) := 1 / (fast s : ℝ)
      let ε : ℝ := 1 / (growth m : ℝ)
      let cap := strongFaceComplexityBound q m δ (fast m) ε
      have hfpos (s : ℕ) : (0 : ℝ) < (fast s : ℝ) := by
        have hle : (growth s : ℝ) ≤ (fast s : ℝ) := by
          exact_mod_cast (show growth s ≤ fast s from le_max_left _ _)
        exact (hg s).trans_le hle
      obtain ⟨s, hs, hcap, P, Q, hP, hPQ, hClose, hReg⟩ :=
        strongBooleanFaceRegularity hn F top hm δ
          (fun s => div_pos (by norm_num) (hfpos s)) (fast m) ε (div_pos (by norm_num) (hg m))
      let F' := shadowFamily F
      have hF' : Uniform d F' := by
        simpa only [Nat.succ_sub_one] using uniform_shadowFamily hF
      obtain ⟨D⟩ := ih n hn F' hF' P s
        (fun e _ => (facePartition_length_le_complexity P e).trans hP)
      let M (j : ℕ) := if j = d + 1 then m else D.scales j
      let C (e : Finset (Fin q)) := if e ∈ F then top e else D.coarse e
      let H (e : Finset (Fin q)) := if e ∈ F then top e else if e ∈ F' then Q e else D.fine e
      have hNoF (e : Finset (Fin q)) (he : e.card < d + 1) : e ∉ F := by
        intro h
        have hcard := hF e h
        omega
      have hNoF' (e : Finset (Fin q)) (he : e.card < d) : e ∉ F' := by
        intro h
        have hcard := hF' e h
        omega
      have h0 : M 0 = D.scales 0 := by simp [M]
      have hTop (e : Finset (Fin q)) (he : e ∈ F) : C e = top e := if_pos he
      have hLower (e : Finset (Fin q)) (he : e ∈ faceClosure F') : C e = D.coarse e :=
        if_neg (hNoF e (Nat.lt_succ_of_le (faceClosure_card_le hF' he)))
      have hBound : D.scales 0 ≤ rankRegularityBound q growth (d + 1) m := by
        refine D.scales_bound.trans ?_
        change rankRegularityBound q growth d s ≤ (range (cap + 1)).sup (rankRegularityBound q growth d)
        exact Finset.le_sup (f := rankRegularityBound q growth d) (mem_range.mpr (by omega))
      have hDiscScale : δ s ≤ 1 / (growth (M 0) : ℝ) := by
        have hNumeric : growth (M 0) ≤ fast s := by
          rw [h0]
          exact (hMono D.scales_bound).trans (le_max_right _ _)
        exact one_div_le_one_div_of_le (hg (M 0)) (by exact_mod_cast hNumeric)
      have hUpperC (e : Finset (Fin q)) (he : e ∈ F) :
          ∀ f ∈ codimOneFaces e, C f = P f := by
        intro f hf
        have hsf : f ∈ F' := mem_biUnion.mpr ⟨e, he, hf⟩
        have hnf : f ∉ F := hNoF f ((card_lt_of_mem_codimOneFaces hf).trans_eq (hF e he))
        exact (if_neg hnf : C f = D.coarse f).trans (D.coarse_top f hsf)
      have hUpperH (e : Finset (Fin q)) (he : e ∈ F) :
          ∀ f ∈ codimOneFaces e, H f = Q f := by
        intro f hf
        have hsf : f ∈ F' := mem_biUnion.mpr ⟨e, he, hf⟩
        have hnf : f ∉ F := hNoF f ((card_lt_of_mem_codimOneFaces hf).trans_eq (hF e he))
        simp only [H, if_neg hnf, if_pos hsf]
      have hLowerCH (e : Finset (Fin q)) (he : e ∈ faceClosure F') (f : Finset (Fin q))
          (hf : f ∈ codimOneFaces e) : C f = D.coarse f ∧ H f = D.fine f := by
        have hcard := (card_lt_of_mem_codimOneFaces hf).trans_le (faceClosure_card_le hF' he)
        have hnf : f ∉ F := hNoF f (by omega)
        have hnf' : f ∉ F' := hNoF' f hcard
        simp only [C, H, if_neg hnf, if_neg hnf', and_self]
      refine ⟨⟨M, C, H, by simp [M], by rw [h0]; exact hBound, ?_, hTop, ?_, ?_, ?_, ?_⟩⟩
      · intro j hj
        by_cases hed : j = d
        · subst j
          have hm : growth m ≤ s := (le_max_left _ _).trans hs
          simpa [M, D.scales_top] using hm
        · have hj' : j < d := by omega
          have h1 : j + 1 ≠ d + 1 := by omega
          have h2 : j ≠ d + 1 := by omega
          simpa only [M, if_neg h1, if_neg h2] using D.scales_step j hj'
      · intro e he
        by_cases h : e ∈ F
        · rw [hTop e h, hF e h, show M (d + 1) = m by simp [M]]
          exact hm e h
        · have he' : e ∈ faceClosure F' := (mem_faceClosure_shadowFamily hF e).mpr ⟨he,
            lt_of_le_of_ne (faceClosure_card_le hF he) (fun hc => h (mem_of_maximal_face hF he hc))⟩
          have hcard : e.card ≠ d + 1 := by have h := faceClosure_card_le hF' he'; omega
          simpa only [M, if_neg hcard, hLower e he'] using D.coarse_bound e he'
      · intro e
        by_cases he : e ∈ F
        · exact ⟨[], by simp [C, H, he]⟩
        · by_cases he' : e ∈ F'
          · obtain ⟨tail, ht⟩ := hPQ e
            exact ⟨tail, by simpa only [H, C, if_neg he, if_pos he', D.coarse_top e he'] using ht⟩
          · obtain ⟨tail, ht⟩ := D.refines e
            exact ⟨tail, by simpa only [H, C, if_neg he, if_neg he'] using ht⟩
      · intro e he hePos a ha
        by_cases h : e ∈ F
        · have hA : faceAtomIndicator C e a = faceAtomIndicator top e a := by
            funext t
            simp [faceAtomIndicator, faceLabel, hTop e h]
          have ha' : a ∈ faceLabelSpace top e := by
            simpa only [faceLabelSpace_eq e (hTop e h)] using ha
          rw [hA, faceSquaredGap_eq_of_boundary e (hUpperC e h) (hUpperH e h), hF e h]
          simpa only [M, if_pos rfl, ε] using hClose e h a ha'
        · have he' : e ∈ faceClosure F' := (mem_faceClosure_shadowFamily hF e).mpr ⟨he,
            lt_of_le_of_ne (faceClosure_card_le hF he) (fun hc => h (mem_of_maximal_face hF he hc))⟩
          have hcard : e.card ≠ d + 1 := by have h := faceClosure_card_le hF' he'; omega
          have hA : faceAtomIndicator C e a = faceAtomIndicator D.coarse e a := by
            funext t
            simp [faceAtomIndicator, faceLabel, hLower e he']
          have ha' : a ∈ faceLabelSpace D.coarse e := by
            simpa only [faceLabelSpace_eq e (hLower e he')] using ha
          rw [hA, faceSquaredGap_eq_of_boundary e
            (fun f hf => (hLowerCH e he' f hf).1) (fun f hf => (hLowerCH e he' f hf).2)]
          simpa only [M, if_neg hcard] using D.gap e he' hePos a ha'
      · intro e he hePos a ha w
        by_cases h : e ∈ F
        · have hA : faceAtomIndicator C e a = faceAtomIndicator top e a := by
            funext t
            simp [faceAtomIndicator, faceLabel, hTop e h]
          have ha' : a ∈ faceLabelSpace top e := by
            simpa only [faceLabelSpace_eq e (hTop e h)] using ha
          rw [hA, faceDiscrepancy_eq_of_boundary e (hUpperH e h)]
          exact (hReg e h a ha' w).trans hDiscScale
        · have he' : e ∈ faceClosure F' := (mem_faceClosure_shadowFamily hF e).mpr ⟨he,
            lt_of_le_of_ne (faceClosure_card_le hF he) (fun hc => h (mem_of_maximal_face hF he hc))⟩
          have hA : faceAtomIndicator C e a = faceAtomIndicator D.coarse e a := by
            funext t
            simp [faceAtomIndicator, faceLabel, hLower e he']
          have ha' : a ∈ faceLabelSpace D.coarse e := by
            simpa only [faceLabelSpace_eq e (hLower e he')] using ha
          rw [hA, faceDiscrepancy_eq_of_boundary e (fun f hf => (hLowerCH e he' f hf).2), h0]
          exact D.regular e he' hePos a ha' w

end RankHierarchy

section BoundaryTests

private def eraseFace (e : Finset (Fin q)) (v : ↥e) : ↥(codimOneFaces e) :=
  ⟨e.erase v.val, mem_codimOneFaces_iff.mpr
    ⟨erase_subset _ _, card_erase_of_mem v.property, fun h =>
      (notMem_erase v.val e) (by rw [h]; exact v.property)⟩⟩

private theorem eraseFace_injective (e : Finset (Fin q)) : Function.Injective (eraseFace e) := by
  intro v w heq
  apply Subtype.ext
  by_contra hn
  have hErase : e.erase v.val = e.erase w.val := congrArg Subtype.val heq
  have hv : v.val ∈ e.erase w.val := mem_erase.mpr ⟨hn, v.property⟩
  exact notMem_erase v.val e (hErase.symm ▸ hv)

private theorem eraseFace_surjective (e : Finset (Fin q)) : Function.Surjective (eraseFace e) := by
  intro f
  obtain ⟨hsub, hcard, hne⟩ := mem_codimOneFaces_iff.mp f.property
  have hex : ∃ v ∈ e, v ∉ f.val := by
    apply not_subset.mp
    intro h
    exact hne (Subset.antisymm hsub h)
  obtain ⟨v, hv, hnv⟩ := hex
  refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
  change e.erase v = f.val
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    exact mem_erase.mpr ⟨fun heq => hnv (heq ▸ ht), hsub ht⟩
  · rw [card_erase_of_mem hv, hcard]

/-- Index the codimension-one faces by the single omitted coordinate. -/
noncomputable def eraseFaceEquiv (e : Finset (Fin q)) : ↥e ≃ ↥(codimOneFaces e) :=
  Equiv.ofBijective (eraseFace e) ⟨eraseFace_injective e, eraseFace_surjective e⟩

/-- The boundary discrepancy can be tested with one arbitrary Boolean
factor for each omitted coordinate. -/
theorem exists_faceCutIndicator_of_erase_tests (e : Finset (Fin q))
    (U : (v : ↥e) → (↥(e.erase v.val) → Fin n) → Bool) :
    ∃ w : FaceCutTests e n, ∀ t : e → Fin n, faceCutIndicator e w t =
      ∏ v : ↥e, (if U v (restrictFaceTuple (erase_subset v.val e) t) then (1 : ℝ) else 0) := by
  classical
  let E := eraseFaceEquiv e
  have hsub (f : ↥(codimOneFaces e)) : e.erase (E.symm f).val ⊆ f.val := by
    have h := congrArg Subtype.val (E.apply_symm_apply f)
    exact (show e.erase (E.symm f).val = f.val from h).le
  let w : FaceCutTests e n := fun f s => U (E.symm f) (restrictFaceTuple (hsub f) s)
  refine ⟨w, ?_⟩
  intro t
  have hval (f : ↥(codimOneFaces e)) :
      w f (restrictFaceTuple (subset_of_mem_codimOneFaces f.property) t) =
        U (E.symm f) (restrictFaceTuple (erase_subset (E.symm f).val e) t) := rfl
  have hToo :
      (∀ f : ↥(codimOneFaces e), w f
        (restrictFaceTuple (subset_of_mem_codimOneFaces f.property) t) = true) ↔
      ∀ v : ↥e, U v (restrictFaceTuple (erase_subset v.val e) t) = true := by
    constructor
    · intro h v
      have hv := h (E v)
      rwa [hval, Equiv.symm_apply_apply] at hv
    · intro h f
      rw [hval]
      exact h (E.symm f)
  unfold faceCutIndicator
  by_cases h : ∀ v : ↥e, U v (restrictFaceTuple (erase_subset v.val e) t) = true
  · rw [if_pos (hToo.mpr h)]
    symm
    exact Finset.prod_eq_one fun v _ => if_pos (h v)
  · rw [if_neg (fun hh => h (hToo.mp hh))]
    push_neg at h
    obtain ⟨v, hv⟩ := h
    symm
    exact Finset.prod_eq_zero (mem_univ v) (if_neg hv)

end BoundaryTests

section LabelCoding

/-- The realized labels at a face, as opposed to all possible Boolean labels. -/
def realizedFaceLabels (P : BooleanFacePartitions q n) (e : Finset (Fin q)) : Finset (List Bool) :=
  (univ : Finset (e → Fin n)).image (faceLabel P e)

theorem mem_realizedFaceLabels {P : BooleanFacePartitions q n} {e : Finset (Fin q)} {a : List Bool} :
    a ∈ realizedFaceLabels P e ↔ ∃ t : e → Fin n, faceLabel P e t = a := by
  simp [realizedFaceLabels]

theorem realizedFaceLabels_subset (P : BooleanFacePartitions q n) (e : Finset (Fin q)) :
    realizedFaceLabels P e ⊆ faceLabelSpace P e := by
  intro a ha
  obtain ⟨t, rfl⟩ := mem_realizedFaceLabels.mp ha
  exact faceLabel_mem_space P e t

theorem realizedFaceLabels_card_le (P : BooleanFacePartitions q n) (e : Finset (Fin q)) :
    (realizedFaceLabels P e).card ≤ 2 ^ (P e).length :=
  (card_le_card (realizedFaceLabels_subset P e)).trans (card_faceLabelSpace_le P e)

/-- Embed the possible Boolean labels into one common finite label type. -/
noncomputable def packFaceLabelSpace (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (B : ℕ) (h : (P e).length ≤ B) : ↥(faceLabelSpace P e) ↪ Fin (2^B) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (faceLabelSpace P e))).toEmbedding.trans
    (Fin.castLEEmb ((card_faceLabelSpace_le P e).trans (Nat.pow_le_pow_right (by decide) h)))

noncomputable def packFaceLabel (P : BooleanFacePartitions q n) (B : ℕ) (e : Finset (Fin q))
    (a : ↥(faceLabelSpace P e)) : Fin (2^B) :=
  if h : (P e).length ≤ B then packFaceLabelSpace P e B h a else ⟨0, by positivity⟩

noncomputable def packBooleanFaceLabel (P : BooleanFacePartitions q n) (B : ℕ)
    (e : Finset (Fin q)) (t : e → Fin n) : Fin (2^B) :=
  packFaceLabel P B e ⟨faceLabel P e t, faceLabel_mem_space P e t⟩

theorem packFaceLabel_injective (P : BooleanFacePartitions q n) (B : ℕ)
    (e : Finset (Fin q)) (h : (P e).length ≤ B) :
    Function.Injective (packFaceLabel P B e) := by
  intro a b heq
  simp only [packFaceLabel, dif_pos h] at heq
  exact (packFaceLabelSpace P e B h).injective heq

theorem packBooleanFaceLabel_eq_iff (P : BooleanFacePartitions q n) (B : ℕ)
    (e : Finset (Fin q)) (h : (P e).length ≤ B) (s t : e → Fin n) :
    packBooleanFaceLabel P B e s = packBooleanFaceLabel P B e t ↔ faceLabel P e s = faceLabel P e t := by
  constructor
  · intro heq
    exact congrArg Subtype.val (packFaceLabel_injective P B e h heq)
  · intro heq
    exact congrArg (packFaceLabel P B e) (Subtype.ext heq)

/-- The active finite labels used by tuples at a face. -/
noncomputable def packedFaceLabels (P : BooleanFacePartitions q n) (B : ℕ)
    (e : Finset (Fin q)) : Finset (Fin (2^B)) :=
  (univ : Finset (e → Fin n)).image (packBooleanFaceLabel P B e)

theorem mem_packedFaceLabels {P : BooleanFacePartitions q n} {B : ℕ} {e : Finset (Fin q)}
    {a : Fin (2^B)} : a ∈ packedFaceLabels P B e ↔ ∃ t : e → Fin n, packBooleanFaceLabel P B e t = a := by
  simp [packedFaceLabels]

theorem packBooleanFaceLabel_mem (P : BooleanFacePartitions q n) (B : ℕ) (e : Finset (Fin q))
    (t : e → Fin n) : packBooleanFaceLabel P B e t ∈ packedFaceLabels P B e :=
  mem_packedFaceLabels.mpr ⟨t, rfl⟩

theorem packedFaceLabels_card_le (P : BooleanFacePartitions q n) (B : ℕ) (e : Finset (Fin q)) :
    (packedFaceLabels P B e).card ≤ 2 ^ (P e).length := by
  have hSub : packedFaceLabels P B e ⊆ (faceLabelSpace P e).attach.image (packFaceLabel P B e) := by
    intro a ha
    obtain ⟨t, rfl⟩ := mem_packedFaceLabels.mp ha
    exact mem_image.mpr ⟨⟨faceLabel P e t, faceLabel_mem_space P e t⟩, mem_attach _ _, rfl⟩
  exact (card_le_card hSub).trans
    ((card_image_le.trans_eq card_attach).trans (card_faceLabelSpace_le P e))

noncomputable def packedFaceBoundaryKey (P : BooleanFacePartitions q n) (B : ℕ)
    (e : Finset (Fin q)) (t : e → Fin n) : ↥(codimOneFaces e) → Fin (2^B) :=
  fun f => packBooleanFaceLabel P B f.val
    (restrictFaceTuple (subset_of_mem_codimOneFaces f.property) t)

theorem packedFaceBoundaryKey_eq_iff (P : BooleanFacePartitions q n) (B : ℕ)
    (e : Finset (Fin q)) (h : ∀ f ∈ codimOneFaces e, (P f).length ≤ B) (s t : e → Fin n) :
    packedFaceBoundaryKey P B e s = packedFaceBoundaryKey P B e t ↔
      faceBoundaryKey P e s = faceBoundaryKey P e t := by
  constructor
  · intro hEq
    funext f
    exact (packBooleanFaceLabel_eq_iff P B f.val (h f.val f.property) _ _).mp (congrFun hEq f)
  · intro hEq
    funext f
    exact (packBooleanFaceLabel_eq_iff P B f.val (h f.val f.property) _ _).mpr (congrFun hEq f)

theorem finiteFiberMean_relabel {T K L : Type*} [DecidableEq K] [DecidableEq L]
    (S : Finset T) (k : T → K) (l : T → L) (a : T → ℝ) (t : T)
    (h : ∀ s ∈ S, k s = k t ↔ l s = l t) :
    finiteFiberMean S k a (k t) = finiteFiberMean S l a (l t) := by
  unfold finiteFiberMean
  have hCell : (S.filter fun s => k s = k t) = S.filter fun s => l s = l t := by
    ext s
    simp only [mem_filter]
    by_cases hs : s ∈ S
    · simpa only [hs, true_and] using h s hs
    · simp [hs]
  rw [hCell]

theorem packedFaceApproximation_eq (P : BooleanFacePartitions q n) (B : ℕ)
    (e : Finset (Fin q)) (h : ∀ f ∈ codimOneFaces e, (P f).length ≤ B)
    (a : (e → Fin n) → ℝ) (t : e → Fin n) :
    finiteFiberMean univ (packedFaceBoundaryKey P B e) a (packedFaceBoundaryKey P B e t) =
      faceApproximation P e a t :=
  finiteFiberMean_relabel univ _ _ a t (fun s _ => packedFaceBoundaryKey_eq_iff P B e h s t)

/-- The boundary in the regularity result agrees with the indexing
used for the density test. -/
theorem codimOneFaces_eq_codimensionOneFaces (e : Finset (Fin q)) :
    codimOneFaces e = codimensionOneFaces e := by
  ext f
  simp only [mem_codimOneFaces_iff, codimensionOneFaces, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h, hcard, hne⟩
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
    exact ⟨h, by omega⟩
  · rintro ⟨h, hcard⟩
    exact ⟨h, by omega, fun he => by rw [he] at hcard; omega⟩

theorem codimensionOneLabels_signature_eq_iff (D : PartiteAtomTests q n)
    (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (hLabel : ∀ f ∈ codimOneFaces e, ∀ u v : f → Fin n,
      D.classify f u = D.classify f v ↔ faceLabel P f u = faceLabel P f v)
    (s t : e → Fin n) :
    codimensionOneLabels (partiteFaceSignature D e s) =
      codimensionOneLabels (partiteFaceSignature D e t) ↔
        faceBoundaryKey P e s = faceBoundaryKey P e t := by
  have hEq := codimOneFaces_eq_codimensionOneFaces e
  constructor
  · intro h
    funext f
    let g : ↥(codimensionOneFaces e) := ⟨f.val, hEq ▸ f.property⟩
    exact (hLabel f.val f.property _ _).mp (congrFun h g)
  · intro h
    funext g
    let f : ↥(codimOneFaces e) := ⟨g.val, hEq.symm ▸ g.property⟩
    exact (hLabel f.val f.property _ _).mpr (congrFun h f)

/-- The density used by the deletion wrapper is the coarse conditional
mean when both labelings have the same fibers and the signal is the
indicator of the corresponding atom. -/
theorem codimensionOneLabels_mean_eq_faceApproximation (D : PartiteAtomTests q n)
    (P : BooleanFacePartitions q n) (e : Finset (Fin q))
    (hLabel : ∀ f ∈ codimOneFaces e, ∀ u v : f → Fin n,
      D.classify f u = D.classify f v ↔ faceLabel P f u = faceLabel P f v)
    (a : (e → Fin n) → ℝ) (t : e → Fin n) :
    finiteFiberMean univ (fun s => codimensionOneLabels (partiteFaceSignature D e s))
      a (codimensionOneLabels (partiteFaceSignature D e t)) = faceApproximation P e a t :=
  finiteFiberMean_relabel univ _ _ a t
    (fun s _ => codimensionOneLabels_signature_eq_iff D P e hLabel s t)

end LabelCoding

end AntiRamsey
