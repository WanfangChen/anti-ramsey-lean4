import AntiRamsey.PartiteRemoval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite deletion argument after the good-atom counting step in
Tao's partite hypergraph removal proof. -/

namespace AntiRamsey

open Finset

variable {q n : ℕ}

/-- Restrict a tuple on an edge to a subface. -/
def restrictFaceTuple {f e : Finset (Fin q)} (h : f ⊆ e) (t : e → Fin n) : f → Fin n :=
  fun i => t ⟨i.val, h i.property⟩

private theorem restrictFaceTuple_full {f e : Finset (Fin q)} (h : f ⊆ e) (x : Fin q → Fin n) :
    restrictFaceTuple h (fun i : e => x i.val) = (fun i : f => x i.val) := rfl

/-- Tuples on a face which restrict to a given family of tuples on a
smaller face. -/
noncomputable def liftFaceTuples {f e : Finset (Fin q)} (h : f ⊆ e)
    (S : Finset (f → Fin n)) : Finset (e → Fin n) := by
  classical
  exact univ.filter fun t => restrictFaceTuple h t ∈ S

@[simp] theorem mem_liftFaceTuples {f e : Finset (Fin q)} (h : f ⊆ e)
    (S : Finset (f → Fin n)) (t : e → Fin n) :
    t ∈ liftFaceTuples h S ↔ restrictFaceTuple h t ∈ S := by
  classical
  simp [liftFaceTuples]

theorem card_liftFaceTuples_le {f e : Finset (Fin q)} (h : f ⊆ e)
    (S : Finset (f → Fin n)) :
    (liftFaceTuples h S).card ≤ S.card * n^(e.card - f.card) := by
  let encode (t : ↥(liftFaceTuples h S)) : ↥S × (↥(e \ f) → Fin n) :=
    (⟨restrictFaceTuple h t.val, (mem_liftFaceTuples h S t.val).mp t.property⟩,
      restrictFaceTuple sdiff_subset t.val)
  have hinj : Function.Injective encode := by
    intro t u heq
    apply Subtype.ext
    funext i
    by_cases hf : i.val ∈ f
    · exact congrFun (congrArg (fun p : ↥S × (↥(e \ f) → Fin n) => p.1.val) heq) ⟨i.val, hf⟩
    · exact congrFun (congrArg (fun p : ↥S × (↥(e \ f) → Fin n) => p.2) heq)
        ⟨i.val, mem_sdiff.mpr ⟨i.property, hf⟩⟩
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    card_sdiff_of_subset h] using Fintype.card_le_of_injective encode hinj

def faceClosure (F : Hypergraph (Fin q)) : Hypergraph (Fin q) :=
  F.biUnion powerset

@[simp] theorem mem_faceClosure {F : Hypergraph (Fin q)} {f : Finset (Fin q)} :
    f ∈ faceClosure F ↔ ∃ e ∈ F, f ⊆ e := by
  simp [faceClosure]

/-- A finite partition for each coordinate face, and an acceptance test
which depends only on the labels of the face and its subfaces. -/
structure PartiteAtomTests (q n : ℕ) where
  labels : ℕ
  classify : (e : Finset (Fin q)) → (e → Fin n) → Fin labels
  good : (e : Finset (Fin q)) → (↥e.powerset → Fin labels) → Prop

def partiteFaceSignature (D : PartiteAtomTests q n) (e : Finset (Fin q)) (t : e → Fin n) :
    ↥e.powerset → Fin D.labels :=
  fun f => D.classify f.val (restrictFaceTuple (mem_powerset.mp f.property) t)

def partiteFaceGood (D : PartiteAtomTests q n) (e : Finset (Fin q)) (t : e → Fin n) : Prop :=
  D.good e (partiteFaceSignature D e t)

/-- At maximal faces, only the permitted edge tuples need to satisfy the
test outside a small exceptional set. At proper faces, test every tuple. -/
noncomputable def badPartiteFaceTuples (F : Hypergraph (Fin q)) (A : PartiteEdges q n)
    (D : PartiteAtomTests q n) (f : Finset (Fin q)) : Finset (f → Fin n) := by
  classical
  exact (if f ∈ F then A f else univ).filter fun t => ¬ partiteFaceGood D f t

/-- Size of the coarse atom containing the full configuration represented
by x, intersected with all top edge constraints. -/
noncomputable def partiteAtomCount (F : Hypergraph (Fin q)) (A : PartiteEdges q n)
    (D : PartiteAtomTests q n) (x : Fin q → Fin n) : ℕ := by
  classical
  exact (univ.filter fun y : Fin q → Fin n =>
    (∀ e ∈ F, (fun i : e => y i.val) ∈ A e) ∧
      ∀ f ∈ faceClosure F, D.classify f (fun i : f => y i.val) =
        D.classify f (fun i : f => x i.val)).card

theorem partiteAtomCount_le_transversalCount (F : Hypergraph (Fin q))
    (A : PartiteEdges q n) (D : PartiteAtomTests q n) (x : Fin q → Fin n) :
    partiteAtomCount F A D x ≤ transversalCount F A := by
  classical
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.1⟩

/-- The qualitative finite output of strong regularity, the size
estimate on bad atoms, and the good-atom counting lemma. -/
def PartiteGoodAtomTheorem (r : ℕ) : Prop :=
  ∀ q (F : Hypergraph (Fin q)), Uniform r F → ∀ σ : ℝ, 0 < σ →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ A : PartiteEdges q n,
      ∃ D : PartiteAtomTests q n,
        (∀ f ∈ faceClosure F,
          ((badPartiteFaceTuples F A D f).card : ℝ) ≤ σ * (n : ℝ)^f.card) ∧
        ∀ x : Fin q → Fin n,
          (∀ e ∈ F, (fun i : e => x i.val) ∈ A e) →
          (∀ f ∈ faceClosure F, partiteFaceGood D f (fun i : f => x i.val)) →
          c * (n : ℝ)^q ≤ (partiteAtomCount F A D x : ℝ)

noncomputable def discardBadPartiteFaces (A : PartiteEdges q n) (D : PartiteAtomTests q n) :
    PartiteEdges q n := by
  classical
  exact fun e => (A e).filter fun t =>
    ∀ f : ↥e.powerset, partiteFaceGood D f.val (restrictFaceTuple (mem_powerset.mp f.property) t)

private theorem discardBadPartiteFaces_subset (A : PartiteEdges q n) (D : PartiteAtomTests q n)
    (e : Finset (Fin q)) :
    discardBadPartiteFaces A D e ⊆ A e := by
  classical
  exact filter_subset _ _

theorem card_discardBadPartiteFaces_le {r : ℕ} (F : Hypergraph (Fin q)) (hF : Uniform r F)
    (A : PartiteEdges q n) (D : PartiteAtomTests q n) (σ : ℝ) (hσ : 0 ≤ σ)
    (hbad : ∀ f ∈ faceClosure F,
      ((badPartiteFaceTuples F A D f).card : ℝ) ≤ σ * (n : ℝ)^f.card)
    (e : Finset (Fin q)) (he : e ∈ F) :
    ((A e \ discardBadPartiteFaces A D e).card : ℝ) ≤
      ((2 : ℕ)^q : ℝ) * (σ * (n : ℝ)^r) := by
  classical
  let lifted (f : ↥e.powerset) :=
    liftFaceTuples (mem_powerset.mp f.property) (badPartiteFaceTuples F A D f.val)
  let removed := A e \ discardBadPartiteFaces A D e
  let allLifted := e.powerset.attach.biUnion lifted
  have hE : removed ⊆ allLifted := by
    intro t ht
    obtain ⟨htA, htNo⟩ := mem_sdiff.mp ht
    have hn : ¬ ∀ f : ↥e.powerset,
        partiteFaceGood D f.val (restrictFaceTuple (mem_powerset.mp f.property) t) :=
      fun h => htNo (mem_filter.mpr ⟨htA, h⟩)
    push_neg at hn
    obtain ⟨f, hf⟩ := hn
    refine mem_biUnion.mpr ⟨f, mem_attach _ _, (mem_liftFaceTuples _ _ _).mpr ?_⟩
    apply mem_filter.mpr
    refine ⟨?_, hf⟩
    by_cases hfF : f.val ∈ F
    · rw [if_pos hfF]
      have heq : f.val = e := eq_of_subset_of_card_le (mem_powerset.mp f.property)
        (by rw [hF e he, hF f.val hfF])
      have hrestrict (g : Finset (Fin q)) (hg : g = e) (h : g ⊆ e) :
          restrictFaceTuple h t ∈ A g := by
        subst g
        exact htA
      exact hrestrict f.val heq _
    · rw [if_neg hfF]
      exact mem_univ _
  have hcost (f : ↥e.powerset) : ((lifted f).card : ℝ) ≤ σ * (n : ℝ)^r := by
    have hf := mem_powerset.mp f.property
    have h₀ : ((lifted f).card : ℝ) ≤
        ((badPartiteFaceTuples F A D f.val).card : ℝ) * (n : ℝ)^(e.card - f.val.card) := by
      exact_mod_cast card_liftFaceTuples_le hf (badPartiteFaceTuples F A D f.val)
    calc
      _ ≤ _ := h₀
      _ ≤ (σ * (n : ℝ)^f.val.card) * (n : ℝ)^(e.card - f.val.card) :=
        mul_le_mul_of_nonneg_right (hbad _ (mem_faceClosure.mpr ⟨e, he, hf⟩)) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (card_le_card hf), hF e he]
  have hsum : (allLifted.card : ℝ) ≤ ∑ f ∈ e.powerset.attach, ((lifted f).card : ℝ) := by
    exact_mod_cast card_biUnion_le (s := e.powerset.attach) (t := lifted)
  have hNum : ((e.powerset.attach.card : ℕ) : ℝ) ≤ ((2 : ℕ)^q : ℝ) := by
    have hcard : e.card ≤ q := by simpa only [Fintype.card_fin] using card_le_univ e
    rw [card_attach, card_powerset]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hcard
  calc
    _ ≤ (allLifted.card : ℝ) := by exact_mod_cast card_le_card hE
    _ ≤ ∑ f ∈ e.powerset.attach, ((lifted f).card : ℝ) := hsum
    _ ≤ ∑ _ ∈ e.powerset.attach, σ * (n : ℝ)^r := Finset.sum_le_sum fun f _ => hcost f
    _ = (e.powerset.attach.card : ℝ) * (σ * (n : ℝ)^r) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hNum (by positivity)

theorem partiteHypergraphRemoval_of_good_atoms {r : ℕ} (hAtom : PartiteGoodAtomTheorem r) :
    PartiteHypergraphRemoval r := by
  classical
  intro q F hF γ hγ
  let σ := γ / ((2 : ℕ)^q : ℝ)
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨c, hc, N, hN⟩ := hAtom q F hF σ hσ
  refine ⟨c / 2, by positivity, max 1 N, ?_⟩
  intro n hn A hsmall
  obtain ⟨D, hbad, hcount⟩ := hN n (by omega) A
  refine ⟨discardBadPartiteFaces A D, ?_, ?_⟩
  · by_contra hnz
    have hp : 0 < transversalCount F (discardBadPartiteFaces A D) := Nat.pos_of_ne_zero hnz
    obtain ⟨x, hx⟩ := card_pos.mp hp
    have hxB := (mem_filter.mp hx).2
    have hxA (e : Finset (Fin q)) (he : e ∈ F) : (fun i : e => x i.val) ∈ A e :=
      discardBadPartiteFaces_subset A D e (hxB e he)
    have hxG (f : Finset (Fin q)) (hf : f ∈ faceClosure F) :
        partiteFaceGood D f (fun i : f => x i.val) := by
      obtain ⟨e, he, hfe⟩ := mem_faceClosure.mp hf
      have h : ∀ s : ↥e.powerset, partiteFaceGood D s.val
          (restrictFaceTuple (mem_powerset.mp s.property) (fun i : e => x i.val)) :=
        (mem_filter.mp (hxB e he)).2
      simpa only [restrictFaceTuple_full] using h ⟨f, mem_powerset.mpr hfe⟩
    have hupper : (partiteAtomCount F A D x : ℝ) ≤ (transversalCount F A : ℝ) := by
      exact_mod_cast partiteAtomCount_le_transversalCount F A D x
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpos : 0 < c * (n : ℝ)^q := by positivity
    have h := (hcount x hxA hxG).trans (hupper.trans hsmall)
    linarith only [h, hpos]
  · intro e he
    refine ⟨discardBadPartiteFaces_subset A D e, ?_⟩
    have h := card_discardBadPartiteFaces_le F hF A D σ hσ.le hbad e he
    calc
      _ ≤ _ := h
      _ = γ * (n : ℝ)^r := by
        rw [← mul_assoc]
        congr 1
        unfold σ
        exact mul_div_cancel₀ γ (by positivity)

section FiniteAtoms

variable {T K : Type*} [DecidableEq K]

private theorem card_classes {S U : Finset T} (hS : S ⊆ U) (key : T → K)
    (test : K → Prop) [DecidablePred test] :
    (S.filter fun t => test (key t)).card =
      ∑ k ∈ (U.image key).filter test, (S.filter fun t => key t = k).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨hx, mem_image_of_mem _ (hS hx), ht⟩
  · rintro ⟨hx, _, ht⟩
    exact ⟨hx, ht⟩

private theorem sum_fiber_cards_le (U : Finset T) (key : T → K) (KS : Finset K) :
    (∑ k ∈ KS, ((U.filter fun t => key t = k).card : ℝ)) ≤ (U.card : ℝ) := by
  have hsum := sum_card_fiberwise_eq_card_filter U KS key
  rw [← Nat.cast_sum, hsum]
  exact_mod_cast card_filter_le U (fun t => key t ∈ KS)

/-- Small conditional density classes discard few points of the selected
atom. The density denominator is the whole corresponding boundary cell. -/
theorem card_lowDensityBoundary_le {S U : Finset T} (hS : S ⊆ U) (key : T → K)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((S.filter fun t =>
      ((S.filter fun u => key u = key t).card : ℝ) <
        ρ * ((U.filter fun u => key u = key t).card : ℝ)).card : ℝ) ≤ ρ * (U.card : ℝ) := by
  classical
  let thin (k : K) := ((S.filter fun t => key t = k).card : ℝ) <
    ρ * ((U.filter fun t => key t = k).card : ℝ)
  let keys := (U.image key).filter thin
  show ((S.filter fun t => thin (key t)).card : ℝ) ≤ _
  rw [card_classes hS key thin, Nat.cast_sum]
  calc
    _ ≤ ∑ k ∈ keys, ρ * ((U.filter fun t => key t = k).card : ℝ) := by
      exact Finset.sum_le_sum fun k hk => (mem_filter.mp hk).2.le
    _ = ρ * ∑ k ∈ keys, ((U.filter fun t => key t = k).card : ℝ) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_fiber_cards_le U key keys) hρ

/-- Boundary cells with excessive average squared error discard at most
the total energy divided by the error threshold. -/
theorem card_highEnergyBoundary_le (U : Finset T) (key : T → K) (w : T → ℝ)
    (hw : ∀ t ∈ U, 0 ≤ w t) (τ : ℝ) (hτ : 0 < τ) :
    ((U.filter fun t =>
      τ * ((U.filter fun u => key u = key t).card : ℝ) <
        ∑ u ∈ U.filter (fun u => key u = key t), w u).card : ℝ) ≤
      (∑ u ∈ U, w u) / τ := by
  classical
  let heavy (k : K) := τ * ((U.filter fun t => key t = k).card : ℝ) <
    ∑ u ∈ U.filter (fun u => key u = k), w u
  let keys := (U.image key).filter heavy
  show ((U.filter fun t => heavy (key t)).card : ℝ) ≤ _
  rw [card_classes (Subset.refl U) key heavy, Nat.cast_sum]
  apply (le_div_iff₀ hτ).mpr
  rw [mul_comm, mul_sum]
  calc
    _ ≤ ∑ k ∈ keys, ∑ u ∈ U.filter (fun u => key u = k), w u := by
      exact Finset.sum_le_sum fun k hk => (mem_filter.mp hk).2.le
    _ = ∑ u ∈ U.filter (fun u => key u ∈ keys), w u :=
      sum_fiberwise_eq_sum_filter U keys key w
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u hu _ => hw u hu)

end FiniteAtoms

section LocalEnergy

variable {T K L C : Type*} [DecidableEq T] [DecidableEq K] [DecidableEq L] [DecidableEq C]

/-- The conditional density and squared error can use different boundary partitions. -/
def taoGoodBoundaryKeys (U S : Finset T) (densityKey : T → K) (errorKey : T → L)
    (atom : T → C) (w : C → T → ℝ) (ρ τ : ℝ) (k : K) (l : L) (c : C) : Prop :=
  ρ * ((U.filter fun t => densityKey t = k).card : ℝ) ≤
      ((S.filter fun t => atom t = c ∧ densityKey t = k).card : ℝ) ∧
    (∑ t ∈ U.filter (fun t => errorKey t = l), w c t) ≤
      τ * ((U.filter fun t => errorKey t = l).card : ℝ)

/-- Test a boundary cell using its conditional atom density and the
average squared error of its atom. -/
def taoGoodBoundary (U S : Finset T) (key : T → K) (atom : T → C) (w : C → T → ℝ)
    (ρ τ : ℝ) (k : K) (c : C) : Prop :=
  taoGoodBoundaryKeys U S key key atom w ρ τ k k c

noncomputable def badTaoBoundaryKeys (U S : Finset T) (densityKey : T → K)
    (errorKey : T → L) (atom : T → C) (w : C → T → ℝ) (ρ τ : ℝ) : Finset T := by
  classical
  exact S.filter fun t => ¬
    taoGoodBoundaryKeys U S densityKey errorKey atom w ρ τ (densityKey t) (errorKey t) (atom t)

noncomputable def badTaoBoundary (U S : Finset T) (key : T → K) (atom : T → C)
    (w : C → T → ℝ) (ρ τ : ℝ) : Finset T := by
  classical
  exact S.filter fun t => ¬ taoGoodBoundary U S key atom w ρ τ (key t) (atom t)

/-- Sum the density and energy exceptions over all active coarse atom labels. -/
theorem card_badTaoBoundaryKeys_le (U S : Finset T) (hSU : S ⊆ U)
    (densityKey : T → K) (errorKey : T → L)
    (atom : T → C) (labels : Finset C) (hlabels : ∀ t ∈ S, atom t ∈ labels)
    (w : C → T → ℝ) (ρ τ E : ℝ) (hρ : 0 ≤ ρ) (hτ : 0 < τ)
    (hwn : ∀ c ∈ labels, ∀ t ∈ U, 0 ≤ w c t)
    (hwe : ∀ c ∈ labels, ∑ t ∈ U, w c t ≤ E) :
    ((badTaoBoundaryKeys U S densityKey errorKey atom w ρ τ).card : ℝ) ≤
      (labels.card : ℝ) * (ρ * (U.card : ℝ) + E / τ) := by
  classical
  let W (c : C) := S.filter fun t => atom t = c
  let thin (c : C) := (W c).filter fun t =>
    ((W c).filter fun u => densityKey u = densityKey t).card <
      ρ * ((U.filter fun u => densityKey u = densityKey t).card : ℝ)
  let heavy (c : C) := U.filter fun t =>
    τ * ((U.filter fun u => errorKey u = errorKey t).card : ℝ) <
      ∑ u ∈ U.filter (fun u => errorKey u = errorKey t), w c u
  let covered := labels.biUnion fun c => thin c ∪ heavy c
  have hCover : badTaoBoundaryKeys U S densityKey errorKey atom w ρ τ ⊆ covered := by
    intro t ht
    obtain ⟨htS, htBad⟩ := mem_filter.mp ht
    refine mem_biUnion.mpr ⟨atom t, hlabels t htS, ?_⟩
    unfold taoGoodBoundaryKeys at htBad
    rw [← filter_filter] at htBad
    rcases not_and_or.mp htBad with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨htS, rfl⟩, lt_of_not_ge h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hSU htS, lt_of_not_ge h⟩)
  have hThin (c : C) : ((thin c).card : ℝ) ≤ ρ * (U.card : ℝ) :=
    card_lowDensityBoundary_le ((filter_subset _ _).trans hSU) densityKey ρ hρ
  have hHeavy (c : C) (hc : c ∈ labels) : ((heavy c).card : ℝ) ≤ E / τ :=
    (card_highEnergyBoundary_le U errorKey (w c) (hwn c hc) τ hτ).trans
      (div_le_div_of_nonneg_right (hwe c hc) hτ.le)
  have hSum : (covered.card : ℝ) ≤ ∑ c ∈ labels, ((thin c ∪ heavy c).card : ℝ) := by
    exact_mod_cast card_biUnion_le (s := labels) (t := fun c => thin c ∪ heavy c)
  calc
    _ ≤ (covered.card : ℝ) := by exact_mod_cast card_le_card hCover
    _ ≤ _ := hSum
    _ ≤ ∑ _ ∈ labels, (ρ * (U.card : ℝ) + E / τ) := by
      apply Finset.sum_le_sum
      intro c hc
      have h : ((thin c ∪ heavy c).card : ℝ) ≤ ((thin c).card : ℝ) + ((heavy c).card : ℝ) := by
        exact_mod_cast card_union_le (thin c) (heavy c)
      exact h.trans (add_le_add (hThin c) (hHeavy c hc))
    _ = _ := by simp [nsmul_eq_mul]

/-- Bad-atom estimate when both tests use the same boundary partition. -/
theorem card_badTaoBoundary_le (U S : Finset T) (hSU : S ⊆ U) (key : T → K)
    (atom : T → C) (labels : Finset C) (hlabels : ∀ t ∈ S, atom t ∈ labels)
    (w : C → T → ℝ) (ρ τ E : ℝ) (hρ : 0 ≤ ρ) (hτ : 0 < τ)
    (hwn : ∀ c ∈ labels, ∀ t ∈ U, 0 ≤ w c t)
    (hwe : ∀ c ∈ labels, ∑ t ∈ U, w c t ≤ E) :
    ((badTaoBoundary U S key atom w ρ τ).card : ℝ) ≤
      (labels.card : ℝ) * (ρ * (U.card : ℝ) + E / τ) :=
  card_badTaoBoundaryKeys_le U S hSU key key atom labels hlabels w ρ τ E hρ hτ hwn hwe

end LocalEnergy

structure PartiteEnergyAtoms (q n : ℕ) where
  labels : ℕ
  classify : (e : Finset (Fin q)) → (e → Fin n) → Fin labels
  activeLabels : Finset (Fin q) → Finset (Fin labels)
  minDensity : Finset (Fin q) → ℝ
  maxMeanError : Finset (Fin q) → ℝ
  energyBound : Finset (Fin q) → ℝ
  sqError : (e : Finset (Fin q)) → Fin labels → (e → Fin n) → ℝ

noncomputable def candidatesOnFace (F : Hypergraph (Fin q)) (A : PartiteEdges q n)
    (e : Finset (Fin q)) : Finset (e → Fin n) := by
  classical
  exact if e ∈ F then A e else univ

def boundaryLabels {e : Finset (Fin q)} {k : ℕ} (sig : ↥e.powerset → Fin k) :
    ↥(e.powerset.erase e) → Fin k :=
  fun f => sig ⟨f.val, (mem_erase.mp f.property).2⟩

def ownLabel {e : Finset (Fin q)} {k : ℕ} (sig : ↥e.powerset → Fin k) : Fin k :=
  sig ⟨e, mem_powerset.mpr (Subset.refl _)⟩

/-- The proper faces obtained by omitting exactly one coordinate. -/
def codimensionOneFaces (e : Finset (Fin q)) : Finset (Finset (Fin q)) :=
  e.powerset.filter fun f => f.card + 1 = e.card

/-- Restrict a signature to the codimension-one faces used by the density test. -/
def codimensionOneLabels {e : Finset (Fin q)} {k : ℕ} (sig : ↥e.powerset → Fin k) :
    ↥(codimensionOneFaces e) → Fin k :=
  fun f => sig ⟨f.val, (mem_filter.mp f.property).1⟩

def PartiteEnergyAtoms.tests (D : PartiteEnergyAtoms q n) (F : Hypergraph (Fin q))
    (A : PartiteEdges q n) : PartiteAtomTests q n where
  labels := D.labels
  classify := D.classify
  good e sig := taoGoodBoundary univ (candidatesOnFace F A e)
    (fun t => boundaryLabels (partiteFaceSignature
      ⟨D.labels, D.classify, fun _ _ => True⟩ e t))
    (D.classify e) (D.sqError e) (D.minDensity e) (D.maxMeanError e)
    (boundaryLabels sig) (ownLabel sig)

/-- Test density on the codimension-one boundary and average the squared
fine-minus-coarse error over the cell of all proper faces. -/
def PartiteEnergyAtoms.twoBoundaryTests (D : PartiteEnergyAtoms q n)
    (F : Hypergraph (Fin q)) (A : PartiteEdges q n) : PartiteAtomTests q n where
  labels := D.labels
  classify := D.classify
  good e sig := taoGoodBoundaryKeys univ (candidatesOnFace F A e)
    (fun t => codimensionOneLabels (partiteFaceSignature (D.tests F A) e t))
    (fun t => boundaryLabels (partiteFaceSignature (D.tests F A) e t))
    (D.classify e) (D.sqError e) (D.minDensity e) (D.maxMeanError e)
    (codimensionOneLabels sig) (boundaryLabels sig) (ownLabel sig)

theorem ownLabel_signature (D : PartiteAtomTests q n)
    (e : Finset (Fin q)) (t : e → Fin n) :
    ownLabel (partiteFaceSignature D e t) = D.classify e t := rfl

/-- Derive the small exceptional sets from conditional density thresholds
and per-atom squared error bounds. -/
theorem badPartiteFaceTuples_le_of_energy (F : Hypergraph (Fin q)) (A : PartiteEdges q n)
    (D : PartiteEnergyAtoms q n) (e : Finset (Fin q))
    (hρ : 0 ≤ D.minDensity e) (hτ : 0 < D.maxMeanError e)
    (hactive : ∀ t : e → Fin n, D.classify e t ∈ D.activeLabels e)
    (hnonneg : ∀ c ∈ D.activeLabels e, ∀ t : e → Fin n, 0 ≤ D.sqError e c t)
    (henergy : ∀ c ∈ D.activeLabels e, ∑ t : e → Fin n, D.sqError e c t ≤
      D.energyBound e * (n : ℝ)^e.card) :
    ((badPartiteFaceTuples F A (D.tests F A) e).card : ℝ) ≤
      ((D.activeLabels e).card : ℝ) * (D.minDensity e + D.energyBound e / D.maxMeanError e) *
        (n : ℝ)^e.card := by
  classical
  let key (t : e → Fin n) := boundaryLabels (partiteFaceSignature (D.tests F A) e t)
  have h := card_badTaoBoundary_le (univ : Finset (e → Fin n)) (candidatesOnFace F A e)
    (subset_univ _) key (D.classify e) (D.activeLabels e) (fun t _ => hactive t) (D.sqError e)
      (D.minDensity e) (D.maxMeanError e) (D.energyBound e * (n : ℝ)^e.card) hρ hτ
      (fun c hc t _ => hnonneg c hc t) henergy
  have hRej :
      ((badPartiteFaceTuples F A (D.tests F A) e).card : ℝ) ≤
        ((D.activeLabels e).card : ℝ) * (D.minDensity e * (n : ℝ)^e.card +
          (D.energyBound e * (n : ℝ)^e.card) / D.maxMeanError e) := by
    simpa only [key, candidatesOnFace, badTaoBoundary, badPartiteFaceTuples, partiteFaceGood, PartiteEnergyAtoms.tests,
      ownLabel_signature, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] using h
  exact hRej.trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- Bad face tuples are few even when the two tests use different boundaries. -/
theorem badPartiteFaceTuples_le_of_two_boundary_energy (F : Hypergraph (Fin q))
    (A : PartiteEdges q n) (D : PartiteEnergyAtoms q n) (e : Finset (Fin q))
    (hρ : 0 ≤ D.minDensity e) (hτ : 0 < D.maxMeanError e)
    (hactive : ∀ t : e → Fin n, D.classify e t ∈ D.activeLabels e)
    (hnonneg : ∀ c ∈ D.activeLabels e, ∀ t : e → Fin n, 0 ≤ D.sqError e c t)
    (henergy : ∀ c ∈ D.activeLabels e, ∑ t : e → Fin n, D.sqError e c t ≤
      D.energyBound e * (n : ℝ)^e.card) :
    ((badPartiteFaceTuples F A (D.twoBoundaryTests F A) e).card : ℝ) ≤
      ((D.activeLabels e).card : ℝ) * (D.minDensity e + D.energyBound e / D.maxMeanError e) *
        (n : ℝ)^e.card := by
  classical
  let densityKey (t : e → Fin n) :=
    codimensionOneLabels (partiteFaceSignature (D.tests F A) e t)
  let errorKey (t : e → Fin n) :=
    boundaryLabels (partiteFaceSignature (D.tests F A) e t)
  have h := card_badTaoBoundaryKeys_le (univ : Finset (e → Fin n)) (candidatesOnFace F A e)
    (subset_univ _) densityKey errorKey (D.classify e) (D.activeLabels e)
    (fun t _ => hactive t) (D.sqError e)
    (D.minDensity e) (D.maxMeanError e) (D.energyBound e * (n : ℝ)^e.card) hρ hτ
    (fun c hc t _ => hnonneg c hc t) henergy
  have hRej :
      ((badPartiteFaceTuples F A (D.twoBoundaryTests F A) e).card : ℝ) ≤
        ((D.activeLabels e).card : ℝ) * (D.minDensity e * (n : ℝ)^e.card +
          (D.energyBound e * (n : ℝ)^e.card) / D.maxMeanError e) := by
    simpa only [densityKey, errorKey, candidatesOnFace, badTaoBoundaryKeys, badPartiteFaceTuples,
      partiteFaceGood, PartiteEnergyAtoms.twoBoundaryTests, PartiteEnergyAtoms.tests,
      ownLabel_signature, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe,
      Nat.cast_pow] using h
  exact hRej.trans_eq (by ring)

/-- An explicit form of the regularity/counting input. The energy estimates
concern the fine-minus-coarse conditional expectations, while the final
estimate is the count of a good atom. -/
def PartiteEnergyCountingTheorem (r : ℕ) : Prop :=
  ∀ q (F : Hypergraph (Fin q)), Uniform r F → ∀ σ : ℝ, 0 < σ →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ A : PartiteEdges q n,
      ∃ D : PartiteEnergyAtoms q n,
        (∀ e ∈ faceClosure F,
          0 ≤ D.minDensity e ∧ 0 < D.maxMeanError e ∧
          (((D.activeLabels e).card : ℝ) *
            (D.minDensity e + D.energyBound e / D.maxMeanError e) ≤ σ) ∧
          (∀ t : e → Fin n, D.classify e t ∈ D.activeLabels e) ∧
          (∀ z ∈ D.activeLabels e, ∀ t : e → Fin n, 0 ≤ D.sqError e z t) ∧
          ∀ z ∈ D.activeLabels e, ∑ t : e → Fin n, D.sqError e z t ≤
            D.energyBound e * (n : ℝ)^e.card) ∧
        ∀ x : Fin q → Fin n,
          (∀ e ∈ F, (fun i : e => x i.val) ∈ A e) →
          (∀ f ∈ faceClosure F, partiteFaceGood (D.tests F A) f (fun i : f => x i.val)) →
          c * (n : ℝ)^q ≤ (partiteAtomCount F A (D.tests F A) x : ℝ)

theorem partiteGoodAtomTheorem_of_energy_counting {r : ℕ}
    (hEnergy : PartiteEnergyCountingTheorem r) : PartiteGoodAtomTheorem r := by
  intro q F hF σ hσ
  obtain ⟨c, hc, N, hN⟩ := hEnergy q F hF σ hσ
  refine ⟨c, hc, N, ?_⟩
  intro n hn A
  obtain ⟨D, hE, hcount⟩ := hN n hn A
  refine ⟨D.tests F A, ?_, hcount⟩
  intro f hf
  obtain ⟨hρ, hτ, hscale, hactive, hnn, hbudget⟩ := hE f hf
  exact (badPartiteFaceTuples_le_of_energy F A D f hρ hτ hactive hnn hbudget).trans
    (mul_le_mul_of_nonneg_right hscale (by positivity))

theorem partiteHypergraphRemoval_of_energy_counting {r : ℕ}
    (hEnergy : PartiteEnergyCountingTheorem r) : PartiteHypergraphRemoval r :=
  partiteHypergraphRemoval_of_good_atoms (partiteGoodAtomTheorem_of_energy_counting hEnergy)

theorem hypergraphRemoval_of_energy_counting {r : ℕ}
    (hEnergy : PartiteEnergyCountingTheorem r) : HypergraphRemoval r :=
  hypergraphRemoval_of_partite (partiteHypergraphRemoval_of_energy_counting hEnergy)

section CountingStep

variable {X Y : Type*}

/-- Freeze the outside coordinates, bound every resulting correlation,
and add the bounds. -/
theorem tao_discrepancy_sum_le (S : Finset X) (T : Finset Y) (W : X → Y → ℝ)
    (c : X → ℝ) (δ : ℝ) (h : ∀ y ∈ T, |∑ x ∈ S, W x y * c x| ≤ δ) :
    |∑ x ∈ S, (∑ y ∈ T, W x y) * c x| ≤ (T.card : ℝ) * δ := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y ∈ T, |∑ x ∈ S, W x y * c x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T, δ := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- The square of the completion mass is the sum over two completions
which share the fixed coordinates. -/
theorem tao_doubled_completion_sum (S : Finset X) (T : Finset Y) (U : X → Y → ℝ) :
    (∑ x ∈ S, (∑ y ∈ T, U x y)^2) =
      ∑ x ∈ S, ∑ p ∈ T ×ˢ T, U x p.1 * U x p.2 := by
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_two, Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]

/-- Control the fine-minus-coarse term by Cauchy–Schwarz. The weight U
can omit the other top-level constraints, so its doubled completion
sum involves lower-order faces. -/
theorem tao_energy_term_sq_le (S : Finset X) (T : Finset Y) (W U : X → Y → ℝ)
    (b : X → ℝ) (hW : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ W x y)
    (hWU : ∀ x ∈ S, ∀ y ∈ T, W x y ≤ U x y) :
    (∑ x ∈ S, (∑ y ∈ T, W x y) * b x)^2 ≤
      (∑ x ∈ S, b x ^ 2) * ∑ x ∈ S, ∑ p ∈ T ×ˢ T, U x p.1 * U x p.2 := by
  let f (x : X) := ∑ y ∈ T, W x y
  let g (x : X) := ∑ y ∈ T, U x y
  have h₀ (x : X) (hx : x ∈ S) : 0 ≤ f x := Finset.sum_nonneg (hW x hx)
  have hfg (x : X) (hx : x ∈ S) : f x ≤ g x := Finset.sum_le_sum (hWU x hx)
  have hfabs :
      |∑ x ∈ S, f x * b x| ≤ ∑ x ∈ S, g x * |b x| := by
    calc
      _ ≤ ∑ x ∈ S, |f x * b x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        rw [abs_mul, abs_of_nonneg (h₀ x hx)]
        exact mul_le_mul_of_nonneg_right (hfg x hx) (abs_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S g (fun x => |b x|)
  simp only [sq_abs] at hCS
  have hsq := (pow_le_pow_left₀ (abs_nonneg _) hfabs 2).trans hCS
  rw [sq_abs] at hsq
  rw [← tao_doubled_completion_sum]
  exact hsq.trans_eq (mul_comm _ _)

/-- The analytic step which removes one maximal face from the product.
The discrepancy term can be estimated by freezing the outside coordinates.
The product in the energy hypothesis is the one to which the lower-order
counting induction is applied. -/
theorem tao_counting_induction_step (S : Finset X) (T : Finset Y) (W U : X → Y → ℝ)
    (a b c : X → ℝ) (p M δ₀ δ₁ δ₂ : ℝ) (hp : 0 ≤ p) (hδ₂ : 0 ≤ δ₂)
    (hW : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ W x y)
    (hWU : ∀ x ∈ S, ∀ y ∈ T, W x y ≤ U x y)
    (hDecomp : ∀ x ∈ S, a x = p + b x + c x)
    (hMain : |(∑ x ∈ S, ∑ y ∈ T, W x y) - M| ≤ δ₀)
    (hDisc : |∑ x ∈ S, (∑ y ∈ T, W x y) * c x| ≤ δ₁)
    (hEnergy :
      (∑ x ∈ S, b x ^ 2) * (∑ x ∈ S, ∑ z ∈ T ×ˢ T, U x z.1 * U x z.2) ≤ δ₂^2) :
    |(∑ x ∈ S, (∑ y ∈ T, W x y) * a x) - p * M| ≤ p * δ₀ + δ₂ + δ₁ := by
  let weight (x : X) := ∑ y ∈ T, W x y
  let errB := ∑ x ∈ S, weight x * b x
  let errC := ∑ x ∈ S, weight x * c x
  have hB : |errB| ≤ δ₂ :=
    abs_le_of_sq_le_sq ((tao_energy_term_sq_le S T W U b hW hWU).trans hEnergy) hδ₂
  have hsplit :
      (∑ x ∈ S, weight x * a x) = (∑ x ∈ S, weight x) * p + errB + errC := by
    unfold errB errC
    rw [Finset.sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hDecomp x hx]
    ring
  change |(∑ x ∈ S, weight x * a x) - p * M| ≤ _
  rw [hsplit, show (∑ x ∈ S, weight x) * p + errB + errC - p * M =
    (p * ((∑ x ∈ S, weight x) - M) + errB) + errC by ring]
  calc
    _ ≤ |p * ((∑ x ∈ S, weight x) - M) + errB| + |errC| := abs_add_le _ _
    _ ≤ (|p * ((∑ x ∈ S, weight x) - M)| + |errB|) + |errC| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hp]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hMain hp) hB) hDisc

end CountingStep

section PartitionEnergy

variable {T K L : Type*} [DecidableEq K] [DecidableEq L]

/-- Conditional averaging over a finite partition, with value zero on
empty fibers. -/
noncomputable def finiteFiberMean (S : Finset T) (key : T → K) (a : T → ℝ) (k : K) : ℝ :=
  (∑ t ∈ S.filter (fun t => key t = k), a t) / ((S.filter fun t => key t = k).card : ℝ)

private theorem sum_fiberMean (S : Finset T) (key : T → K) (a : T → ℝ) (k : K) :
    (∑ t ∈ S.filter (fun t => key t = k), finiteFiberMean S key a (key t)) =
      ∑ t ∈ S.filter (fun t => key t = k), a t := by
  let H := S.filter (fun t => key t = k)
  have hConst : ∀ t ∈ H, finiteFiberMean S key a (key t) = finiteFiberMean S key a k := by
    intro t ht
    rw [(mem_filter.mp ht).2]
  have hSum : ∑ t ∈ H, finiteFiberMean S key a (key t) = ∑ _ ∈ H, finiteFiberMean S key a k :=
    Finset.sum_congr rfl hConst
  change (∑ t ∈ H, finiteFiberMean S key a (key t)) = ∑ t ∈ H, a t
  rw [hSum]
  by_cases h : H = ∅
  · simp [h]
  · have hc : (H.card : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
    simp only [sum_const, nsmul_eq_mul, finiteFiberMean]
    change (H.card : ℝ) * ((∑ t ∈ H, a t) / (H.card : ℝ)) = _
    exact mul_div_cancel₀ _ hc

/-- The residual after conditional averaging is orthogonal to functions
constant on the partition classes. -/
theorem finiteFiberMean_residual_orthogonal (S : Finset T) (key : T → K)
    (a : T → ℝ) (w : K → ℝ) :
    (∑ t ∈ S, (a t - finiteFiberMean S key a (key t)) * w (key t)) = 0 := by
  let term (t : T) := (a t - finiteFiberMean S key a (key t)) * w (key t)
  let keys := S.image key
  have hGroup : (∑ k ∈ keys, ∑ t ∈ S.filter (fun t => key t = k), term t) =
      ∑ t ∈ S, term t := by
    rw [sum_fiberwise_eq_sum_filter]
    have h : S.filter (fun t => key t ∈ keys) = S := by
      ext t
      simp only [mem_filter, and_iff_left_iff_imp]
      exact fun ht => mem_image_of_mem _ ht
    rw [h]
  change (∑ t ∈ S, term t) = _
  rw [← hGroup]
  apply Finset.sum_eq_zero
  intro k _
  have hConst (t : T) (ht : t ∈ S.filter (fun t => key t = k)) :
      term t = (a t - finiteFiberMean S key a (key t)) * w k := by
    dsimp only [term]
    rw [(mem_filter.mp ht).2]
  rw [Finset.sum_congr rfl hConst, ← Finset.sum_mul, sum_sub_distrib, sum_fiberMean, sub_self, zero_mul]

/-- Pythagoras for nested finite partitions. This is the energy identity
behind Tao's structural increment. -/
theorem finiteFiberMean_energy_refinement (S : Finset T) (fine : T → L) (coarseOf : L → K)
    (a : T → ℝ) :
    (∑ t ∈ S, finiteFiberMean S fine a (fine t) ^ 2) =
      (∑ t ∈ S, finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t)) ^ 2) +
      (∑ t ∈ S, (finiteFiberMean S fine a (fine t) -
        finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t))) ^ 2) := by
  let F (t : T) := finiteFiberMean S fine a (fine t)
  let C (t : T) := finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t))
  have hfine : (∑ t ∈ S, (a t - F t) * C t) = 0 :=
    finiteFiberMean_residual_orthogonal S fine a (fun k => finiteFiberMean S (coarseOf ∘ fine) a (coarseOf k))
  have hcoarse : (∑ t ∈ S, (a t - C t) * C t) = 0 :=
    finiteFiberMean_residual_orthogonal S (coarseOf ∘ fine) a (finiteFiberMean S (coarseOf ∘ fine) a)
  have hcross : (∑ t ∈ S, (F t - C t) * C t) = 0 := by
    have hEq : ∀ t : T, (F t - C t) * C t = (a t - C t) * C t - (a t - F t) * C t := by
      intro t
      ring
    simp_rw [hEq, sum_sub_distrib, hfine, hcoarse, sub_self]
  change (∑ t ∈ S, F t ^ 2) = (∑ t ∈ S, C t ^ 2) + ∑ t ∈ S, (F t - C t)^2
  have hEq : ∀ t : T, F t ^ 2 = C t ^ 2 + (F t - C t)^2 + 2 * ((F t - C t) * C t) := by
    intro t
    ring
  simp_rw [hEq, sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]

/-- A bounded test measurable on the refined partition converts a large
coarse residual correlation into a squared energy increment. -/
theorem finiteFiberMean_energy_increment (S : Finset T) (fine : T → L) (coarseOf : L → K)
    (a : T → ℝ) (w : L → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hw : ∀ t ∈ S, w (fine t)^2 ≤ 1)
    (hDisp : δ * (S.card : ℝ) ≤
      |∑ t ∈ S, (a t - finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t))) * w (fine t)|) :
    (∑ t ∈ S, finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t)) ^ 2) +
      δ^2 * (S.card : ℝ) ≤ ∑ t ∈ S, finiteFiberMean S fine a (fine t) ^ 2 := by
  let B (t : T) := finiteFiberMean S fine a (fine t) -
    finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t))
  have hFine := finiteFiberMean_residual_orthogonal S fine a w
  have hEq :
      (∑ t ∈ S, (a t - finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t))) * w (fine t)) =
        ∑ t ∈ S, B t * w (fine t) := by
    have hSplit (t : T) :
        (a t - finiteFiberMean S (coarseOf ∘ fine) a (coarseOf (fine t))) * w (fine t) =
          (a t - finiteFiberMean S fine a (fine t)) * w (fine t) + B t * w (fine t) := by
      dsimp only [B]
      ring
    simp_rw [hSplit, sum_add_distrib, hFine, zero_add]
  rw [hEq] at hDisp
  have hSize : ∑ t ∈ S, w (fine t)^2 ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum hw
      _ = _ := by simp [nsmul_eq_mul]
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq S B (fun t => w (fine t))
  have hSq := (pow_le_pow_left₀ (show 0 ≤ δ * (S.card : ℝ) by positivity) hDisp 2).trans
    ((le_of_eq (sq_abs _)).trans hCauchy)
  have hBound :
      (δ * (S.card : ℝ))^2 ≤ (∑ t ∈ S, B t^2) * (S.card : ℝ) :=
    hSq.trans (mul_le_mul_of_nonneg_left hSize (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [finiteFiberMean_energy_refinement S fine coarseOf a]
  change _ + δ^2 * (S.card : ℝ) ≤ _ + ∑ t ∈ S, B t^2
  refine add_le_add le_rfl ?_
  by_cases hS : S = ∅
  · simp [hS]
  · have hCard : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
    apply (mul_le_mul_iff_of_pos_right hCard).mp
    rw [show δ ^ 2 * (S.card : ℝ) * (S.card : ℝ) = (δ * (S.card : ℝ)) ^ 2 by ring]
    exact hBound

end PartitionEnergy

end AntiRamsey
