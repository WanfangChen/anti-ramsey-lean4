import AntiRamsey.TaoFrozenCut
import AntiRamsey.TaoBundleDoubling
import Mathlib.Tactic.Positivity

/-! Bounded bundle induction for the generalized counting lemma. -/

namespace AntiRamsey

open Finset
open scoped BigOperators

section CappedBundles

variable {J : Type} [DecidableEq J] {H : Finset (Finset J)}
variable {K : Type} [DecidableEq K]

/-- The order is the largest size of a face in the bundle. -/
def TaoBundle.order (B : TaoBundle H K) : ℕ := B.faces.sup Finset.card

theorem TaoBundle.face_card_le_order (B : TaoBundle H K) {f : Finset K} (hf : f ∈ B.faces) :
    f.card ≤ B.order := le_sup hf

theorem TaoBundle.exists_order_face (B : TaoBundle H K) (h : 0 < B.order) :
    ∃ f ∈ B.faces, f.card = B.order := by
  have hb : B.faces.Nonempty := by
    by_contra he
    have eq := not_nonempty_iff_eq_empty.mp he
    simp [TaoBundle.order,eq] at h
  obtain ⟨f,hf,he⟩ := Finset.exists_mem_eq_sup B.faces hb Finset.card
  exact ⟨f,hf,he.symm⟩

theorem TaoBundle.maximal_of_order (B : TaoBundle H K) (g : Finset K)
    (horder : g.card = B.order) : ∀ f ∈ B.faces, g ⊆ f → g = f := by
  intro f hf sub
  exact eq_of_subset_of_card_le sub ((B.face_card_le_order hf).trans_eq horder.symm)

private def maxBundleVertices (R N r : ℕ) : ℕ := 2^(R-r)*N

private def maxBundleFaces (R N : ℕ) : ℕ := 2^(2^R*N)

private theorem maxBundleVertices_antitone (R N : ℕ) {r s : ℕ} (h : r ≤ s) :
    maxBundleVertices R N s ≤ maxBundleVertices R N r := by
  unfold maxBundleVertices
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem doubled_cap (R N r s : ℕ) (h : s < r) (hr : r ≤ R) :
    2 * maxBundleVertices R N r ≤ maxBundleVertices R N s := by
  unfold maxBundleVertices
  rw [show 2*(2^(R-r)*N) = 2^((R-r)+1)*N by rw [pow_succ]; ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- All sampled bundles have an ambient size cap depending on their order.
At every drop in order the cap doubles, accommodating an independent copy
of the coordinates outside the fixed maximal face. -/
private structure CappedTaoBundle (H : Finset (Finset J)) (R N : ℕ) where
  K : Type
  decK : DecidableEq K
  finK : Fintype K
  B : @TaoBundle J _ H K decK
  order_le : B.order ≤ R
  size_le : @Fintype.card K finK ≤ maxBundleVertices R N B.order

private def CappedTaoBundle.faces {R N : ℕ} (s : CappedTaoBundle H R N) : Finset (Finset s.K) := by
  letI := s.decK
  exact s.B.faces

private def CappedTaoBundle.order {R N : ℕ} (s : CappedTaoBundle H R N) : ℕ := by
  letI := s.decK
  exact s.B.order

private def CappedTaoBundle.projection {R N : ℕ} (s : CappedTaoBundle H R N) : s.K → J := by
  letI := s.decK
  exact s.B.projection

private def CappedTaoBundle.fuel {R N : ℕ} (s : CappedTaoBundle H R N) : ℕ :=
  (maxBundleFaces R N + 1) * s.order +
    (@Finset.filter _ (fun f : Finset s.K => f.card = s.order) (fun _ => inferInstance)
      s.faces).card

private theorem cappedBundle_faces_le {R N : ℕ} (s : CappedTaoBundle H R N) :
    s.faces.card ≤ maxBundleFaces R N := by
  letI := s.decK
  letI := s.finK
  have h : s.faces ⊆ (univ : Finset s.K).powerset :=
    fun f _ => mem_powerset.mpr (subset_univ f)
  have hv : Fintype.card s.K ≤ 2^R*N :=
    s.size_le.trans (by simpa [maxBundleVertices] using
      maxBundleVertices_antitone R N (Nat.zero_le s.order))
  exact (card_le_card h).trans (by
    rw [card_powerset,card_univ]
    change _ ≤ 2^(2^R*N)
    exact Nat.pow_le_pow_right (by decide) hv)

private theorem cappedBundle_fuel_le {R N : ℕ} (s : CappedTaoBundle H R N) :
    s.fuel ≤ (maxBundleFaces R N + 1)*R + maxBundleFaces R N :=
  add_le_add (Nat.mul_le_mul_left _ s.order_le)
    ((card_filter_le _ _).trans (cappedBundle_faces_le s))

private theorem rank_delete_le (B : TaoBundle H K) (g : Finset K)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) :
    (B.deleteMax g maximal).order ≤ B.order := by
  apply Finset.sup_le
  intro f hf
  exact B.face_card_le_order (mem_erase.mp hf).2

private theorem rank_boundary_lt (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (hcard : g.card = B.order) (hpos : 0 < B.order) :
    (B.boundary g hg).order < B.order := by
  have h : (B.boundary g hg).order ≤ B.order-1 := by
    apply Finset.sup_le
    intro f hf
    obtain ⟨hne,hsub⟩ := mem_erase.mp hf
    have lt := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hsub) hne)
    omega
  omega

private def CappedTaoBundle.tail {R N : ℕ} (s : CappedTaoBundle H R N)
    (g : Finset s.K) (hg : g ∈ s.faces) (horder : g.card = s.order) :
    CappedTaoBundle H R N := by
  letI := s.decK
  letI := s.finK
  let maximal := s.B.maximal_of_order g horder
  have dec := rank_delete_le s.B g maximal
  exact ⟨s.K,s.decK,s.finK,s.B.deleteMax g maximal,dec.trans s.order_le,
    s.size_le.trans (maxBundleVertices_antitone R N dec)⟩

private def CappedTaoBundle.lowerBoundary {R N : ℕ} (s : CappedTaoBundle H R N)
    (g : Finset s.K) (hg : g ∈ s.faces) (horder : g.card = s.order) (hpos : 0 < s.order) :
    CappedTaoBundle H R N := by
  letI := s.decK
  letI := s.finK
  have dec := (rank_boundary_lt s.B g hg horder hpos).le
  exact ⟨s.K,s.decK,s.finK,s.B.boundary g hg,dec.trans s.order_le,
    s.size_le.trans (maxBundleVertices_antitone R N dec)⟩

private theorem rank_double_lt [Fintype K] (B : TaoBundle H K) (g : Finset K)
    (hcard : g.card = B.order) (hpos : 0 < B.order) :
    (B.doubleBelow g).order < B.order := by
  have h : (B.doubleBelow g).order ≤ B.order-1 := by
    apply Finset.sup_le
    intro f hf
    have lt := B.card_face_lt_of_mem_doubleBelow g hf
    omega
  omega

private def CappedTaoBundle.doubled {R N : ℕ} (s : CappedTaoBundle H R N)
    (g : Finset s.K) (horder : g.card = s.order) (hpos : 0 < s.order) :
    CappedTaoBundle H R N := by
  letI := s.decK
  letI := s.finK
  have dec := rank_double_lt s.B g horder hpos
  refine ⟨doubledCoordinate g,inferInstance,inferInstance,s.B.doubleBelow g,
    dec.le.trans s.order_le,?_⟩
  have hK : Fintype.card (doubledCoordinate g) ≤ 2 * Fintype.card s.K := by
    simp only [doubledCoordinate,Fintype.card_sum,Fintype.card_coe,card_compl]
    have hs := card_le_univ g
    omega
  exact (hK.trans (Nat.mul_le_mul_left 2 s.size_le)).trans (doubled_cap R N _ _ dec s.order_le)

private theorem CappedTaoBundle.tail_fuel_lt {R N : ℕ} (s : CappedTaoBundle H R N)
    (g : Finset s.K) (hg : g ∈ s.faces) (horder : g.card = s.order) :
    (s.tail g hg horder).fuel < s.fuel := by
  letI := s.decK
  letI := s.finK
  let maximal := s.B.maximal_of_order g horder
  have dec := rank_delete_le s.B g maximal
  let a := s.tail g hg horder
  have hcap : (a.faces.filter (fun f => f.card = a.order)).card ≤ maxBundleFaces R N :=
    (card_filter_le _ _).trans (cappedBundle_faces_le a)
  apply tao_counting_fuel_lt hcap
  rcases lt_or_eq_of_le dec with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq,?_⟩
    change ((s.faces.erase g).filter (fun f => f.card = (s.B.deleteMax g maximal).order)).card <
      (s.faces.filter (fun f => f.card = s.order)).card
    rw [heq,filter_erase]
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨hg,horder⟩)

private theorem CappedTaoBundle.boundary_fuel_lt {R N : ℕ} (s : CappedTaoBundle H R N)
    (g : Finset s.K) (hg : g ∈ s.faces) (horder : g.card = s.order) (hpos : 0 < s.order) :
    (s.lowerBoundary g hg horder hpos).fuel < s.fuel := by
  letI := s.decK
  letI := s.finK
  exact tao_counting_fuel_lt ((card_filter_le _ _).trans (cappedBundle_faces_le _))
    (Or.inl (rank_boundary_lt s.B g hg horder hpos))

private theorem CappedTaoBundle.double_fuel_lt {R N : ℕ} (s : CappedTaoBundle H R N)
    (g : Finset s.K) (horder : g.card = s.order) (hpos : 0 < s.order) :
    (s.doubled g horder hpos).fuel < s.fuel := by
  letI := s.decK
  letI := s.finK
  exact tao_counting_fuel_lt ((card_filter_le _ _).trans (cappedBundle_faces_le _))
    (Or.inl (rank_double_lt s.B g horder hpos))

end CappedBundles


section CountingLemma

variable {J K V : Type} [DecidableEq J] [DecidableEq K] [Fintype K]
variable [Fintype V] [Nonempty V] {H : Finset (Finset J)}

private noncomputable def taoDoubleFaceAssignments (π : K → J) (g : Finset K)
    (inj : Set.InjOn π ↑g) :
    (doubledCoordinate g → V) ≃ ((g.image π → V) × ((↥gᶜ → V) × (↥gᶜ → V))) where
  toFun a :=
    (taoFaceTuple π g (fun k => a (faceCopy g false k)),
      (fun j => a (.inr (.inl j)),fun j => a (.inr (.inr j))))
  invFun p :=
    doubleAssignment (fun j : g => p.1 ⟨π j.val,mem_image_of_mem π j.property⟩) p.2.1 p.2.2
  left_inv a := by
    funext i
    cases i with
    | inl j =>
      change taoFaceTuple π g (fun k => a (faceCopy g false k)) _ = a (.inl j)
      rw [taoFaceTuple_apply inj _ j.property]
      have same : faceCopy g false j.val = Sum.inl j := by
        change (if h : j.val ∈ g then (Sum.inl ⟨j.val,h⟩ : doubledCoordinate g)
          else if false then Sum.inr (Sum.inr ⟨j.val,mem_compl.mpr h⟩) else
            Sum.inr (Sum.inl ⟨j.val,mem_compl.mpr h⟩)) = _
        simp [j.property]
      rw [same]
    | inr ij => cases ij <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext v
      obtain ⟨k,hk,eq⟩ := mem_image.mp v.property
      have hv : v = ⟨π k,mem_image_of_mem π hk⟩ := Subtype.ext eq.symm
      subst v
      change taoFaceTuple π g (fun v => doubleAssignment
        (fun j : g => p.1 ⟨π j.val,mem_image_of_mem π j.property⟩) p.2.1 p.2.2
          (faceCopy g false v)) ⟨π k,mem_image_of_mem π hk⟩ =
        p.1 ⟨π k,mem_image_of_mem π hk⟩
      rw [taoFaceTuple_apply inj _ hk]
      simp [splitFaceAssignments,hk]
    · rfl

set_option maxHeartbeats 1000000 in
private theorem taoBundleMass_doubleBelow (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces) :
    taoBundleMass A (B.doubleBelow g) = taoMean (fun t =>
      (taoMean (fun y => taoBundleEvent A (B.below g.card)
        ((taoFaceAssignmentSplit B.projection g (B.face_inj g hg)).symm (t,y))))^2) := by
  let π := B.projection
  let inj := B.face_inj g hg
  let e := g.image π
  let split := taoFaceAssignmentSplit (V := V) π g inj
  let doubleSplit := taoDoubleFaceAssignments (V := V) π g inj
  let U (t : e → V) (y : ↥gᶜ → V) := taoBundleEvent A (B.below g.card) (split.symm (t,y))
  change taoBundleMass A (B.doubleBelow g) = taoMean (fun t => (taoMean (U t))^2)
  unfold taoBundleMass
  rw [← taoMean_equiv doubleSplit.symm (taoBundleEvent A (B.doubleBelow g)),taoMean_prod,
    taoMean_sq_completions]
  apply taoMean_congr
  intro t
  rw [taoMean_prod]
  apply taoMean_congr
  intro y
  apply taoMean_congr
  intro z
  change taoBundleEvent A (B.doubleBelow g)
    (doubleAssignment (fun j : g => t ⟨π j.val,mem_image_of_mem π j.property⟩) y z) =
      U t y * U t z
  rw [taoBundleEvent_doubleBelow_pair A B g hg]
  rfl

private theorem taoBundleMass_exact_order_zero (D : TaoGoodAtomData H V) (B : TaoBundle H K)
    (zero : B.order = 0) : taoBundleMass D.atoms B = taoBundlePrediction D.p B := by
  have emptyFaces (f : Finset K) (hf : f ∈ B.faces) : f = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_le_zero ((B.face_card_le_order hf).trans_eq zero))
  have p (f : Finset K) (hf : f ∈ B.faces) : D.p (f.image B.projection) = 1 := by
    rw [emptyFaces f hf,image_empty,D.empty_weight]
  rw [show taoBundlePrediction D.p B = 1 from prod_eq_one p]
  unfold taoBundleMass
  have h : ∀ x, taoBundleEvent D.atoms B x = 1 := by
    intro x
    unfold taoBundleEvent
    apply prod_eq_one
    intro f hf
    rw [emptyFaces f hf]
    have agree (f : Finset J) (hf : f = ∅) (t : f → V) : t ∈ D.atoms f := by
      subst f
      exact D.empty_atoms t
    exact if_pos (agree _ (image_empty _) _)
  exact (taoMean_congr h).trans (taoMean_const 1)

private theorem pow_le_p_product {R N : ℕ} (s : CappedTaoBundle H R N) (p : Finset J → ℝ)
    (F : Finset (Finset s.K)) (hF : F ⊆ s.faces) (a : ℝ)
    (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (floor : ∀ f ∈ F, a ≤ p (f.image s.projection)) :
    a^(maxBundleFaces R N) ≤ ∏ f ∈ F, p (f.image s.projection) := by
  have cardBound : F.card ≤ maxBundleFaces R N := (card_le_card hF).trans (cappedBundle_faces_le s)
  calc
    _ ≤ a^F.card := pow_le_pow_of_le_one h₀ h₁ cardBound
    _ = ∏ _ ∈ F, a := (prod_const a).symm
    _ ≤ _ := prod_le_prod (fun _ _ => h₀) floor

private theorem taoBundlePrediction_split_rank (p : Finset J → ℝ) (B : TaoBundle H K)
    (g : Finset K) (hg : g ∈ B.faces) (horder : g.card = B.order) :
    taoBundlePrediction p B =
      (taoBundlePrediction p (B.boundary g hg) *
        (∏ f ∈ B.outsideBelow g, p (f.image B.projection))) *
        (∏ f ∈ B.faces.filter (fun f => f.card = B.order), p (f.image B.projection)) := by
  classical
  have gen : (B.below g.card).faces ∪ B.faces.filter (fun f => f.card = B.order) = B.faces := by
    ext f
    simp only [mem_union,TaoBundle.below,mem_filter,horder]
    constructor
    · rintro (⟨hf,_⟩ | ⟨hf,_⟩) <;> exact hf
    · intro hf
      exact (lt_or_eq_of_le (B.face_card_le_order hf)).imp (fun h => ⟨hf,h⟩) (fun h => ⟨hf,h⟩)
  have dis : Disjoint (B.below g.card).faces (B.faces.filter (fun f => f.card = B.order)) := by
    apply disjoint_left.mpr
    intro f hf ht
    exact (lt_of_lt_of_eq (mem_filter.mp hf).2 horder).ne (mem_filter.mp ht).2
  unfold taoBundlePrediction
  conv_lhs => rw [← gen,prod_union dis]
  congr 1
  rw [below_eq_boundary_union_outside B g hg,prod_union (boundary_disjoint_outside B g hg)]
  rfl

set_option maxHeartbeats 2000000 in
/-- Quantitative generalized counting lemma. Smaller-rank bundles may have
twice as many coordinates; `N` caps the ambient size at rank `R`. -/
theorem taoBundle_counting_lemma (D : TaoGoodAtomData H V) (B : TaoBundle H K)
    (R N : ℕ) (order : B.order ≤ R) (size : Fintype.card K ≤ 2^(R-B.order)*N)
    (τ δ μmin : ℝ) (μ ε : ℕ → ℝ) (hτ : 0 ≤ τ)
    (hsmall : 2*τ*(((2^(2^R*N)+1)*R + 2^(2^R*N) : ℕ) : ℝ) ≤ 1/2)
    (floor : 0 ≤ μmin ∧ μmin ≤ 1)
    (δscale : δ ≤ τ*μmin^(2^(2^R*N)))
    (rankScale : ∀ r, r ≤ R → 0 ≤ μ r ∧ μ r ≤ 1 ∧ 0 ≤ ε r ∧
      4*ε r ≤ (τ*(μ r)^(2^(2^R*N)))^2)
    (localFloor : ∀ e ∈ H, μmin ≤ D.p e ∧ μ e.card ≤ D.p e)
    (localEnergy : ∀ e ∈ H, taoMean (fun t => D.fine e t^2 * taoBoundaryIndicator D.atoms e t)
      ≤ ε e.card * taoMean (taoBoundaryIndicator D.atoms e))
    (localDiscrepancy : ∀ e ∈ H, 0 < e.card → TaoResidualBound e (D.residual e) δ) :
    |taoBundleMass D.atoms B - taoBundlePrediction D.p B| ≤
      (1/2 : ℝ) * taoBundlePrediction D.p B := by
  classical
  let I := CappedTaoBundle H R N
  let mass (s : I) : ℝ := by
    letI := s.decK
    letI := s.finK
    exact taoBundleMass D.atoms s.B
  let predicted (s : I) : ℝ := by
    letI := s.decK
    exact taoBundlePrediction D.p s.B
  let S : TaoCountingScheme I := ⟨CappedTaoBundle.fuel,mass,predicted,
    fun s => by letI := s.decK; letI := s.finK; exact taoBundleMass_nonnegative _ _,
    fun s => by letI := s.decK; exact taoBundlePrediction_nonnegative _ _ (fun e he => (D.p_range e he).1)⟩
  have small (s : I) : 2*τ*(S.fuel s : ℝ) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast cappedBundle_fuel_le s) (by positivity)).trans hsmall
  have step (s : I) : S.mass s = S.predicted s ∨ Nonempty (TaoCountingReduction S s τ) := by
    letI := s.decK
    letI := s.finK
    by_cases zero : s.order = 0
    · exact Or.inl (taoBundleMass_exact_order_zero D s.B zero)
    have rpos : 0 < s.order := Nat.pos_of_ne_zero zero
    obtain ⟨g,hg,hgcard⟩ := s.B.exists_order_face rpos
    let max := s.B.maximal_of_order g hgcard
    let e := g.image s.projection
    have eh : e ∈ H := s.B.face_image g hg
    have ecard : e.card = s.order := (tao_face_image_card (s.B.face_inj g hg)).trans hgcard
    let t := s.tail g hg hgcard
    let b := s.lowerBoundary g hg hgcard rpos
    let d := s.doubled g hgcard rpos
    let O := ∏ f ∈ s.B.outsideBelow g, D.p (f.image s.projection)
    let top := ∏ f ∈ s.faces.filter (fun f => f.card = s.order), D.p (f.image s.projection)
    let ferr := taoMean (fun x => taoBundleEvent D.atoms (s.B.deleteMax g max) x *
      D.fine e (taoFaceTuple s.projection g x))
    let cerr := taoMean (fun x => taoBundleEvent D.atoms (s.B.deleteMax g max) x *
      D.residual e (taoFaceTuple s.projection g x))
    obtain ⟨hμ,μle,hε,escale⟩ := rankScale s.order s.order_le
    have topfloor : (μ s.order)^(maxBundleFaces R N) ≤ top := by
      apply pow_le_p_product s D.p _ (filter_subset _ _) _ hμ μle
      intro f hf
      obtain ⟨hf,hcard⟩ := mem_filter.mp hf
      have hc := tao_face_image_card (s.B.face_inj f hf)
      simpa only [hc,hcard] using (localFloor _ (s.B.face_image f hf)).2
    have OO : 0 ≤ O := by
      apply prod_nonneg
      intro f hf
      have hF : f ∈ s.faces := (mem_filter.mp (mem_filter.mp hf).1).1
      exact (D.p_range _ (s.B.face_image f hF)).1
    have cutscale : δ ≤ τ * S.predicted s :=
      δscale.trans (mul_le_mul_of_nonneg_left
        (pow_le_p_product s D.p _ (Subset.refl _) _ floor.1 floor.2
          (fun f hf => (localFloor _ (s.B.face_image f hf)).1)) hτ)
    have energyScale : 4 * ε s.order ≤ (τ * top)^2 :=
      escale.trans (pow_le_pow_left₀ (mul_nonneg hτ (pow_nonneg hμ _))
        (mul_le_mul_of_nonneg_left topfloor hτ) 2)
    have splitP : S.predicted s = (S.predicted b * O) * top :=
      taoBundlePrediction_split_rank D.p s.B g hg hgcard
    refine Or.inr ⟨{
      tail := t
      boundary := b
      doubled := d
      tail_lt := s.tail_fuel_lt g hg hgcard
      boundary_lt := s.boundary_fuel_lt g hg hgcard rpos
      doubled_lt := s.double_fuel_lt g hgcard rpos
      topWeight := D.p e
      top_nonneg := (D.p_range e eh).1
      outsideProduct := O
      fineError := ferr
      cutError := cerr
      energy := ε s.order
      energy_nonneg := hε
      mass_eq := taoBundleMass_deleteMax D s.B g hg max
      predicted_eq := taoBundlePrediction_deleteMax D.p s.B g hg max
      doubled_eq := taoBundlePrediction_doubleBelow D.p s.B g hg
      fine_sq_le := ?_
      energy_scale := ?_
      cut_abs_le := ?_
    }⟩
    · apply taoBundle_fine_sq_le D s.B g hg max
      · simpa only [ecard] using localEnergy e eh
      · exact taoBundleMass_doubleBelow D.atoms s.B g hg
    · exact tao_counting_energy_scale _ _ _ _ _ hτ
        (mul_nonneg (S.predicted_nonnegative b) OO)
        ((pow_nonneg hμ _).trans topfloor) splitP.ge energyScale
    · exact (taoBundle_residual_le D s.B g hg max δ
        (localDiscrepancy e eh (ecard.symm ▸ rpos))).trans cutscale
  let s : I := ⟨K,inferInstance,inferInstance,B,order,size⟩
  have h := tao_rank_induction S τ hτ (fun i => (small i).trans (by norm_num)) step s
  exact h.trans (mul_le_mul_of_nonneg_right (small s) (S.predicted_nonnegative s))

end CountingLemma

end AntiRamsey

