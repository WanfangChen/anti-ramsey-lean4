import AntiRamsey.TaoCounting
import AntiRamsey.TaoDoubling

/-!
# The lower-rank bundle in the counting induction

The duplicated bundle retains only the faces of smaller rank than the
shared face. The strict subfaces of the shared face are counted once.
-/

namespace AntiRamsey

open Finset

variable {J K V : Type*} [DecidableEq J] [DecidableEq K] [Fintype K]
  {H : Finset (Finset J)}

private theorem image_copyFace (π : K → J) (g f : Finset K) (side : Bool) :
    (f.map (faceCopy g side)).image (π ∘ forgetFaceSide g) = f.image π := by
  rw [map_eq_image, image_image]
  apply image_congr
  intro a _
  exact congrArg π (forgetFaceSide_faceCopy g side a)

omit [DecidableEq J] in
private theorem injective_copyFace {π : K → J} {g f : Finset K} (side : Bool)
    (hinj : Set.InjOn π ↑f) :
    Set.InjOn (π ∘ forgetFaceSide g) ↑(f.map (faceCopy g side)) := by
  intro a ha b hb hab
  change a ∈ f.map (faceCopy g side) at ha
  change b ∈ f.map (faceCopy g side) at hb
  obtain ⟨a, haf, rfl⟩ := mem_map.mp ha
  obtain ⟨b, hbf, rfl⟩ := mem_map.mp hb
  apply congrArg (faceCopy g side)
  exact hinj haf hbf (by simpa using hab)

private theorem liftSubface {g f : Finset K} (side : Bool)
    {u : Finset (doubledCoordinate g)} (hu : u ⊆ f.map (faceCopy g side)) :
    ∃ v ⊆ f, v.map (faceCopy g side) = u := by
  refine ⟨f.filter (fun v => faceCopy g side v ∈ u), filter_subset _ _, ?_⟩
  ext x
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨v, ⟨_, hv⟩, rfl⟩
    exact hv
  · intro hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp (hu hx)
    exact ⟨v, ⟨hv, hx⟩, rfl⟩

private theorem mem_doubleFaceFamily_iff {g : Finset K} {F : Finset (Finset K)}
    {f : Finset (doubledCoordinate g)} :
    f ∈ doubleFaceFamily g F ↔ ∃ side : Bool, ∃ a ∈ F, a.map (faceCopy g side) = f := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact ⟨false, mem_map.mp h⟩
    · exact ⟨true, mem_map.mp h⟩
  · rintro ⟨side, a, ha, rfl⟩
    cases side
    · exact mem_union_left _ (mem_map.mpr ⟨a, ha, rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨a, ha, rfl⟩)

/-- Double the lower-rank faces, keeping the coordinates on `g` shared. -/
def TaoBundle.doubleBelow (B : TaoBundle H K) (g : Finset K) :
    TaoBundle H (doubledCoordinate g) where
  faces := doubleFaceFamily g (B.below g.card).faces
  projection := B.projection ∘ forgetFaceSide g
  down := by
    intro f hf u hu
    obtain ⟨side, a, ha, rfl⟩ := mem_doubleFaceFamily_iff.mp hf
    obtain ⟨v, hv, rfl⟩ := liftSubface side hu
    exact mem_doubleFaceFamily_iff.mpr ⟨side, v, (B.below g.card).down a ha v hv, rfl⟩
  face_inj := by
    intro f hf
    obtain ⟨side, a, ha, rfl⟩ := mem_doubleFaceFamily_iff.mp hf
    exact injective_copyFace side ((B.below g.card).face_inj a ha)
  face_image := by
    intro f hf
    obtain ⟨side, a, ha, rfl⟩ := mem_doubleFaceFamily_iff.mp hf
    rw [image_copyFace]
    exact (B.below g.card).face_image a ha

theorem TaoBundle.card_doubleBelow_faces_le (B : TaoBundle H K) (g : Finset K) :
    (B.doubleBelow g).faces.card ≤ 2 * (B.below g.card).faces.card :=
  card_doubleFaceFamily_le g _

theorem TaoBundle.card_face_lt_of_mem_doubleBelow (B : TaoBundle H K) (g : Finset K)
    {f : Finset (doubledCoordinate g)} (hf : f ∈ (B.doubleBelow g).faces) :
    f.card < g.card := by
  obtain ⟨side, a, ha, rfl⟩ := mem_doubleFaceFamily_iff.mp hf
  rw [card_map]
  exact (mem_filter.mp ha).2

/-- The lower-rank faces which are not contained in the shared face. -/
def TaoBundle.outsideBelow (B : TaoBundle H K) (g : Finset K) : Finset (Finset K) :=
  (B.below g.card).faces.filter (fun f => ¬ f ⊆ g)

omit [Fintype K] in
private theorem below_shared (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces) :
    (B.below g.card).faces.filter (· ⊆ g) = (B.boundary g hg).faces := by
  ext f
  simp only [TaoBundle.below, TaoBundle.boundary, mem_filter, mem_erase, mem_powerset]
  constructor
  · rintro ⟨⟨_, hcard⟩, hsub⟩
    exact ⟨fun eq => by subst f; exact (Nat.lt_irrefl _) hcard, hsub⟩
  · rintro ⟨hne, hsub⟩
    exact ⟨⟨B.down g hg f hsub, card_lt_card (ssubset_of_subset_of_ne hsub hne)⟩, hsub⟩

omit [Fintype K] in
theorem below_eq_boundary_union_outside (B : TaoBundle H K) (g : Finset K)
    (hg : g ∈ B.faces) :
    (B.below g.card).faces = (B.boundary g hg).faces ∪ B.outsideBelow g := by
  rw [← below_shared]
  ext f
  by_cases h : f ⊆ g <;> simp [TaoBundle.outsideBelow, h]

omit [Fintype K] in
theorem boundary_disjoint_outside (B : TaoBundle H K) (g : Finset K)
    (hg : g ∈ B.faces) :
    Disjoint (B.boundary g hg).faces (B.outsideBelow g) := by
  rw [← below_shared]
  exact disjoint_left.mpr fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2

private theorem doubleBelow_faces_eq (B : TaoBundle H K) (g : Finset K) :
    (B.doubleBelow g).faces =
      (B.below g.card).faces.map (Finset.mapEmbedding (faceCopy g false)).toEmbedding ∪
        (B.outsideBelow g).map (Finset.mapEmbedding (faceCopy g true)).toEmbedding := by
  ext f
  constructor
  · intro hf
    obtain ⟨side, a, ha, rfl⟩ := mem_doubleFaceFamily_iff.mp hf
    cases side
    · exact mem_union_left _ (mem_map.mpr ⟨a, ha, rfl⟩)
    · by_cases hs : a ⊆ g
      · exact mem_union_left _ (mem_map.mpr ⟨a, ha, (map_faceCopy_eq_other_iff g a a).mpr ⟨rfl, hs⟩⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, hs⟩, rfl⟩)
  · intro hf
    rcases mem_union.mp hf with hf | hf
    · exact mem_doubleFaceFamily_iff.mpr ⟨false, mem_map.mp hf⟩
    · obtain ⟨a, ha, he⟩ := mem_map.mp hf
      exact mem_doubleFaceFamily_iff.mpr ⟨true, a, (mem_filter.mp ha).1, he⟩

private theorem doubleBelow_disjoint (B : TaoBundle H K) (g : Finset K) :
    Disjoint ((B.below g.card).faces.map (Finset.mapEmbedding (faceCopy g false)).toEmbedding)
      ((B.outsideBelow g).map (Finset.mapEmbedding (faceCopy g true)).toEmbedding) := by
  apply disjoint_left.mpr
  intro f hf hg
  obtain ⟨a, _, rfl⟩ := mem_map.mp hf
  obtain ⟨b, hb, he⟩ := mem_map.mp hg
  obtain ⟨rfl, hs⟩ := (map_faceCopy_eq_other_iff g a b).mp he.symm
  exact (mem_filter.mp hb).2 hs

/-- The product on the doubled bundle contains one shared factor and two
copies of the product on the non-shared faces. -/
theorem taoBundlePrediction_doubleBelow (p : Finset J → ℝ) (B : TaoBundle H K)
    (g : Finset K) (hg : g ∈ B.faces) :
    taoBundlePrediction p (B.doubleBelow g) =
      taoBundlePrediction p (B.boundary g hg) *
        (∏ f ∈ B.outsideBelow g, p (f.image B.projection)) ^ 2 := by
  unfold taoBundlePrediction
  rw [doubleBelow_faces_eq, prod_union (doubleBelow_disjoint B g)]
  simp_rw [prod_map]
  change ((∏ f ∈ (B.below g.card).faces, p ((f.map (faceCopy g false)).image
      (B.projection ∘ forgetFaceSide g))) *
    ∏ f ∈ B.outsideBelow g, p ((f.map (faceCopy g true)).image
      (B.projection ∘ forgetFaceSide g))) = _
  simp_rw [image_copyFace, below_eq_boundary_union_outside B g hg,
    prod_union (boundary_disjoint_outside B g hg)]
  have heq : (B.boundary g hg).projection = B.projection := rfl
  rw [heq]
  ring

private theorem taoFaceTuple_copyFace {π : K → J} {g f : Finset K} (side : Bool)
    (hinj : Set.InjOn π ↑f) (x : doubledCoordinate g → V) (u : f.image π) :
    taoFaceTuple (π ∘ forgetFaceSide g) (f.map (faceCopy g side)) x
      ⟨u.val, (image_copyFace π g f side).symm ▸ u.property⟩ =
    taoFaceTuple π f (fun k => x (faceCopy g side k)) u := by
  obtain ⟨k, hk, hku⟩ := mem_image.mp u.property
  have hu : u = ⟨π k, mem_image_of_mem π hk⟩ := Subtype.ext hku.symm
  subst u
  have hgk : faceCopy g side k ∈ f.map (faceCopy g side) :=
    mem_map.mpr ⟨k, hk, rfl⟩
  have hsub : (⟨π k, (image_copyFace π g f side).symm ▸
      mem_image_of_mem π hk⟩ : (f.map (faceCopy g side)).image (π ∘ forgetFaceSide g)) =
    ⟨(π ∘ forgetFaceSide g) (faceCopy g side k), mem_image_of_mem _ hgk⟩ := by
    apply Subtype.ext
    simp
  rw [hsub, taoFaceTuple_apply (injective_copyFace side hinj) x hgk,
    taoFaceTuple_apply hinj _ hk]

omit [DecidableEq J] [DecidableEq K] [Fintype K] in
private theorem mem_congr_faceFamily (A : (f : Finset J) → Finset (f → V))
    {src dst : Finset J} (h : src = dst) (a : src → V) (b : dst → V)
    (hpoint : ∀ u : dst, a ⟨u.val, h.symm ▸ u.property⟩ = b u) :
    a ∈ A src ↔ b ∈ A dst := by
  cases h
  rw [show a = b from funext hpoint]

private theorem taoFacePresent_copyFace (A : (f : Finset J) → Finset (f → V))
    {π : K → J} {g f : Finset K} (side : Bool)
    (hinj : Set.InjOn π ↑f) (x : doubledCoordinate g → V) :
    taoFaceTuple (π ∘ forgetFaceSide g) (f.map (faceCopy g side)) x ∈
      A ((f.map (faceCopy g side)).image (π ∘ forgetFaceSide g)) ↔
    taoFaceTuple π f (fun k => x (faceCopy g side k)) ∈ A (f.image π) := by
  exact mem_congr_faceFamily A (image_copyFace π g f side) _ _ (taoFaceTuple_copyFace side hinj x)

/-- The indicator of a family of face constraints. -/
noncomputable def taoFacesEvent (A : (f : Finset J) → Finset (f → V))
    (π : K → J) (F : Finset (Finset K)) (x : K → V) : ℝ := by
  classical
  exact ∏ f ∈ F, if taoFaceTuple π f x ∈ A (f.image π) then 1 else 0

omit [Fintype K] in
theorem taoFacesEvent_bundle (A : (f : Finset J) → Finset (f → V)) (B : TaoBundle H K)
    (x : K → V) : taoFacesEvent A B.projection B.faces x = taoBundleEvent A B x := rfl

omit [Fintype K] in
theorem taoFacesEvent_union (A : (f : Finset J) → Finset (f → V)) (π : K → J)
    {F G : Finset (Finset K)} (hdis : Disjoint F G) (x : K → V) :
    taoFacesEvent A π (F ∪ G) x = taoFacesEvent A π F x * taoFacesEvent A π G x := by
  classical
  unfold taoFacesEvent
  rw [prod_union hdis]

private theorem taoFacesEvent_copyFace (A : (f : Finset J) → Finset (f → V))
    {π : K → J} {g : Finset K} (F : Finset (Finset K)) (side : Bool)
    (hinj : ∀ f ∈ F, Set.InjOn π ↑f) (x : doubledCoordinate g → V) :
    taoFacesEvent A (π ∘ forgetFaceSide g)
      (F.map (Finset.mapEmbedding (faceCopy g side)).toEmbedding) x =
    taoFacesEvent A π F (fun k => x (faceCopy g side k)) := by
  classical
  unfold taoFacesEvent
  rw [prod_map]
  apply prod_congr rfl
  intro f hf
  change (if taoFaceTuple (π ∘ forgetFaceSide g) (f.map (faceCopy g side)) x ∈
    A ((f.map (faceCopy g side)).image (π ∘ forgetFaceSide g)) then (1 : ℝ) else 0) = _
  have hp := taoFacePresent_copyFace A side (hinj f hf) x
  by_cases hm : taoFaceTuple π f (fun k => x (faceCopy g side k)) ∈ A (f.image π)
  · rw [if_pos (hp.mpr hm), if_pos hm]
  · rw [if_neg (fun hc => hm (hp.mp hc)), if_neg hm]

/-- On a pair of assignments agreeing on the shared coordinates, the
doubled event is the shared boundary times the two non-shared events. -/
theorem taoBundleEvent_doubleBelow (A : (f : Finset J) → Finset (f → V))
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (x : ↥g → V) (y z : ↥gᶜ → V) :
    taoBundleEvent A (B.doubleBelow g) (doubleAssignment x y z) =
      taoBundleEvent A (B.boundary g hg) ((splitFaceAssignments g V).symm (x, y)) *
        taoFacesEvent A B.projection (B.outsideBelow g) ((splitFaceAssignments g V).symm (x, y)) *
          taoFacesEvent A B.projection (B.outsideBelow g) ((splitFaceAssignments g V).symm (x, z)) := by
  classical
  rw [← taoFacesEvent_bundle, doubleBelow_faces_eq]
  change taoFacesEvent A (B.projection ∘ forgetFaceSide g) _ _ = _
  rw [taoFacesEvent_union _ _ (doubleBelow_disjoint B g),
    taoFacesEvent_copyFace A (π := B.projection) (B.below g.card).faces false
      (fun f hf => (B.below g.card).face_inj f hf),
    taoFacesEvent_copyFace A (π := B.projection) (B.outsideBelow g) true
      (fun f hf => (B.below g.card).face_inj f (mem_filter.mp hf).1)]
  rw [funext (doubleAssignment_left x y z), funext (doubleAssignment_right x y z)]
  rw [below_eq_boundary_union_outside B g hg, taoFacesEvent_union _ _ (boundary_disjoint_outside B g hg)]
  rfl

/-- A shared indicator may be written in both factors of the paired event. -/
theorem taoBundleEvent_doubleBelow_pair (A : (f : Finset J) → Finset (f → V))
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (x : ↥g → V) (y z : ↥gᶜ → V) :
    taoBundleEvent A (B.doubleBelow g) (doubleAssignment x y z) =
      taoBundleEvent A (B.below g.card) ((splitFaceAssignments g V).symm (x, y)) *
        taoBundleEvent A (B.below g.card) ((splitFaceAssignments g V).symm (x, z)) := by
  classical
  let glue (w : ↥gᶜ → V) := (splitFaceAssignments g V).symm (x, w)
  have hboundary : taoBundleEvent A (B.boundary g hg) (glue y) =
      taoBundleEvent A (B.boundary g hg) (glue z) := by
    unfold taoBundleEvent
    apply prod_congr rfl
    intro f hf
    have hs : f ⊆ g := mem_powerset.mp (mem_erase.mp hf).2
    have ht : taoFaceTuple (B.boundary g hg).projection f (glue y) =
        taoFaceTuple (B.boundary g hg).projection f (glue z) := by
      apply taoFaceTuple_congr
      intro v hv
      simp [glue, splitFaceAssignments, hs hv]
    rw [ht]
  have hbelow (w : ↥gᶜ → V) : taoBundleEvent A (B.below g.card) (glue w) =
      taoBundleEvent A (B.boundary g hg) (glue w) *
        taoFacesEvent A B.projection (B.outsideBelow g) (glue w) := by
    rw [← taoFacesEvent_bundle, below_eq_boundary_union_outside B g hg,
      taoFacesEvent_union _ _ (boundary_disjoint_outside B g hg)]
    rfl
  rw [taoBundleEvent_doubleBelow A B g hg x y z]
  change taoBundleEvent A (B.boundary g hg) (glue y) *
      taoFacesEvent A B.projection (B.outsideBelow g) (glue y) *
      taoFacesEvent A B.projection (B.outsideBelow g) (glue z) =
    taoBundleEvent A (B.below g.card) (glue y) * taoBundleEvent A (B.below g.card) (glue z)
  rw [hbelow y, hbelow z, ← hboundary, taoBundleEvent_eq_indicator]
  split_ifs <;> simp

end AntiRamsey
