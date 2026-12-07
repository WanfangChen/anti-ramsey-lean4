import AntiRamsey.TaoRemoval

/-!
# Doubling a configuration along a face

A shared coordinate has a single value in both copies. Every other
coordinate has one value on each side.
-/

namespace AntiRamsey

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev doubledCoordinate (g : Finset V) :=
  ↥g ⊕ (↥gᶜ ⊕ ↥gᶜ)

/-- Forget the side of a doubled coordinate. -/
def forgetFaceSide (g : Finset V) : doubledCoordinate g → V :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

private def copyFaceCoordinate (g : Finset V) (side : Bool) (v : V) : doubledCoordinate g :=
  if hv : v ∈ g then Sum.inl ⟨v, hv⟩
  else if side then Sum.inr (Sum.inr ⟨v, mem_compl.mpr hv⟩)
  else Sum.inr (Sum.inl ⟨v, mem_compl.mpr hv⟩)

@[simp] private theorem forgetFaceSide_copyFaceCoordinate (g : Finset V) (side : Bool) (v : V) :
    forgetFaceSide g (copyFaceCoordinate g side v) = v := by
  cases side <;> by_cases hv : v ∈ g <;> simp [copyFaceCoordinate, forgetFaceSide, hv]

/-- Copy the indicated face into one side of the doubled ambient set. -/
def faceCopy (g : Finset V) (side : Bool) : V ↪ doubledCoordinate g :=
  ⟨copyFaceCoordinate g side, fun _ _ h => by
    simpa only [forgetFaceSide_copyFaceCoordinate] using congrArg (forgetFaceSide g) h⟩

@[simp] theorem forgetFaceSide_faceCopy (g : Finset V) (side : Bool) (v : V) :
    forgetFaceSide g (faceCopy g side v) = v :=
  forgetFaceSide_copyFaceCoordinate g side v

@[simp] theorem faceCopy_eq_other_iff (g : Finset V) (x y : V) :
    faceCopy g false x = faceCopy g true y ↔ x = y ∧ x ∈ g := by
  have eq_self_side (v : V) : faceCopy g false v = faceCopy g true v ↔ v ∈ g := by
    by_cases hv : v ∈ g <;> simp [faceCopy, copyFaceCoordinate, hv]
  constructor
  · intro h
    have hxy : x = y := by simpa only [forgetFaceSide_faceCopy] using congrArg (forgetFaceSide g) h
    subst y
    exact ⟨rfl, (eq_self_side x).mp h⟩
  · rintro ⟨rfl, hv⟩
    exact (eq_self_side x).mpr hv

theorem map_faceCopy_eq_other_iff (g a b : Finset V) :
    a.map (faceCopy g false) = b.map (faceCopy g true) ↔ a = b ∧ a ⊆ g := by
  constructor
  · intro h
    have hab (x : V) (hx : x ∈ a) : x ∈ b ∧ x ∈ g := by
      have hx' : faceCopy g false x ∈ b.map (faceCopy g true) :=
        h ▸ mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := mem_map.mp hx'
      obtain ⟨rfl, hxg⟩ := (faceCopy_eq_other_iff g x y).mp hxy.symm
      exact ⟨hy, hxg⟩
    have hba (y : V) (hy : y ∈ b) : y ∈ a := by
      have hy' : faceCopy g true y ∈ a.map (faceCopy g false) :=
        h.symm ▸ mem_map.mpr ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := mem_map.mp hy'
      obtain ⟨rfl, _⟩ := (faceCopy_eq_other_iff g x y).mp hxy
      exact hx
    exact ⟨Subset.antisymm (fun x hx => (hab x hx).1) (fun y hy => hba y hy),
      fun x hx => (hab x hx).2⟩
  · rintro ⟨rfl, hsub⟩
    ext v
    simp only [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (faceCopy_eq_other_iff g x x).mpr ⟨rfl, hsub hx⟩ |>.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (faceCopy_eq_other_iff g x x).mpr ⟨rfl, hsub hx⟩⟩

theorem map_faceCopy_inter (g a b : Finset V) :
    (a.map (faceCopy g false)) ∩ (b.map (faceCopy g true)) =
      ((a ∩ b) ∩ g).map (faceCopy g false) := by
  ext v
  simp only [mem_inter, mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, eq⟩⟩
    obtain ⟨rfl, hg⟩ := (faceCopy_eq_other_iff g x y).mp eq.symm
    exact ⟨x, ⟨⟨hx, hy⟩, hg⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hb⟩, hg⟩ := hx
    exact ⟨⟨x, ha, rfl⟩, ⟨x, hb, ((faceCopy_eq_other_iff g x x).mpr ⟨rfl, hg⟩).symm⟩⟩

/-- The faces in a doubled family, with shared faces included just once. -/
def doubleFaceFamily (g : Finset V) (F : Finset (Finset V)) :
    Finset (Finset (doubledCoordinate g)) :=
  F.map (Finset.mapEmbedding (faceCopy g false)).toEmbedding ∪
    F.map (Finset.mapEmbedding (faceCopy g true)).toEmbedding

theorem card_doubleFaceFamily_le (g : Finset V) (F : Finset (Finset V)) :
    (doubleFaceFamily g F).card ≤ 2 * F.card := by
  unfold doubleFaceFamily
  calc
    _ ≤ _ := card_union_le _ _
    _ = _ := by simp [two_mul]

theorem inter_doubleFaceFamily (g : Finset V) (F : Finset (Finset V)) :
    F.map (Finset.mapEmbedding (faceCopy g false)).toEmbedding ∩
        F.map (Finset.mapEmbedding (faceCopy g true)).toEmbedding =
      (F.filter (· ⊆ g)).map (Finset.mapEmbedding (faceCopy g false)).toEmbedding := by
  ext e
  simp only [mem_inter, mem_map, mem_filter]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, _, he⟩⟩
    have he' : a.map (faceCopy g false) = b.map (faceCopy g true) := he.symm
    exact ⟨a, ⟨ha, (map_faceCopy_eq_other_iff g a b).mp he' |>.2⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hag⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, ha, ((map_faceCopy_eq_other_iff g a a).mpr ⟨rfl, hag⟩).symm⟩⟩

/-- Split any assignment into the values on the face and on its complement. -/
def splitFaceAssignments (g : Finset V) (A : Type*) :
    (V → A) ≃ (↥g → A) × (↥gᶜ → A) where
  toFun x := (fun v => x v.val, fun v => x v.val)
  invFun y v := if hv : v ∈ g then y.1 ⟨v, hv⟩ else y.2 ⟨v, mem_compl.mpr hv⟩
  left_inv x := by
    funext v
    by_cases hv : v ∈ g <;> simp [hv]
  right_inv y := by
    apply Prod.ext
    · funext v
      simp [v.property]
    · funext v
      simp [mem_compl.mp v.property]

/-- Assemble a shared assignment and two independent complementary assignments. -/
def doubleAssignment {A : Type*} {g : Finset V} (x : ↥g → A) (y z : ↥gᶜ → A) :
    doubledCoordinate g → A :=
  Sum.elim x (Sum.elim y z)

@[simp] theorem doubleAssignment_left {A : Type*} {g : Finset V}
    (x : ↥g → A) (y z : ↥gᶜ → A) (v : V) :
    doubleAssignment x y z (faceCopy g false v) = (splitFaceAssignments g A).symm (x, y) v := by
  by_cases hv : v ∈ g <;>
    simp [doubleAssignment, faceCopy, copyFaceCoordinate, splitFaceAssignments, hv]

@[simp] theorem doubleAssignment_right {A : Type*} {g : Finset V}
    (x : ↥g → A) (y z : ↥gᶜ → A) (v : V) :
    doubleAssignment x y z (faceCopy g true v) = (splitFaceAssignments g A).symm (x, z) v := by
  by_cases hv : v ∈ g <;>
    simp [doubleAssignment, faceCopy, copyFaceCoordinate, splitFaceAssignments, hv]

end AntiRamsey
