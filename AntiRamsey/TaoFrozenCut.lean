import AntiRamsey.TaoCounting

/-! Freezing the outside coordinates in the residual term of the counting lemma. -/

namespace AntiRamsey

open Finset
open scoped BigOperators

section

variable {J K V : Type*} [DecidableEq J] [DecidableEq K] [Fintype K]
variable [Fintype V] [Nonempty V]
variable {H : Finset (Finset J)}

private theorem frozen_test (A : (f : Finset J) → Finset (f → V))
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) (y : ↥gᶜ → V) :
    TaoCutTest (g.image B.projection) (fun t =>
      ∀ f : (B.deleteMax g maximal).faces,
        taoFaceTuple B.projection f.val
          ((taoFaceAssignmentSplit B.projection g (B.face_inj g hg)).symm (t,y)) ∈
            A (f.val.image B.projection)) := by
  classical
  let π := B.projection
  let e := g.image π
  let G := B.deleteMax g maximal
  let inj := B.face_inj g hg
  let split : (K → V) ≃ ((e → V) × (↥gᶜ → V)) := taoFaceAssignmentSplit π g inj
  have existsOmitted (f : G.faces) : ∃ k ∈ g, k ∉ f.val := by
    obtain ⟨hne,hf⟩ := mem_erase.mp f.property
    exact not_subset.mp (fun sub => hne (maximal f.val hf sub).symm)
  let omitted (f : G.faces) : K := Classical.choose (existsOmitted f)
  let omit_mem (f : G.faces) : omitted f ∈ g := (Classical.choose_spec (existsOmitted f)).1
  let select (f : G.faces) : e := ⟨π (omitted f),mem_image_of_mem π (omit_mem f)⟩
  change TaoCutTest e (fun t => ∀ f : G.faces,
    taoFaceTuple π f.val (split.symm (t,y)) ∈ A (f.val.image π))
  refine taoCutTest_of_omitted_coordinates e
    (fun f : G.faces => fun t : e → V =>
      taoFaceTuple π f.val (split.symm (t,y)) ∈ A (f.val.image π)) select ?_
  intro f t t' agree
  have eq := taoFaceTuple_congr (π := π) (g := f.val) (x := split.symm (t,y))
    (x' := split.symm (t',y)) (by
      intro k hk
      by_cases hkg : k ∈ g
      · have hne : (⟨π k,mem_image_of_mem π hkg⟩ : e) ≠ select f := by
          intro eq
          have k_eq := inj hkg (omit_mem f) (congrArg Subtype.val eq)
          have noK : omitted f ∉ f.val := (Classical.choose_spec (existsOmitted f)).2
          exact noK (by rw [← k_eq]; exact hk)
        simpa [split,taoFaceAssignmentSplit,hkg] using agree _ hne
      · simp [split,taoFaceAssignmentSplit,hkg])
  change taoFaceTuple π f.val (split.symm (t,y)) ∈ A (f.val.image π) ↔
    taoFaceTuple π f.val (split.symm (t',y)) ∈ A (f.val.image π)
  rw [eq]

private theorem mean_comm_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (c : X → ℝ) :
    (taoMean (fun t => taoMean (W t) * c t)) =
      taoMean (fun y => taoMean (fun t => W t y * c t)) := by
  calc
    _ = taoMean (fun t => taoMean (fun y => W t y * c t)) :=
      taoMean_congr fun t => (taoMean_mul_right (c t) (W t)).symm
    _ = _ := taoMean_comm (fun t y => W t y * c t)

open Classical in
private theorem residual_for_weight (e : Finset J) (c W : (e → V) → ℝ) (δ : ℝ)
    (res : TaoResidualBound e c δ) (Q : (e → V) → Prop) (test : TaoCutTest e Q)
    (point : ∀ t, W t = if Q t then 1 else 0) :
    |taoMean (fun t => W t * c t)| ≤ δ := by
  classical
  have eq : taoMean (fun t => W t * c t) =
      taoMean (fun t => (if Q t then (1 : ℝ) else 0) * c t) :=
    taoMean_congr fun t => congrArg (fun a : ℝ => a * c t) (point t)
  rw [eq]
  exact res.of_test Q test

open Classical in
private theorem frozen_event {A : (f : Finset J) → Finset (f → V)}
    (C : TaoBundle H K) (x : K → V) :
    taoBundleEvent A C x =
      if ∀ f : C.faces, taoFaceTuple C.projection f.val x ∈ A (f.val.image C.projection)
      then (1 : ℝ) else 0 := by
  classical
  rw [taoBundleEvent_eq_indicator]
  have eq : (∀ f ∈ C.faces, taoFaceTuple C.projection f x ∈ A (f.image C.projection)) ↔
      (∀ f : C.faces, taoFaceTuple C.projection f.val x ∈ A (f.val.image C.projection)) :=
    ⟨fun h f => h f.val f.property,fun h f hf => h ⟨f,hf⟩⟩
  by_cases h : ∀ f : C.faces, taoFaceTuple C.projection f.val x ∈ A (f.val.image C.projection)
  · rw [if_pos (eq.mpr h),if_pos h]
  · rw [if_neg (fun h' => h (eq.mp h')),if_neg h]

/-- After the outside coordinates are frozen, the original cut discrepancy
controls the contribution from the maximal face's residual. -/
theorem taoBundle_residual_le (D : TaoGoodAtomData H V) (B : TaoBundle H K)
    (g : Finset K) (hg : g ∈ B.faces)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) (δ : ℝ)
    (residualBound : TaoResidualBound (g.image B.projection) (D.residual (g.image B.projection)) δ) :
    |taoMean (fun x : K → V =>
      taoBundleEvent D.atoms (B.deleteMax g maximal) x *
        D.residual (g.image B.projection) (taoFaceTuple B.projection g x))| ≤ δ := by
  classical
  let e := g.image B.projection
  let c := D.residual e
  let C := B.deleteMax g maximal
  let split := taoFaceAssignmentSplit (V := V) B.projection g (B.face_inj g hg)
  let W (t : e → V) (y : ↥gᶜ → V) := taoBundleEvent D.atoms C (split.symm (t,y))
  have h (y : ↥gᶜ → V) : |taoMean (fun t : e → V => W t y * c t)| ≤ δ := by
    let Q (t : e → V) := ∀ f : C.faces,
      taoFaceTuple B.projection f.val (split.symm (t,y)) ∈ D.atoms (f.val.image B.projection)
    have test : TaoCutTest e Q := frozen_test D.atoms B g hg maximal y
    have point (t : e → V) : W t y = @ite ℝ (Q t) (Classical.propDecidable (Q t)) 1 0 := by
      have ev : W t y = if Q t then 1 else 0 := frozen_event C (split.symm (t,y))
      by_cases q : Q t
      · rw [if_pos q] at ev ⊢
        exact ev
      · rw [if_neg q] at ev ⊢
        exact ev
    exact residual_for_weight e c (fun t => W t y) δ residualBound Q test point
  have mean := taoMean_abs_le_of_uniform_bound
    (fun y : ↥gᶜ → V => taoMean (fun t : e → V => W t y * c t)) δ h
  have eq := (taoMean_freeze B g hg (taoBundleEvent D.atoms C) c).trans (mean_comm_mul W c)
  change |taoMean (fun x : K → V =>
    taoBundleEvent D.atoms C x * c (taoFaceTuple B.projection g x))| ≤ δ
  rw [eq]
  exact mean

end

end AntiRamsey

