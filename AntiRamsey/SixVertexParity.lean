import AntiRamsey.LowerBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Reconstruction of the odd bipartition from induced restrictions on six
vertices, following CHLZZ Lemma 3.3. -/

namespace AntiRamsey

open Finset

variable {V : Type*} [DecidableEq V]

open scoped BigOperators

/-- An edge indicator has a parity representation on this vertex set. -/
def HasParityOn (f : Finset V → ZMod 2) (S : Finset V) : Prop :=
  ∃ b : V → ZMod 2, ∀ e ⊆ S, e.card = 4 → f e = ∑ v ∈ e, b v

private theorem add_self_two (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul]

private theorem change_sum (b : V → ZMod 2) (S : Finset V) (x y : V)
    (hx : x ∉ S) (hy : y ∉ S) :
    (∑ v ∈ insert x S, b v) + (∑ v ∈ insert y S, b v) = b x + b y := by
  rw [sum_insert hx, sum_insert hy]
  rw [show b x + (∑ v ∈ S, b v) + (b y + ∑ v ∈ S, b v) =
    b x + b y + ((∑ v ∈ S, b v) + ∑ v ∈ S, b v) by abel, add_self_two, add_zero]

private theorem choose_outside {S A : Finset V} {d : ℕ}
    (h : d + A.card ≤ S.card) : ∃ R ⊆ S \ A, R.card = d := by
  apply exists_subset_card_eq
  have hh := card_sdiff_add_card_inter S A
  have hi := card_le_card (inter_subset_right : S ∩ A ⊆ A)
  omega

/-- A function constant under exchanging one vertex is constant on each
uniform layer of a set of vertices. -/
private theorem exchange_const {A : Type*} {s : Finset V} {r : ℕ}
    (F : Finset V → A)
    (step : ∀ t x y, t ⊆ s → t.card + 1 = r → x ∈ s → y ∈ s → x ∉ t → y ∉ t →
      F (insert x t) = F (insert y t)) :
    ∀ u ⊆ s, ∀ v ⊆ s, u.card = r → v.card = r → F u = F v := by
  have aux (d : ℕ) : ∀ u ⊆ s, ∀ v ⊆ s, u.card = r → v.card = r →
      (u \ v).card = d → F u = F v := by
    induction d with
    | zero =>
      intro u _ v _ hu hv h
      have huv : u ⊆ v := by
        intro x hx
        by_contra hn
        have ht := Finset.card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
        rw [h] at ht
        omega
      exact congrArg F (eq_of_subset_of_card_le huv (by omega))
    | succ d ih =>
      intro u hu v hv huc hvc hd
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (u \ v).card by omega)
      obtain ⟨hxu, hxv⟩ := mem_sdiff.mp hx
      have hvu : ¬ v ⊆ u := fun h => hxv
        ((eq_of_subset_of_card_le h (by omega : u.card ≤ v.card)).symm ▸ hxu)
      have hy : ∃ y ∈ v, y ∉ u := by
        by_contra! h
        exact hvu h
      obtain ⟨y, hyv, hyu⟩ := hy
      have hxt : x ∉ u.erase x := notMem_erase _ _
      have hyt : y ∉ u.erase x := fun h => hyu (erase_subset _ _ h)
      have hct : (u.erase x).card + 1 = r := by
        have hpos := card_pos.mpr ⟨x, hxu⟩
        rw [card_erase_of_mem hxu]
        omega
      have ht : u.erase x ⊆ s := (erase_subset _ _).trans hu
      have hstep := step (u.erase x) x y ht hct (hu hxu) (hv hyv) hxt hyt
      rw [insert_erase hxu] at hstep
      apply hstep.trans
      apply ih _ (insert_subset (hv hyv) ht) _ hv
      · rw [card_insert_of_notMem hyt, hct]
      · exact hvc
      · have heq : (insert y (u.erase x)) \ v = (u \ v).erase x := by
          ext z
          simp only [mem_sdiff, mem_insert, mem_erase]
          aesop
        rw [heq, card_erase_of_mem hx, hd]
        omega
  intro u hu v hv huc hvc
  exact aux _ u hu v hv huc hvc rfl

private def pairDelta (f : Finset V → ZMod 2) (x y : V) (R : Finset V) : ZMod 2 :=
  f (insert x R) + f (insert y R)

private theorem pairDelta_independent {f : Finset V → ZMod 2} {S : Finset V}
    (localParity : ∀ T ⊆ S, T.card ≤ 6 → HasParityOn f T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) {R Q : Finset V}
    (hR : R ⊆ S \ {x,y}) (hQ : Q ⊆ S \ {x,y}) (hRc : R.card = 3) (hQc : Q.card = 3) :
    pairDelta f x y R = pairDelta f x y Q := by
  apply exchange_const (r := 3) (pairDelta f x y) _ R hR Q hQ hRc hQc
  intro t a b ht htc ha hb hat hbt
  let U := insert x (insert y (insert a (insert b t)))
  have hU : U ⊆ S := insert_subset hx (insert_subset hy
    (insert_subset (sdiff_subset ha) (insert_subset (sdiff_subset hb) (ht.trans sdiff_subset))))
  have hUc : U.card ≤ 6 := by
    have h1 := card_insert_le b t
    have h2 := card_insert_le a (insert b t)
    have h3 := card_insert_le y (insert a (insert b t))
    have h4 := card_insert_le x (insert y (insert a (insert b t)))
    dsimp [U]
    omega
  obtain ⟨label, hlabel⟩ := localParity U hU hUc
  have insertIn (z : V) (hz : z ∈ S \ {x,y}) (hn : z ∉ t) (hzu : z ∈ U) :
      pairDelta f x y (insert z t) = label x + label y := by
    have sub : insert z t ⊆ U := insert_subset hzu (by
      intro u hu
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu))))
    have none (v : V) (hv : v ∈ ({x,y} : Finset V)) : v ∉ insert z t := by
      intro h
      exact (mem_sdiff.mp ((insert_subset hz ht) h)).2 hv
    have nx : x ∉ insert z t := none x (by simp)
    have ny : y ∉ insert z t := none y (by simp)
    have hsc : (insert z t).card = 3 := by rw [card_insert_of_notMem hn, htc]
    unfold pairDelta
    rw [hlabel _ (insert_subset (by simp [U]) sub) (by rw [card_insert_of_notMem nx, hsc]),
      hlabel _ (insert_subset (by simp [U]) sub) (by rw [card_insert_of_notMem ny, hsc])]
    exact change_sum label _ x y nx ny
  exact (insertIn a ha hat (by simp [U])).trans (insertIn b hb hbt (by simp [U])).symm


private theorem equal_of_add_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [add_self_two, add_zero]
    _ = (a + b) + b := (add_assoc _ _ _).symm
    _ = b := by rw [h, zero_add]

/-- The six-vertex local-to-global parity lemma. -/
theorem parityOn_of_small_restrictions {f : Finset V → ZMod 2} {S : Finset V}
    (hS : 6 ≤ S.card)
    (localParity : ∀ U ⊆ S, U.card ≤ 6 → HasParityOn f U) :
    HasParityOn f S := by
  classical
  have source (x y : ↥S) : ∃ R ⊆ S \ {(x : V), (y : V)}, R.card = 3 := by
    apply choose_outside
    have h := card_insert_le (x : V) ({(y : V)} : Finset V)
    rw [card_singleton] at h
    omega
  let Δ (x y : ↥S) := pairDelta f x y (source x y).choose
  have delta_eq (x y : ↥S) (R : Finset V) (h : R ⊆ S \ {(x : V),(y : V)}) (hc : R.card = 3) :
      Δ x y = pairDelta f x y R :=
    pairDelta_independent localParity x.property y.property (source x y).choose_spec.1
      h (source x y).choose_spec.2 hc
  have triangle (x y z : ↥S) : Δ x y + Δ y z = Δ x z := by
    obtain ⟨R, hR, hc⟩ : ∃ R ⊆ S \ {(x : V),(y : V),(z : V)}, R.card = 3 := by
      apply choose_outside
      have h₁ := card_insert_le (x : V) ({(y : V),(z : V)} : Finset V)
      have h₂ := card_insert_le (y : V) ({(z : V)} : Finset V)
      rw [card_singleton] at h₂
      omega
    have restrict (P : Finset V) (hP : P ⊆ {(x : V),(y : V),(z : V)}) : R ⊆ S \ P :=
      fun t ht => mem_sdiff.mpr ⟨(mem_sdiff.mp (hR ht)).1, fun h => (mem_sdiff.mp (hR ht)).2 (hP h)⟩
    have hXY : ({(x : V),(y : V)} : Finset V) ⊆ {(x : V),(y : V),(z : V)} := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht ⊢
      tauto
    have hXZ : ({(x : V),(z : V)} : Finset V) ⊆ {(x : V),(y : V),(z : V)} := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht ⊢
      tauto
    rw [delta_eq x y R (restrict _ hXY) hc,
      delta_eq y z R (restrict _ fun _ h => mem_insert_of_mem h) hc,
      delta_eq x z R (restrict _ hXZ) hc]
    unfold pairDelta
    rw [show (f (insert (x : V) R) + f (insert (y : V) R)) +
        (f (insert (y : V) R) + f (insert (z : V) R)) =
          f (insert (x : V) R) + f (insert (z : V) R) +
          (f (insert (y : V) R) + f (insert (y : V) R)) by abel, add_self_two, add_zero]
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (show 0 < S.card by omega)
  let b (x : V) := if hx : x ∈ S then Δ ⟨v₀,hv₀⟩ ⟨x,hx⟩ else 0
  have labels (x y : ↥S) : b x + b y = Δ x y := by
    rw [show b x = Δ ⟨v₀,hv₀⟩ x from dif_pos x.property,
      show b y = Δ ⟨v₀,hv₀⟩ y from dif_pos y.property]
    rw [← triangle ⟨v₀,hv₀⟩ x y, ← add_assoc, add_self_two, zero_add]
  let err (e : Finset V) := f e + ∑ v ∈ e, b v
  have hconst :
      ∀ e ⊆ S, ∀ g ⊆ S, e.card = 4 → g.card = 4 → err e = err g := by
    apply exchange_const err
    intro t x y ht hc hx hy hxt hyt
    have hsub : t ⊆ S \ {x,y} := by
      intro w hw
      refine mem_sdiff.mpr ⟨ht hw, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hxt (h ▸ hw), fun h => hyt (h ▸ hw)⟩
    have hh := (labels ⟨x,hx⟩ ⟨y,hy⟩).trans (delta_eq ⟨x,hx⟩ ⟨y,hy⟩ t hsub (by omega))
    apply equal_of_add_zero
    change (f (insert x t) + _) + (f (insert y t) + _) = 0
    rw [add_add_add_comm, change_sum b t x y hxt hyt, hh]
    exact add_self_two _
  obtain ⟨A,hAS,hAc⟩ := exists_subset_card_eq (s := S) (n := 5) (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨c,hc⟩ := localParity A hAS (by omega)
  have agree (x y : V) (hx : x ∈ A) (hy : y ∈ A) : c x + b x = c y + b y := by
    obtain ⟨t, ht, htc⟩ : ∃ t ⊆ A \ {x,y}, t.card = 3 := by
      apply choose_outside
      have h := card_insert_le x ({y} : Finset V)
      rw [card_singleton] at h
      omega
    have hxt : x ∉ t := fun h => (mem_sdiff.mp (ht h)).2 (by simp)
    have hyt : y ∉ t := fun h => (mem_sdiff.mp (ht h)).2 (by simp)
    have hts : t ⊆ S \ {x,y} := fun w hw =>
      mem_sdiff.mpr ⟨hAS (mem_sdiff.mp (ht hw)).1, (mem_sdiff.mp (ht hw)).2⟩
    have hh := (labels ⟨x,hAS hx⟩ ⟨y,hAS hy⟩).trans
      (delta_eq ⟨x,hAS hx⟩ ⟨y,hAS hy⟩ t hts htc)
    unfold pairDelta at hh
    have hta : t ⊆ A := ht.trans sdiff_subset
    rw [hc _ (insert_subset hx hta) (by rw [card_insert_of_notMem hxt, htc]),
      hc _ (insert_subset hy hta) (by rw [card_insert_of_notMem hyt, htc]),
      change_sum c t x y hxt hyt] at hh
    apply equal_of_add_zero
    rw [add_add_add_comm, hh, add_self_two]
  obtain ⟨R,hRA,hRc⟩ := exists_subset_card_eq (s := A) (n := 4) (by omega)
  have zeroErr : err R = 0 := by
    change f R + ∑ v ∈ R, b v = 0
    rw [hc _ hRA hRc, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ R, (c a + b a) := sum_congr rfl fun v hv => agree v a (hRA hv) ha
      _ = 0 := by
        rw [sum_const, hRc, nsmul_eq_mul]
        rw [show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  refine ⟨b, fun e he hec => ?_⟩
  apply equal_of_add_zero
  exact (hconst e he R (hRA.trans hAS) hec hRc).trans zeroErr


theorem parityOn_of_six_restrictions {f : Finset V → ZMod 2} {S : Finset V}
    (hS : 6 ≤ S.card)
    (localParity : ∀ U ⊆ S, U.card = 6 → HasParityOn f U) :
    HasParityOn f S := by
  apply parityOn_of_small_restrictions hS
  intro U hUS hUc
  obtain ⟨A,hUA,hAS,hAc⟩ := exists_subsuperset_card_eq hUS hUc hS
  obtain ⟨label,hlabel⟩ := localParity A hAS hAc
  exact ⟨label, fun e he hc => hlabel e (he.trans hUA) hc⟩

/-- The indicator of a four-edge, viewed in the field of two elements. -/
def edgeIndicator (H : Hypergraph V) (e : Finset V) : ZMod 2 := if e ∈ H then 1 else 0

noncomputable def labelPart [Fintype V] (b : V → ZMod 2) : Finset V := by
  classical
  exact univ.filter (fun x => b x = 1)

theorem sum_labels_eq_partSize [Fintype V] (b : V → ZMod 2) (e : Finset V) :
    (∑ v ∈ e, b v) = (partSize (labelPart b) e : ZMod 2) := by
  classical
  have perVertex (x : V) : b x = if x ∈ labelPart b then 1 else 0 := by
    have all : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases all (b x) with h | h <;> simp [labelPart, h]
  classical
  simp only [partSize, ← filter_mem_eq_inter]
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [perVertex x]
  split_ifs <;> rfl

theorem edgeIndicator_eq_iff_mem_template [Fintype V] (H : Hypergraph V)
    (b : V → ZMod 2) {e : Finset V} (he : e.card = 4) :
    (edgeIndicator H e = ∑ v ∈ e, b v) ↔ (e ∈ H ↔ e ∈ oddTemplate (labelPart b)) := by
  rw [sum_labels_eq_partSize, mem_oddTemplate_iff, he, eq_self, true_and, edgeIndicator]
  by_cases hg : e ∈ H
  · have one : (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) := rfl
    rw [if_pos hg, one, ZMod.natCast_eq_natCast_iff']
    simp [hg, eq_comm]
  · have zero : (0 : ZMod 2) = ((0 : ℕ) : ZMod 2) := rfl
    rw [if_neg hg, zero, ZMod.natCast_eq_natCast_iff']
    simp only [hg, false_iff]
    omega

/-- The global odd-bipartite conclusion of CHLZZ Lemma 3.3. -/
theorem oddTemplate_of_six_restrictions [Fintype V] (hV : 6 ≤ Fintype.card V)
    (H : Hypergraph V) (hH : Uniform 4 H)
    (localParity : ∀ S : Finset V, S.card = 6 → HasParityOn (edgeIndicator H) S) :
    ∃ X : Finset V, H = oddTemplate X := by
  obtain ⟨b,hb⟩ := parityOn_of_six_restrictions (S := (univ : Finset V)) (by simpa using hV)
    (fun S _ hs => localParity S hs)
  refine ⟨labelPart b, ?_⟩
  ext e
  by_cases he : e.card = 4
  · exact (edgeIndicator_eq_iff_mem_template H b he).mp (hb e (subset_univ _) he)
  · rw [mem_oddTemplate_iff]
    exact iff_of_false (fun h => he (hH e h)) (fun h => he h.1)

end AntiRamsey
