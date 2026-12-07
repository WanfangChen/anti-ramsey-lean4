import AntiRamsey.Basic
import AntiRamsey.CyclicParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! The extremal construction and the lower-bound argument from Lemma 4.1. -/

namespace AntiRamsey

open Finset

theorem mem_oddTemplate_iff {V : Type*} [DecidableEq V] [Fintype V]
    {X e : Finset V} : e ∈ oddTemplate X ↔ e.card = 4 ∧ partSize X e % 2 = 1 := by
  simp [oddTemplate, parityTemplate]

/-- The two ways of counting how many vertices of a cycle window lie in the first part agree. -/
theorem partSize_cycleEdge {V : Type*} [DecidableEq V] {m : ℕ} (hm : 4 ≤ m)
    (z : Fin m ↪ V) (X : Finset V) (i : Fin m) :
    partSize X (cycleEdge z i) = windowCount (fun j => decide (z j ∈ X)) i := by
  let f (d : Nat) := z (cyclicIndex i d)
  have imageEq : cycleEdge z i = (range 4).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨d, hd, hindex⟩ := mem_windowVertices.mp hj
      exact mem_image.mpr ⟨d, mem_range.mpr hd, congrArg z hindex⟩
    · intro hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      exact Finset.mem_map.mpr ⟨cyclicIndex i d, mem_windowVertices.mpr
        ⟨d, mem_range.mp hd, rfl⟩, rfl⟩
  have inj : Set.InjOn f (↑((range 4).filter fun d => f d ∈ X) : Set Nat) := by
    intro a ha b hb hab
    have ha' := mem_range.mp ((mem_filter.mp ha).1)
    have hb' := mem_range.mp ((mem_filter.mp hb).1)
    exact offset_eq i (a := a) (b := b) (by omega) (by omega) (z.injective hab)
  calc
    partSize X (cycleEdge z i) = ((range 4).filter fun d => f d ∈ X).card := by
      rw [partSize, ← filter_mem_eq_inter, imageEq, filter_image, card_image_of_injOn inj]
    _ = ∑ d ∈ range 4, (if f d ∈ X then 1 else 0) := by
      symm
      exact sum_boole (fun d => f d ∈ X) (range 4)
    _ = windowCount (fun j => decide (z j ∈ X)) i := by
      rw [sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0]
      have indicator (P : Prop) [Decidable P] :
          (if P then 1 else 0 : Nat) = (decide P).toNat := by
        by_cases h : P <;> simp [h]
      simp [f, windowCount, indicator, show ∀ q, cycleShift i q = cyclicIndex i q from fun _ => rfl]

/-- Every coloring of the stated extremal form avoids the forbidden rainbow tight cycle. -/
theorem extremalColoring_noRainbowCycle {n m : ℕ} {C : Type*}
    {c : Coloring (Fin n) C} (hc : ExtremalColoring n c)
    (hm : m % 4 = 2) (hmpos : 6 ≤ m) : NoRainbowCycle m c := by
  obtain ⟨X, _, _, gamma, _, _, monochromatic⟩ := hc
  rintro ⟨z, rainbow⟩
  let w (j : Fin m) := decide (z j ∈ X)
  obtain ⟨i, j, distinct, even, same⟩ := two_even_windows m hm hmpos w
  have part_i := partSize_cycleEdge (by omega : 4 ≤ m) z X i
  have part_j := partSize_cycleEdge (by omega : 4 ≤ m) z X j
  obtain ⟨q, hq⟩ := even
  have card_i := card_cycleEdge (by omega : 4 ≤ m) z i
  have card_j := card_cycleEdge (by omega : 4 ≤ m) z j
  have part_bound : partSize X (cycleEdge z i) ≤ 4 := by
    rw [← card_i]
    exact card_le_card inter_subset_left
  have part_i' : partSize X (cycleEdge z i) = q + q := part_i.trans hq
  have part_j' : partSize X (cycleEdge z j) = q + q := part_j.trans (same.symm.trans hq)
  let label : Fin 3 := ⟨q, by omega⟩
  have color_i := monochromatic label (cycleEdge z i) card_i (by
    change partSize X (cycleEdge z i) = 2 * q
    omega)
  have color_j := monochromatic label (cycleEdge z j) card_j (by
    change partSize X (cycleEdge z j) = 2 * q
    omega)
  have member (index : Fin m) : cycleEdge z index ∈ cycleEdges z :=
    mem_image.mpr ⟨index, mem_univ _, rfl⟩
  have conflict := rainbow (member i) (member j) (color_i.trans color_j.symm)
  exact distinct (cycleEdge_injective (by omega : 5 ≤ m) z conflict)

private theorem disjoint_parts {n : ℕ} {X a b : Finset (Fin n)}
    (ha : a ⊆ X) (hb : b ⊆ Xᶜ) : Disjoint a b := by
  apply disjoint_left.mpr
  intro x hxa hxb
  exact (mem_compl.mp (hb hxb)) (ha hxa)

private theorem recover_first_part {n : ℕ} {X a b : Finset (Fin n)}
    (ha : a ⊆ X) (hb : b ⊆ Xᶜ) : (a ∪ b) ∩ X = a := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hmem⟩
    · exact hx
    · exact False.elim ((mem_compl.mp (hb hx)) hmem)
  · exact fun hx => ⟨Or.inl hx, ha hx⟩

private theorem recover_second_part {n : ℕ} {X a b : Finset (Fin n)}
    (ha : a ⊆ X) (hb : b ⊆ Xᶜ) : (a ∪ b) ∩ Xᶜ = b := by
  have ha' : a ⊆ Xᶜᶜ := by simpa using ha
  simpa only [union_comm] using recover_first_part hb ha'

/-- All three even intersection classes occur if each part has at least four vertices. -/
theorem evenClasses_nonempty {n : ℕ} (X : Finset (Fin n))
    (first : 4 ≤ X.card) (second : 4 ≤ Xᶜ.card) (i : Fin 3) :
    ∃ e : Finset (Fin n), e.card = 4 ∧ partSize X e = 2 * i.val := by
  have i_lt := i.isLt
  obtain ⟨a, ha, hca⟩ := exists_subset_card_eq (s := X) (n := 2 * i.val) (by omega)
  obtain ⟨b, hb, hcb⟩ := exists_subset_card_eq (s := Xᶜ) (n := 4 - 2 * i.val) (by omega)
  refine ⟨a ∪ b, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_parts ha hb), hca, hcb]
    omega
  · rw [partSize, recover_first_part ha hb, hca]

private theorem colors_of_partition {n : ℕ} {C : Type*} [DecidableEq C]
    (X : Finset (Fin n)) (c : Coloring (Fin n) C)
    (inj : Set.InjOn c (↑(oddTemplate X) : Set (Finset (Fin n))))
    (gamma : Fin 3 → C) (gamma_inj : Function.Injective gamma)
    (outside : ∀ e ∈ oddTemplate X, ∀ i, c e ≠ gamma i)
    (monochromatic : ∀ (i : Fin 3) (e : Finset (Fin n)),
      e.card = 4 → partSize X e = 2 * i.val → c e = gamma i)
    (present : ∀ i : Fin 3, ∃ e : Finset (Fin n), e.card = 4 ∧ partSize X e = 2 * i.val) :
    colorCount 4 c = (oddTemplate X).card + 3 := by
  let otherColors := (univ : Finset (Fin 3)).image gamma
  have union_image : (completeEdges 4).image c = (oddTemplate X).image c ∪ otherColors := by
    ext col
    simp only [mem_union, mem_image, mem_completeEdges]
    constructor
    · rintro ⟨e, he, rfl⟩
      by_cases odd : partSize X e % 2 = 1
      · exact Or.inl ⟨e, mem_filter.mpr ⟨mem_completeEdges.mpr he, odd⟩, rfl⟩
      · have bounded : partSize X e ≤ 4 := he ▸ card_le_card inter_subset_left
        let i : Fin 3 := ⟨partSize X e / 2, by omega⟩
        have color : c e = gamma i := monochromatic i e he (by
          change partSize X e = 2 * (partSize X e / 2)
          omega)
        exact Or.inr (mem_image.mpr ⟨i, mem_univ _, color.symm⟩)
    · rintro (⟨e, he, rfl⟩ | hcol)
      · exact ⟨e, mem_completeEdges.mp (mem_filter.mp he).1, rfl⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hcol
        obtain ⟨e, he, hpart⟩ := present i
        exact ⟨e, he, monochromatic i e he hpart⟩
  have disjoint : Disjoint ((oddTemplate X).image c) otherColors := by
    apply disjoint_left.mpr
    intro col htemplate hgamma
    obtain ⟨e, he, rfl⟩ := mem_image.mp htemplate
    obtain ⟨i, _, hcol⟩ := mem_image.mp hgamma
    exact outside e he i hcol.symm
  rw [colorCount, union_image, card_union_of_disjoint disjoint, card_image_of_injOn inj]
  simp [otherColors, card_image_of_injective _ gamma_inj]

/-- The color count of every extremal coloring when all maximizing templates
have both parts of size at least four. -/
theorem extremalColoring_colorCount {n : ℕ} {C : Type*} [DecidableEq C]
    {c : Coloring (Fin n) C} (hc : ExtremalColoring n c)
    (large : ∀ X : Finset (Fin n), (oddTemplate X).card = templateBound n →
      4 ≤ X.card ∧ 4 ≤ Xᶜ.card) : colorCount 4 c = templateBound n + 3 := by
  obtain ⟨X, opt, inj, gamma, gamma_inj, outside, monochromatic⟩ := hc
  obtain ⟨first, second⟩ := large X opt
  rw [← opt]
  exact colors_of_partition X c inj gamma gamma_inj outside monochromatic
    (evenClasses_nonempty X first second)

/-- A distinct color for each template edge and one of three fresh colors
for each of the other intersection classes. -/
def templateColoring {n : ℕ} (X : Finset (Fin n)) :
    Coloring (Fin n) (Sum (Finset (Fin n)) (Fin 3)) :=
  fun e => if partSize X e % 2 = 1 then Sum.inl e
    else Sum.inr ⟨min (partSize X e / 2) 2, by omega⟩

private theorem templateColoring_injOn {n : ℕ} (X : Finset (Fin n)) :
    Set.InjOn (templateColoring X) (↑(oddTemplate X) : Set (Finset (Fin n))) := by
  intro e he e' he' h
  change e ∈ oddTemplate X at he
  change e' ∈ oddTemplate X at he'
  have odd := (mem_oddTemplate_iff.mp he).2
  have odd' := (mem_oddTemplate_iff.mp he').2
  exact Sum.inl.inj (by simpa only [templateColoring, if_pos odd, if_pos odd'] using h)

private theorem templateColoring_fresh {n : ℕ} (X : Finset (Fin n))
    (e : Finset (Fin n)) (he : e ∈ oddTemplate X) (i : Fin 3) :
    templateColoring X e ≠ Sum.inr i := by
  have odd := (mem_oddTemplate_iff.mp he).2
  simp [templateColoring, odd]

private theorem templateColoring_even {n : ℕ} (X : Finset (Fin n)) (i : Fin 3)
    (e : Finset (Fin n)) (h : partSize X e = 2 * i.val) :
    templateColoring X e = Sum.inr i := by
  have i_lt := i.isLt
  have even : partSize X e % 2 ≠ 1 := by omega
  simp only [templateColoring, if_neg even, Sum.inr.injEq]
  apply Fin.ext
  change min (partSize X e / 2) 2 = i.val
  have hdiv : partSize X e / 2 = i.val := by omega
  rw [hdiv, min_eq_left (by omega)]

theorem templateColoring_extremal {n : ℕ} (X : Finset (Fin n))
    (hopt : (oddTemplate X).card = templateBound n) :
    ExtremalColoring n (templateColoring X) :=
  ⟨X, hopt, templateColoring_injOn X, Sum.inr, Sum.inr_injective, templateColoring_fresh X,
    fun i e _ h => templateColoring_even X i e h⟩

/-- A maximizing template with both parts of sufficient size gives a coloring
realizing the lower bound, with no assumption about the upper-bound proof. -/
theorem lower_bound_construction {n m : ℕ} (X : Finset (Fin n))
    (hopt : (oddTemplate X).card = templateBound n)
    (first : 4 ≤ X.card) (second : 4 ≤ Xᶜ.card)
    (hm : m % 4 = 2) (hmpos : 6 ≤ m) :
    ∃ c : Coloring (Fin n) (Sum (Finset (Fin n)) (Fin 3)),
      ExtremalColoring n c ∧ NoRainbowCycle m c ∧ colorCount 4 c = templateBound n + 3 := by
  have good := templateColoring_extremal X hopt
  refine ⟨templateColoring X, good, extremalColoring_noRainbowCycle good hm hmpos, ?_⟩
  rw [← hopt]
  exact colors_of_partition X (templateColoring X) (templateColoring_injOn X)
    Sum.inr Sum.inr_injective (templateColoring_fresh X)
    (fun i e _ h => templateColoring_even X i e h) (evenClasses_nonempty X first second)

theorem exists_maximizing_template (n : ℕ) :
    ∃ X : Finset (Fin n), (oddTemplate X).card = templateBound n := by
  obtain ⟨X, hmem, greatest⟩ := exists_max_image (univ : Finset (Finset (Fin n)))
    (fun X => (oddTemplate X).card) univ_nonempty
  refine ⟨X, ?_⟩
  unfold templateBound
  exact le_antisymm (Finset.le_sup (f := fun Y => (oddTemplate Y).card) hmem)
    (Finset.sup_le greatest)

theorem card_partSize_class {n : ℕ} (X : Finset (Fin n)) (p : ℕ) (hp : p ≤ 4) :
    ((completeEdges 4).filter fun e => partSize X e = p).card =
      X.card.choose p * Xᶜ.card.choose (4 - p) := by
  let parts := (X.powersetCard p).product (Xᶜ.powersetCard (4 - p))
  let glue (pair : Finset (Fin n) × Finset (Fin n)) := pair.1 ∪ pair.2
  have image : ((completeEdges 4).filter fun e => partSize X e = p) = parts.image glue := by
    ext e
    constructor
    · intro he
      have he4 := mem_completeEdges.mp (mem_filter.mp he).1
      have hfirst : (e ∩ X).card = p := (mem_filter.mp he).2
      have recover : (e ∩ X) ∪ (e ∩ Xᶜ) = e := by
        ext x
        by_cases hmem : x ∈ X <;> simp [hmem]
      have partsum := card_union_of_disjoint
        (disjoint_parts (a := e ∩ X) inter_subset_right (b := e ∩ Xᶜ) inter_subset_right)
      rw [recover, he4, hfirst] at partsum
      refine mem_image.mpr ⟨(e ∩ X, e ∩ Xᶜ), mem_product.mpr ⟨?_, ?_⟩, recover⟩
      · exact mem_powersetCard.mpr ⟨inter_subset_right, hfirst⟩
      · refine mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩
        change (e ∩ Xᶜ).card = 4 - p
        omega
    · intro he
      obtain ⟨⟨a, b⟩, hpairs, rfl⟩ := mem_image.mp he
      obtain ⟨ha, hb⟩ := mem_product.mp hpairs
      obtain ⟨haX, hac⟩ := mem_powersetCard.mp ha
      obtain ⟨hbX, hbc⟩ := mem_powersetCard.mp hb
      change a ∪ b ∈ (completeEdges 4).filter _
      refine mem_filter.mpr ⟨mem_completeEdges.mpr ?_, ?_⟩
      · rw [card_union_of_disjoint (disjoint_parts haX hbX), hac, hbc]
        omega
      · rw [partSize, recover_first_part haX hbX, hac]
  have inj : Set.InjOn glue (↑parts : Set (Finset (Fin n) × Finset (Fin n))) := by
    intro a ha b hb same
    change a ∈ parts at ha
    change b ∈ parts at hb
    have haX := (mem_powersetCard.mp (mem_product.mp ha).1).1
    have haY := (mem_powersetCard.mp (mem_product.mp ha).2).1
    have hbX := (mem_powersetCard.mp (mem_product.mp hb).1).1
    have hbY := (mem_powersetCard.mp (mem_product.mp hb).2).1
    change a.1 ∪ a.2 = b.1 ∪ b.2 at same
    apply Prod.ext
    · exact (recover_first_part haX haY).symm.trans
        ((congrArg (fun e : Finset (Fin n) => e ∩ X) same).trans (recover_first_part hbX hbY))
    · exact (recover_second_part haX haY).symm.trans
        ((congrArg (fun e : Finset (Fin n) => e ∩ Xᶜ) same).trans (recover_second_part hbX hbY))
  rw [image, card_image_of_injOn inj]
  simp [parts]

/-- Exact count of odd-bipartite edges by the two odd intersection sizes. -/
theorem card_oddTemplate {n : ℕ} (X : Finset (Fin n)) :
    (oddTemplate X).card = X.card * Xᶜ.card.choose 3 + X.card.choose 3 * Xᶜ.card := by
  let first := (completeEdges 4 (V := Fin n)).filter fun e => partSize X e = 1
  let third := (completeEdges 4 (V := Fin n)).filter fun e => partSize X e = 3
  have union : oddTemplate X = first ∪ third := by
    ext e
    simp only [first, third, mem_oddTemplate_iff, mem_union, mem_filter, mem_completeEdges]
    have bound : partSize X e ≤ e.card := card_le_card inter_subset_left
    omega
  have disjoint : Disjoint first third := by
    apply disjoint_left.mpr
    intro e he hf
    have h₁ : partSize X e = 1 := (mem_filter.mp he).2
    have h₃ : partSize X e = 3 := (mem_filter.mp hf).2
    omega
  rw [union, card_union_of_disjoint disjoint]
  rw [show first.card = _ from card_partSize_class X 1 (by decide),
      show third.card = _ from card_partSize_class X 3 (by decide)]
  simp

/-- Multiplying the binomial coefficient for triples by six counts their orderings. -/
theorem choose_three_scaled (d : ℕ) :
    6 * (d + 3).choose 3 = (d + 3) * (d + 2) * (d + 1) := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose (d + 3) 3).symm
  change 6 * (d + 3).choose 3 = _ at h
  rw [h, Nat.descFactorial_succ _ 2, Nat.descFactorial_succ _ 1, Nat.descFactorial_one]
  rw [show d + 3 - 2 = d + 1 by omega, show d + 3 - 1 = d + 2 by omega]
  ring

private theorem compare_choose_three (n : ℕ) (large : 64 ≤ n) :
    3 * n.choose 3 + n < 4 * (n - 4).choose 3 := by
  let d := n - 64
  have hn : n = d + 64 := by omega
  have hsmall := choose_three_scaled (d + 61)
  have hlarge := choose_three_scaled (d + 57)
  have step : 3 * ((d + 61 + 3) * (d + 61 + 2) * (d + 61 + 1)) + 6 * n <
      4 * ((d + 57 + 3) * (d + 57 + 2) * (d + 57 + 1)) := by
    rw [hn]
    ring_nf
    omega
  rw [← hsmall, ← hlarge,
      show d + 61 + 3 = n by omega, show d + 57 + 3 = n - 4 by omega] at step
  omega

private theorem small_part_bound {n : ℕ} (X : Finset (Fin n)) (small : X.card ≤ 3) :
    (oddTemplate X).card ≤ 3 * n.choose 3 + n := by
  have bound : Xᶜ.card ≤ n := by simpa using card_le_univ Xᶜ
  have cX : X.card.choose 3 ≤ 1 := by simpa using Nat.choose_le_choose 3 small
  have cY := Nat.choose_le_choose 3 bound
  rw [card_oddTemplate]
  simpa using Nat.add_le_add (Nat.mul_le_mul small cY) (Nat.mul_le_mul cX bound)

private theorem oddTemplate_compl_card {n : ℕ} (X : Finset (Fin n)) :
    (oddTemplate Xᶜ).card = (oddTemplate X).card := by
  rw [card_oddTemplate, card_oddTemplate, compl_compl]
  ring

/-- Every maximizing partition has enough vertices in both parts to realize
all three even intersection classes. The bound of 64 is sufficient here. -/
theorem maximizing_template_parts_large {n : ℕ} (large : 64 ≤ n)
    (X : Finset (Fin n)) (opt : (oddTemplate X).card = templateBound n) :
    4 ≤ X.card ∧ 4 ≤ Xᶜ.card := by
  obtain ⟨Z, _, hZ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 4)
    (by simpa only [card_univ, Fintype.card_fin] using (show 4 ≤ n by omega))
  have hZcompl : Zᶜ.card = n - 4 := by simp [card_compl, hZ]
  have hZbound : 4 * (n - 4).choose 3 ≤ (oddTemplate Z).card := by
    rw [card_oddTemplate, hZ, hZcompl]
    omega
  have hZopt : (oddTemplate Z).card ≤ templateBound n :=
    Finset.le_sup (f := fun Y => (oddTemplate Y).card) (mem_univ Z)
  have hlarge := compare_choose_three n large
  have impossible (Y : Finset (Fin n)) (hy : (oddTemplate Y).card = templateBound n)
      (hySmall : Y.card ≤ 3) : False := by
    have hY := small_part_bound Y hySmall
    omega
  constructor
  · by_contra h
    exact impossible X opt (by omega)
  · by_contra h
    exact impossible Xᶜ ((oddTemplate_compl_card X).trans opt) (by omega)

/-- Forward direction of Lemma 4.1, including the exact number of colors. -/
theorem extremalColoring_lower_bound {n m : ℕ} {C : Type*} [DecidableEq C]
    {c : Coloring (Fin n) C} (large : 64 ≤ n) (hc : ExtremalColoring n c)
    (hm : m % 4 = 2) (hmpos : 6 ≤ m) :
    NoRainbowCycle m c ∧ colorCount 4 c = templateBound n + 3 :=
  ⟨extremalColoring_noRainbowCycle hc hm hmpos,
    extremalColoring_colorCount hc (maximizing_template_parts_large large)⟩

/-- For all large ground sets, an explicit coloring attains the claimed lower bound. -/
theorem lower_bound {n m : ℕ} (large : 64 ≤ n) (hm : m % 4 = 2) (hmpos : 6 ≤ m) :
    ∃ c : Coloring (Fin n) (Sum (Finset (Fin n)) (Fin 3)),
      ExtremalColoring n c ∧ NoRainbowCycle m c ∧ colorCount 4 c = templateBound n + 3 := by
  obtain ⟨X, opt⟩ := exists_maximizing_template n
  obtain ⟨first, second⟩ := maximizing_template_parts_large large X opt
  exact lower_bound_construction X opt first second hm hmpos


end AntiRamsey
