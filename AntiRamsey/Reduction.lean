import AntiRamsey.Basic
import AntiRamsey.ProgressiveInduction
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage

/-! The minimum-degree reduction (paper Lemma 4.2) for the concrete
anti-Ramsey coloring model. -/

namespace AntiRamsey

open Finset

variable {V W C : Type*} [DecidableEq V] [DecidableEq W]

def restrictColoring (f : V ↪ W) (c : Coloring W C) : Coloring V C :=
  fun e => c (e.map f)

theorem noRainbow_restrict {m : ℕ} (f : V ↪ W) {c : Coloring W C}
    (h : NoRainbowCycle m c) : NoRainbowCycle m (restrictColoring f c) := by
  intro ⟨z, hz⟩
  apply h
  refine ⟨z.trans f, ?_⟩
  intro e he e' he' hc
  change e ∈ Finset.univ.image (cycleEdge (z.trans f)) at he
  change e' ∈ Finset.univ.image (cycleEdge (z.trans f)) at he'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he'
  have hi : cycleEdge z i ∈ cycleEdges z := Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hj : cycleEdge z j ∈ cycleEdges z := Finset.mem_image.mpr ⟨j, mem_univ _, rfl⟩
  have hcolors : restrictColoring f c (cycleEdge z i) =
      restrictColoring f c (cycleEdge z j) := by
    simpa only [restrictColoring, cycleEdge, Finset.map_map] using hc
  have hh := hz hi hj hcolors
  simpa only [cycleEdge, Finset.map_map] using congrArg (Finset.map f) hh

theorem surviving_colors_le {n : ℕ} [DecidableEq C] {c : Coloring (Fin (n + 1)) C}
    {R : Hypergraph (Fin (n + 1))} (hR : Represents 4 c R) (v : Fin (n + 1)) :
    R.card ≤ colorCount 4 (restrictColoring v.succAboveEmb c) + degree R {v} := by
  classical
  let f := v.succAboveEmb
  let S := R.filter fun e => v ∉ e
  change R.card ≤ colorCount 4 (restrictColoring f c) + degree R {v}
  have hsub : S.image c ⊆ (completeEdges 4).image (restrictColoring f c) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    have ⟨heR, hev⟩ : e ∈ R ∧ v ∉ e := Finset.mem_filter.mp he
    let e₀ := e.preimage f f.injective.injOn
    have hmap : e₀.map f = e := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hy
      · intro hx
        have hne : x ≠ v := fun eq => hev (eq ▸ hx)
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hne
        refine Finset.mem_map.mpr ⟨y, Finset.mem_preimage.mpr ?_, hy⟩
        change v.succAbove y ∈ e
        simpa only [hy] using hx
    have hcard : e₀.card = 4 := by
      rw [← Finset.card_map (f := f), hmap]
      exact hR.1 e heR
    exact Finset.mem_image.mpr
      ⟨e₀, mem_completeEdges.mpr hcard, congrArg c hmap⟩
  have hinj : Set.InjOn c (↑S : Set (Finset (Fin (n + 1)))) :=
    fun _ hx _ hy hxy => hR.2.1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have hs : S.card ≤ colorCount 4 (restrictColoring f c) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hd : degree R {v} = (R.filter fun e => v ∈ e).card := by
    simp [degree]
  have hpartition := Finset.card_filter_add_card_filter_not (s := R) (p := fun e => v ∈ e)
  change (R.filter (fun e => v ∈ e)).card + S.card = R.card at hpartition
  omega

/-- The minimum-degree version of the upper bound in Section 4.2. -/
def ReducedUpperBound (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (c : Coloring (Fin n) ℕ) (R : Hypergraph (Fin n)),
    NoRainbowCycle (4 * k + 2) c → Represents 4 c R →
    (∀ v : Fin n, templateBound n - templateBound (n - 1) ≤ degree R {v}) →
    templateBound n + 3 ≤ R.card → R.card = templateBound n + 3 ∧ ExtremalColoring n c

theorem upper_of_reduced (k : ℕ) (h : ReducedUpperBound k) :
    ∃ N, ∀ n ≥ N, ∀ c : Coloring (Fin n) ℕ, NoRainbowCycle (4 * k + 2) c →
      colorCount 4 c ≤ templateBound n + 3 ∧
      (colorCount 4 c = templateBound n + 3 → ExtremalColoring n c) := by
  classical
  obtain ⟨N, hN⟩ := h
  let State (n : ℕ) := {c : Coloring (Fin n) ℕ // NoRainbowCycle (4 * k + 2) c}
  let size {n : ℕ} (c : State n) := colorCount 4 c.val
  let dense {n : ℕ} (c : State n) :=
    ∃ R : Hypergraph (Fin n), Represents 4 c.val R ∧
      ∀ v : Fin n, templateBound n - templateBound (n - 1) ≤ degree R {v}
  let extremal {n : ℕ} (c : State n) := ExtremalColoring n c.val
  let cap := (completeEdges 4 : Hypergraph (Fin N)).card
  have hcap (x : State N) : size x ≤ cap := Finset.card_image_le
  have hreduced (n : ℕ) (hn : n ≥ N) (x : State n) (hd : dense x)
      (hs : templateBound n + 3 ≤ size x) :
      size x = templateBound n + 3 ∧ extremal x := by
    obtain ⟨R, hR, hdeg⟩ := hd
    have hcard : R.card = size x := card_of_represents hR
    have hx := hN n hn x.val R x.property hR hdeg (by omega)
    rwa [hcard] at hx
  have hdelete (n : ℕ) (_ : n ≥ N) (x : State (n + 1)) (hd : ¬dense x) :
      ∃ y : State n, size x + templateBound n < size y + templateBound (n + 1) := by
    obtain ⟨R, hR⟩ := exists_representative 4 x.val
    have low : ∃ v : Fin (n + 1), degree R {v} < templateBound (n + 1) - templateBound n := by
      by_contra hn
      apply hd
      refine ⟨R, hR, fun v => ?_⟩
      exact Nat.le_of_not_gt (fun hv => hn ⟨v, hv⟩)
    obtain ⟨v, hv⟩ := low
    let y : State n := ⟨restrictColoring v.succAboveEmb x.val,
      noRainbow_restrict v.succAboveEmb x.property⟩
    refine ⟨y, ?_⟩
    have hcard : R.card = size x := card_of_represents hR
    have hs : R.card ≤ size y + degree R {v} := surviving_colors_le hR v
    omega
  refine ⟨N + cap + 1, fun n hn c hc => ?_⟩
  exact progressiveInduction templateBound @size @dense @extremal
    hcap hreduced hdelete n hn (⟨c, hc⟩ : State n)

end AntiRamsey
