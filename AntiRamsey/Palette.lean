import AntiRamsey.Main

/-! Transfer the equality characterization to any type of colors. -/

namespace AntiRamsey

open Finset

/-- The extremal characterization holds in an arbitrary color palette, by
enumerating just the colors used on the complete four-uniform hypergraph. -/
theorem main_colorings {k : ℕ} (hk : 1 ≤ k) (hMain : MainTheorem k)
    {C : Type*} [DecidableEq C] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c : Coloring (Fin n) C,
      (NoRainbowCycle (cycleLength k) c ∧ colorCount 4 c = templateBound n + 3) ↔
        ExtremalColoring n c := by
  classical
  obtain ⟨N,hN⟩ := hMain
  refine ⟨max N 64, fun n hn c => ⟨?_, ?_⟩⟩
  · rintro ⟨hNo,hCount⟩
    let used := (completeEdges 4).image c
    let code : C → ℕ := fun d => if hd : d ∈ used then
      (Fintype.equivFin ↥used ⟨d,hd⟩).val else 0
    let normalized : Coloring (Fin n) ℕ := code ∘ c
    have injectiveUsed : Set.InjOn code (↑used : Set C) := by
      intro d hd e he eq
      change d ∈ used at hd
      change e ∈ used at he
      simp only [code, dif_pos hd, dif_pos he] at eq
      exact congrArg Subtype.val ((Fintype.equivFin ↥used).injective (Fin.ext eq))
    have normalized_count : colorCount 4 normalized = colorCount 4 c := by
      unfold colorCount normalized
      rw [← image_image, card_image_of_injOn injectiveUsed]
    have code_eq {e f : Finset (Fin n)} (he : e.card = 4) (hf : f.card = 4) :
        normalized e = normalized f ↔ c e = c f := by
      constructor
      · exact injectiveUsed
          (mem_image.mpr ⟨e,mem_completeEdges.mpr he,rfl⟩)
          (mem_image.mpr ⟨f,mem_completeEdges.mpr hf,rfl⟩)
      · exact congrArg code
    have normalized_NR : NoRainbowCycle (4*k+2) normalized := by
      intro ⟨z,hz⟩
      apply hNo
      refine ⟨z, fun e he f hf h => hz he hf (congrArg code h)⟩
    have hNorm := ((hN n (by omega)).2 normalized).mp
      ⟨normalized_NR, normalized_count.trans hCount⟩
    obtain ⟨X,hX,hXT,γ,hγ,hfresh,hclass⟩ := hNorm
    obtain ⟨hX₁,hX₂⟩ := maximizing_template_parts_large (by omega : 64 ≤ n) X hX
    let chosenEdge (i : Fin 3) := (evenClasses_nonempty X hX₁ hX₂ i).choose
    have chosen_card (i : Fin 3) : (chosenEdge i).card = 4 :=
      (evenClasses_nonempty X hX₁ hX₂ i).choose_spec.1
    have chosen_class (i : Fin 3) : normalized (chosenEdge i) = γ i :=
      hclass i (chosenEdge i) (chosen_card i) (evenClasses_nonempty X hX₁ hX₂ i).choose_spec.2
    refine ⟨X,hX,?_,c ∘ chosenEdge,?_,?_,?_⟩
    · intro e he f hf h
      exact hXT he hf (congrArg code h)
    · intro i j h
      apply hγ
      exact (chosen_class i).symm.trans ((congrArg code h).trans (chosen_class j))
    · intro e he i h
      exact hfresh e he i ((congrArg code h).trans (chosen_class i))
    · intro i e he hp
      exact (code_eq he (chosen_card i)).mp ((hclass i e he hp).trans (chosen_class i).symm)
  · intro h
    have hm : cycleLength k % 4 = 2 := by unfold cycleLength; omega
    have hpos : 6 ≤ cycleLength k := by unfold cycleLength; omega
    exact extremalColoring_lower_bound (by omega : 64 ≤ n) h hm hpos

end AntiRamsey
