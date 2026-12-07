import AntiRamsey.CycleBlowup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-! Dense sets of ordered tuples contain complete partite grids. -/

namespace AntiRamsey

open Finset

private noncomputable def firstCoordinates {q n : ℕ}
    (S : Finset (Fin (q+1) → Fin n)) (f : Fin q → Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun x => Fin.cons x f ∈ S

private theorem sum_firstCoordinates {q n : ℕ} (S : Finset (Fin (q+1) → Fin n)) :
    ∑ f : Fin q → Fin n, (firstCoordinates S f).card = S.card := by
  classical
  let prepend (f : Fin q → Fin n) : Fin n ↪ (Fin (q+1) → Fin n) :=
    ⟨fun x => Fin.cons x f, fun _ _ h => congrFun h 0⟩
  let row (f : Fin q → Fin n) := (firstCoordinates S f).map (prepend f)
  have hdis : (↑(univ : Finset (Fin q → Fin n)) : Set (Fin q → Fin n)).PairwiseDisjoint row := by
    intro f _ g _ hfg
    apply disjoint_left.mpr
    intro z hf hg
    obtain ⟨x,_,rfl⟩ := mem_map.mp hf
    obtain ⟨y,_,he⟩ := mem_map.mp hg
    change (@Fin.cons q (fun _ => Fin n) y g) = (@Fin.cons q (fun _ => Fin n) x f) at he
    exact hfg (by simpa using (congrArg (fun z : Fin (q+1) → Fin n => Fin.tail z) he).symm)
  have cover : univ.biUnion row = S := by
    ext z
    constructor
    · intro hz
      obtain ⟨f,_,hf⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hf
      exact (mem_filter.mp hx).2
    · intro hz
      exact mem_biUnion.mpr ⟨Fin.tail z, mem_univ _,
        mem_map.mpr ⟨z 0, mem_filter.mpr ⟨mem_univ _, by simpa using hz⟩, Fin.cons_self_tail z⟩⟩
  calc
    _ = ∑ f : Fin q → Fin n, (row f).card := sum_congr rfl fun _ _ => (card_map _).symm
    _ = _ := (card_biUnion hdis).symm.trans (congrArg Finset.card cover)

private theorem good_prefix_card {q n : ℕ} (hn : 0 < n)
    (S : Finset (Fin (q+1) → Fin n)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hS : δ * (n : ℝ)^(q+1) ≤ (S.card : ℝ)) :
    (δ/2) * (n : ℝ)^q ≤
      ((univ.filter fun f => (δ/2) * n ≤ ((firstCoordinates S f).card : ℝ)).card : ℝ) := by
  classical
  let good := univ.filter fun f => (δ/2) * n ≤ ((firstCoordinates S f).card : ℝ)
  let small := univ.filter fun f => ¬ ((δ/2) * n ≤ ((firstCoordinates S f).card : ℝ))
  have hsplit : good ∪ small = (univ : Finset (Fin q → Fin n)) := by
    ext f
    simp only [good, small, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact Classical.em _
  have hdis : Disjoint good small := by
    apply disjoint_left.mpr
    intro f hg hs
    exact (mem_filter.mp hs).2 (mem_filter.mp hg).2
  have hsmall : (small.card : ℝ) ≤ (n : ℝ)^q := by
    have hs := card_le_univ small
    simp only [Fintype.card_fun, Fintype.card_fin] at hs
    exact_mod_cast hs
  have hgoodSum : ∑ f ∈ good, ((firstCoordinates S f).card : ℝ) ≤ (good.card : ℝ) * n := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun f _ => by exact_mod_cast
      (show (firstCoordinates S f).card ≤ n by simpa using card_le_univ (firstCoordinates S f)))
  have hsmallSum : ∑ f ∈ small, ((firstCoordinates S f).card : ℝ) ≤
      (n : ℝ)^q * ((δ/2)*n) := calc
    _ ≤ ∑ _ ∈ small, (δ/2)*n := sum_le_sum
      (fun f hf => le_of_lt (lt_of_not_ge (mem_filter.mp hf).2))
    _ = (small.card : ℝ) * ((δ/2)*n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  have hcard : (S.card : ℝ) =
      (∑ f ∈ good, ((firstCoordinates S f).card : ℝ)) +
      (∑ f ∈ small, ((firstCoordinates S f).card : ℝ)) := by
    rw [← sum_union hdis, hsplit, ← Nat.cast_sum, sum_firstCoordinates]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hn'
  change ((δ/2) * (n : ℝ)^q) * n ≤ (good.card : ℝ) * n
  rw [pow_succ] at hS
  linarith

private theorem subsets_count {n t : ℕ} (δ : ℝ) (hδ : 0 < δ) (N : Finset (Fin n))
    (hlarge : 4 * (t : ℝ) ≤ δ * (n : ℝ)) (hN : (δ/2) * n ≤ (N.card : ℝ)) :
    ((δ/4)^t / (t.factorial : ℝ)) * (n : ℝ)^t ≤ ((N.powersetCard t).card : ℝ) := by
  have hshift : (δ/4) * n ≤ ((N.card + 1 - t : ℕ) : ℝ) := by
    have hh : (N.card : ℝ) ≤ ((N.card + 1 - t : ℕ) : ℝ) + t := by
      exact_mod_cast (show N.card ≤ (N.card + 1 - t) + t by omega)
    linarith
  have hchoose := Nat.pow_le_choose (α := ℝ) t N.card
  rw [card_powersetCard]
  calc
    ((δ/4)^t / (t.factorial : ℝ)) * (n : ℝ)^t =
        ((δ/4)*n)^t / (t.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ ((N.card + 1 - t : ℕ) : ℝ)^t / (t.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hshift _) (by positivity)
    _ ≤ _ := hchoose

private theorem sum_interchange_subsets {q n t : ℕ}
    (good : Finset (Fin q → Fin n)) (neighbors : (Fin q → Fin n) → Finset (Fin n)) :
    ∑ f ∈ good, ((neighbors f).powersetCard t).card =
      ∑ T ∈ (completeEdges t : Hypergraph (Fin n)), (good.filter fun f => T ⊆ neighbors f).card := by
  classical
  let C : Hypergraph (Fin n) := completeEdges t
  have eqf (f : Fin q → Fin n) :
      (neighbors f).powersetCard t = C.filter (· ⊆ neighbors f) := by
    ext T
    simp only [mem_powersetCard, mem_filter, C, mem_completeEdges]
    exact and_comm
  simp_rw [eqf, card_filter]
  exact sum_comm


/-- An injective tuple family of positive density contains a complete grid
with a prescribed number of choices in every coordinate. -/
theorem exists_dense_grid (q t : ℕ) (ht : 0 < t) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset (Fin q → Fin n),
      (∀ f ∈ S, Function.Injective f) → δ * (n : ℝ)^q ≤ (S.card : ℝ) →
      ∃ B : Fin q → Finset (Fin n), (∀ i, (B i).card = t) ∧
        (∀ f : Fin q → Fin n, (∀ i, f i ∈ B i) → f ∈ S) := by
  classical
  induction q generalizing δ with
  | zero =>
    refine ⟨0, fun n _ S _ hS => ?_⟩
    have hpos : 0 < S.card := by
      have hr : (0 : ℝ) < (S.card : ℝ) := (by simpa using hδ : 0 < δ * (n : ℝ)^0).trans_le hS
      exact_mod_cast hr
    obtain ⟨f,hf⟩ := card_pos.mp hpos
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun g _ => ?_⟩
    rwa [Subsingleton.elim g f]
  | succ q ih =>
    let c : ℝ := (δ/4)^t / (t.factorial : ℝ)
    let θ : ℝ := (δ/2) * c
    have hc : 0 < c := by dsimp [c]; positivity
    have hθ : 0 < θ := by dsimp [θ]; positivity
    obtain ⟨N₀,hind⟩ := ih θ hθ
    obtain ⟨N₁,hN₁⟩ := exists_nat_ge (4 * (t : ℝ) / δ)
    refine ⟨max N₀ (max N₁ (t+1)), ?_⟩
    intro n hn S hinj hS
    have hnp : 0 < n := by omega
    have hn₀ : N₀ ≤ n := by omega
    have hn₁ : (N₁ : ℝ) ≤ n := by exact_mod_cast (show N₁ ≤ n by omega)
    have hlarge : 4 * (t : ℝ) ≤ δ * (n : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hδ).mp (hN₁.trans hn₁)
    let good := univ.filter fun f => (δ/2) * n ≤ ((firstCoordinates S f).card : ℝ)
    let choices : Hypergraph (Fin n) := completeEdges t
    let common (T : Finset (Fin n)) := good.filter fun f => T ⊆ firstCoordinates S f
    have hg : (δ/2) * (n : ℝ)^q ≤ (good.card : ℝ) := good_prefix_card hnp S δ hδ.le hS
    have hlower : θ * (n : ℝ)^q * (n : ℝ)^t ≤
        ∑ T ∈ choices, ((common T).card : ℝ) := calc
      _ = ((δ/2) * (n : ℝ)^q) * (c * (n : ℝ)^t) := by dsimp [θ]; ring
      _ ≤ (good.card : ℝ) * (c * (n : ℝ)^t) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      _ = ∑ _ ∈ good, c * (n : ℝ)^t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ good, (((firstCoordinates S f).powersetCard t).card : ℝ) :=
        sum_le_sum fun f hf => subsets_count δ hδ _ hlarge (mem_filter.mp hf).2
      _ = _ := by
        rw [← Nat.cast_sum, ← Nat.cast_sum]
        exact_mod_cast sum_interchange_subsets good (firstCoordinates S)
    have hchoices : (choices.card : ℝ) ≤ (n : ℝ)^t := by
      have hn' : choices.card ≤ n^t := by simpa [choices, completeEdges] using Nat.choose_le_pow n t
      exact_mod_cast hn'
    have hp : choices.Nonempty := by
      apply card_pos.mp
      have h : t ≤ n := by omega
      simpa [choices, completeEdges] using Nat.choose_pos h
    have hex : ∃ T ∈ choices, θ * (n : ℝ)^q ≤ ((common T).card : ℝ) := by
      by_contra! hnex
      have hlt : (∑ T ∈ choices, ((common T).card : ℝ)) <
          ∑ _ ∈ choices, θ * (n : ℝ)^q := sum_lt_sum_of_nonempty hp hnex
      rw [sum_const, nsmul_eq_mul, mul_comm (choices.card : ℝ)] at hlt
      exact (not_lt_of_ge hlower) (hlt.trans_le (mul_le_mul_of_nonneg_left hchoices (by positivity)))
    obtain ⟨T,hT,hcommon⟩ := hex
    have hTc := mem_completeEdges.mp hT
    obtain ⟨a,ha⟩ := card_pos.mp (hTc ▸ ht)
    have hinj' (f : Fin q → Fin n) (hf : f ∈ common T) : Function.Injective f := by
      have hsub := (mem_filter.mp hf).2
      let z : Fin (q+1) → Fin n := Fin.cons a f
      have hfull := hinj z (mem_filter.mp (hsub ha)).2
      intro i j he
      exact Fin.succ_injective _ (hfull (show z i.succ = z j.succ from he))
    obtain ⟨B,hB,hBfull⟩ := hind n hn₀ (common T) hinj' hcommon
    refine ⟨Fin.cons T B, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hTc
      | succ i => exact hB i
    · intro f hf
      have hpref := hBfull (Fin.tail f) (fun i => hf i.succ)
      have hfirst : f 0 ∈ T := hf 0
      have hsub := (mem_filter.mp hpref).2
      simpa using (mem_filter.mp (hsub hfirst)).2


/-- Positive density of injective copies yields an injective copy of every
fixed blowup of the pattern. -/
theorem exists_blowup_of_dense_copies {q : ℕ} (F : Hypergraph (Fin q)) (t : ℕ)
    (ht : 0 < t) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : Hypergraph (Fin n),
      δ * (n : ℝ)^q ≤ (copyCount F G : ℝ) →
      ∃ g : Fin q × Fin t ↪ Fin n, copyEdges g (CycleBlowup.blowup F t) ⊆ G := by
  classical
  obtain ⟨N,hN⟩ := exists_dense_grid q t ht δ hδ
  refine ⟨N, fun n hn G hG => ?_⟩
  let labeled : Finset (Fin q ↪ Fin n) :=
    univ.filter fun z => copyEdges z F ⊆ G
  let forget (z : Fin q ↪ Fin n) : Fin q → Fin n := z
  let S := labeled.image forget
  have S_inj (f : Fin q → Fin n) (hf : f ∈ S) : Function.Injective f := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hf
    exact z.injective
  have forget_inj : Function.Injective forget := by
    intro u v h
    exact Function.Embedding.ext (congrFun h)
  have S_card : S.card = copyCount F G := card_image_of_injective _ forget_inj
  obtain ⟨B,hB,hbox⟩ := hN n hn S S_inj (by rwa [S_card])
  let index (i : Fin q) : Fin t ≃ ↥(B i) := (Finset.equivFinOfCardEq (hB i)).symm
  let value (p : Fin q × Fin t) : Fin n := (index p.1 p.2).val
  have value_mem (p : Fin q × Fin t) : value p ∈ B p.1 := (index p.1 p.2).property
  have extend (edge : Finset (Fin q × Fin t))
      (inj : Set.InjOn Prod.fst (↑edge : Set (Fin q × Fin t))) :
      ∃ f : Fin q → Fin n, (∀ i, f i ∈ B i) ∧ ∀ p ∈ edge, f p.1 = value p := by
    let f (i : Fin q) := if h : ∃ p ∈ edge, p.1 = i then value h.choose
      else value (i, ⟨0, ht⟩)
    refine ⟨f, ?_, ?_⟩
    · intro i
      by_cases h : ∃ p ∈ edge, p.1 = i
      · rw [show f i = value h.choose from dif_pos h]
        have hm := value_mem h.choose
        rw [h.choose_spec.2] at hm
        exact hm
      · rw [show f i = value (i, ⟨0, ht⟩) from dif_neg h]
        exact value_mem _
    · intro p hp
      have h : ∃ p' ∈ edge, p'.1 = p.1 := ⟨p,hp,rfl⟩
      have heq := inj h.choose_spec.1 hp h.choose_spec.2
      rw [show f p.1 = value h.choose from dif_pos h, heq]
  have value_inj : Function.Injective value := by
    intro p u eq
    by_cases h : p.1 = u.1
    · rcases p with ⟨i,j⟩
      rcases u with ⟨i',j'⟩
      change i = i' at h
      subst i'
      exact congrArg (fun w => (i,w)) ((index i).injective (Subtype.ext eq))
    · have hpair : Set.InjOn Prod.fst (↑({p,u} : Finset (Fin q × Fin t)) : Set (Fin q × Fin t)) := by
        intro x hx y hy e
        change x ∈ ({p,u} : Finset (Fin q × Fin t)) at hx
        change y ∈ ({p,u} : Finset (Fin q × Fin t)) at hy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact (h e).elim
        · exact (h e.symm).elim
        · rfl
      obtain ⟨f,hf,hh⟩ := extend {p,u} hpair
      have epu : f p.1 = f u.1 := (hh p (by simp)).trans (eq.trans (hh u (by simp)).symm)
      exact (h (S_inj _ (hbox _ hf) epu)).elim
  let g : Fin q × Fin t ↪ Fin n := ⟨value, value_inj⟩
  refine ⟨g, fun e he => ?_⟩
  obtain ⟨edge, hedge, rfl⟩ := mem_map.mp he
  change edge.map g ∈ G
  obtain ⟨hproj, hprojCard⟩ := CycleBlowup.mem_blowup.mp hedge
  obtain ⟨f, hf, hfixed⟩ := extend edge (card_image_iff.mp hprojCard.symm)
  obtain ⟨z,hz,hf'⟩ := mem_image.mp (hbox f hf)
  have hmatch : ∀ p ∈ edge, z p.1 = g p := fun p hp =>
    (congrFun hf' p.1).trans (hfixed p hp)
  have heq : (edge.image Prod.fst).map z = edge.map g := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hix⟩ := mem_map.mp hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_map.mpr ⟨p,hp,(hmatch p hp).symm.trans hix⟩
    · intro hx
      obtain ⟨p,hp,hpx⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨p.1,mem_image_of_mem _ hp,(hmatch p hp).trans hpx⟩
  rw [← heq]
  exact (mem_filter.mp hz).2 (mem_map.mpr ⟨_, hproj, rfl⟩)

/-- A two-page-free hypergraph has few copies of the six-vertex page even
when the excluded pages belong to a longer tight cycle. -/
theorem eventually_few_six_pages_of_twoPageFree (k : ℕ) (hk : 1 ≤ k)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R : Hypergraph (Fin n), TwoPageFree (cycleLength k) R →
      (copyCount (tightCycleMinus 6 0) R : ℝ) ≤ δ * (n : ℝ)^6 := by
  obtain ⟨N,hN⟩ := exists_blowup_of_dense_copies (tightCycleMinus 6 0)
    (2*cycleLength k) (by unfold cycleLength; omega) δ hδ
  refine ⟨N, fun n hn R hR => ?_⟩
  by_contra! h
  obtain ⟨g,hg⟩ := hN n hn R h.le
  exact CycleBlowup.not_twoPageFree_of_six_zero_blowup k hk g hg hR

end AntiRamsey
