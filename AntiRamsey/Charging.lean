import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Charging bad edges to missing edges

The finite counting argument from Claim 4.7 of *Anti-Ramsey numbers of
4-uniform tight even cycles*. The assumptions express the pair-degree bound
of Claim 4.6 and the definition of the good edges. The argument works for
any two families of four-element sets with these bounds.
-/

open scoped BigOperators

namespace AntiRamsey.Charging

variable {V : Type*} [DecidableEq V]

/-- The edges of a family containing a prescribed set. -/
def fiber (edges : Finset (Finset V)) (s : Finset V) : Finset (Finset V) :=
  edges.filter (fun e => s ⊆ e)

/-- The number of edges containing a prescribed set. -/
def degree (edges : Finset (Finset V)) (s : Finset V) : ℕ :=
  (fiber edges s).card

@[simp] theorem mem_fiber {edges : Finset (Finset V)} {s e : Finset V} :
    e ∈ fiber edges s ↔ e ∈ edges ∧ s ⊆ e := Finset.mem_filter

lemma fiber_subset (edges : Finset (Finset V)) (s : Finset V) : fiber edges s ⊆ edges :=
  fun _ h => (mem_fiber.mp h).1

lemma degree_pos {edges : Finset (Finset V)} {s e : Finset V}
    (he : e ∈ edges) (hs : s ⊆ e) : 0 < degree edges s :=
  Finset.card_pos.mpr ⟨e, mem_fiber.mpr ⟨he, hs⟩⟩

/-- The contribution of the size-`k` subedges to the potential. -/
noncomputable def potentialAt (bad missing : Finset (Finset V)) (e : Finset V)
    (k : ℕ) : ℝ :=
  ∑ s ∈ e.powersetCard k, (degree missing s : ℝ) / degree bad s

/-- The potential in Claim 4.7. -/
noncomputable def potential (bad missing : Finset (Finset V)) (e : Finset V) : ℝ :=
  potentialAt bad missing e 2 + potentialAt bad missing e 3

lemma potentialAt_nonneg (bad missing : Finset (Finset V)) (e : Finset V) (k : ℕ) :
    0 ≤ potentialAt bad missing e k :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma potential_nonneg (bad missing : Finset (Finset V)) (e : Finset V) :
    0 ≤ potential bad missing e :=
  add_nonneg (potentialAt_nonneg bad missing e 2) (potentialAt_nonneg bad missing e 3)

lemma ratio_le_potential {bad missing : Finset (Finset V)} {e s : Finset V}
    (hs : s ⊆ e) (hcard : s.card = 2 ∨ s.card = 3) :
    (degree missing s : ℝ) / degree bad s ≤ potential bad missing e := by
  classical
  have hle (k : ℕ) (hk : s.card = k) :
      (degree missing s : ℝ) / degree bad s ≤ potentialAt bad missing e k := by
    unfold potentialAt
    exact Finset.single_le_sum (f := fun p => (degree missing p : ℝ) / degree bad p)
      (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.mem_powersetCard.mpr ⟨hs, hk⟩)
  rcases hcard with h | h
  · exact (hle 2 h).trans
      (le_add_of_nonneg_right (potentialAt_nonneg bad missing e 3))
  · exact (hle 3 h).trans
      (le_add_of_nonneg_left (potentialAt_nonneg bad missing e 2))

section Finite

variable [Fintype V]

/-- Sum a weight on the incidences between (k)-sets and edges in either order. -/
theorem sum_incidence {R : Type*} [AddCommMonoid R] (edges : Finset (Finset V))
    (k : ℕ) (weight : Finset V → Finset V → R) :
    ∑ e ∈ edges, ∑ s ∈ e.powersetCard k, weight s e =
      ∑ s ∈ (Finset.univ : Finset V).powersetCard k, ∑ e ∈ fiber edges s, weight s e := by
  classical
  have h (e : Finset V) :
      ((Finset.univ : Finset V).powersetCard k).filter (fun s => s ⊆ e) =
        e.powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard, and_comm]
  calc
    _ = ∑ e ∈ edges, ∑ s ∈ (Finset.univ : Finset V).powersetCard k,
        if s ⊆ e then weight s e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter, h]
    _ = ∑ s ∈ (Finset.univ : Finset V).powersetCard k,
          ∑ e ∈ edges, if s ⊆ e then weight s e else 0 := Finset.sum_comm
    _ = _ := by simp [fiber, Finset.sum_filter]

lemma sum_degree {edges : Finset (Finset V)} (h4 : ∀ e ∈ edges, e.card = 4) (k : ℕ) :
    ∑ s ∈ (Finset.univ : Finset V).powersetCard k, (degree edges s : ℝ) =
      (edges.card : ℝ) * (Nat.choose 4 k : ℝ) := by
  have h := (sum_incidence edges k (fun _ _ => (1 : ℝ))).symm
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard] at h
  unfold degree
  rw [h]
  calc
    _ = ∑ _e ∈ edges, (Nat.choose 4 k : ℝ) :=
      Finset.sum_congr rfl fun e he => by rw [h4 e he]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

lemma sum_potentialAt_le {bad missing : Finset (Finset V)}
    (h4 : ∀ e ∈ missing, e.card = 4) (k : ℕ) :
    ∑ e ∈ bad, potentialAt bad missing e k ≤ (missing.card : ℝ) * (Nat.choose 4 k : ℝ) := by
  unfold potentialAt
  rw [sum_incidence]
  rw [← sum_degree h4 k]
  apply Finset.sum_le_sum
  intro s _
  rw [Finset.sum_const, nsmul_eq_mul]
  change (degree bad s : ℝ) * ((degree missing s : ℝ) / degree bad s) ≤ degree missing s
  by_cases h : (degree bad s : ℝ) = 0
  · simp [h]
  · rw [mul_div_cancel₀ _ h]

/-- Equation (6), by double counting incidences of pairs and triples. -/
theorem sum_potential_le {bad missing : Finset (Finset V)}
    (h4 : ∀ e ∈ missing, e.card = 4) :
    ∑ e ∈ bad, potential bad missing e ≤ 10 * (missing.card : ℝ) := by
  simp only [potential, Finset.sum_add_distrib]
  have h2 := sum_potentialAt_le (bad := bad) h4 2
  have h3 := sum_potentialAt_le (bad := bad) h4 3
  change _ ≤ (missing.card : ℝ) * 6 at h2
  change _ ≤ (missing.card : ℝ) * 4 at h3
  linarith

end Finite

/-- The sizes of a family and its distinguished subfamily bound the degree. -/
lemma degree_le_remaining_add_good {bad good : Finset (Finset V)} (s : Finset V) :
    degree bad s ≤ degree (bad \ good) s + good.card := by
  classical
  apply le_trans (Finset.card_le_card (t := fiber (bad \ good) s ∪ good) _)
    (Finset.card_union_le _ _)
  intro e he
  rw [mem_fiber] at he
  rw [Finset.mem_union]
  by_cases hg : e ∈ good
  · exact Or.inr hg
  · exact Or.inl (mem_fiber.mpr ⟨Finset.mem_sdiff.mpr ⟨he.1, hg⟩, he.2⟩)

private lemma sum_extension_degrees {bad : Finset (Finset V)} {p : Finset V}
    (hp : p.card = 2) (qs : Finset (Finset V))
    (hqs : ∀ q ∈ qs, p ⊆ q ∧ q.card = 3)
    (h4 : ∀ e ∈ bad, e.card = 4) :
    ∑ q ∈ qs, degree bad q ≤ 2 * degree bad p := by
  classical
  have count (e : Finset V) (he : e ∈ bad) :
      (qs.filter (fun q => q ⊆ e)).card ≤ (if p ⊆ e then 2 else 0) := by
    by_cases hpe : p ⊆ e
    · rw [if_pos hpe]
      have cardDiff : ((e \ p).powersetCard 1).card = 2 := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hpe, h4 e he, hp]
        decide
      rw [← cardDiff]
      apply Finset.card_le_card_of_injOn (fun q => q \ p)
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hpq := hqs q hq'.1
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          have hx' := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hq'.2 hx'.1, hx'.2⟩
        · rw [Finset.card_sdiff_of_subset hpq.1, hpq.2, hp]
      · intro q hq r hr h
        have hpq := (hqs q (Finset.mem_filter.mp hq).1).1
        have hpr := (hqs r (Finset.mem_filter.mp hr).1).1
        calc
          q = p ∪ (q \ p) := (Finset.union_sdiff_of_subset hpq).symm
          _ = p ∪ (r \ p) := congrArg (p ∪ ·) h
          _ = r := Finset.union_sdiff_of_subset hpr
    · rw [if_neg hpe, Nat.le_zero, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact hpe ((hqs q hq'.1).1.trans hq'.2)
  calc
    _ = ∑ q ∈ qs, ∑ e ∈ bad, if q ⊆ e then 1 else 0 := by
      simp only [degree, fiber, Finset.card_filter]
    _ = ∑ e ∈ bad, ∑ q ∈ qs, if q ⊆ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ bad, (qs.filter (fun q => q ⊆ e)).card := by
      simp only [Finset.card_filter]
    _ ≤ ∑ e ∈ bad, if p ⊆ e then 2 else 0 := Finset.sum_le_sum count
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [degree, fiber, Finset.sum_const, Nat.mul_comm]

/-- The triple formed by keeping a pair of the original triple and using the
unique fourth vertex of an edge through that triple. -/
def alternateTriple (p t e : Finset V) : Finset V := p ∪ (e \ t)

private lemma alternate_subset {p t e : Finset V} (hp : p ⊆ t) (ht : t ⊆ e) :
    alternateTriple p t e ⊆ e :=
  Finset.union_subset (hp.trans ht) Finset.sdiff_subset

private lemma alternate_card {p t e : Finset V}
    (hp : p ⊆ t) (hcp : p.card = 2) (ht : t ⊆ e) (hct : t.card = 3) (hce : e.card = 4) :
    (alternateTriple p t e).card = 3 := by
  have hdis : Disjoint p (e \ t) := by
    apply Finset.disjoint_left.mpr
    intro x hxp hxs
    exact (Finset.mem_sdiff.mp hxs).2 (hp hxp)
  unfold alternateTriple
  rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset ht, hcp, hct, hce]

private lemma alternate_injOn {p t : Finset V} {bad : Finset (Finset V)} (hp : p ⊆ t) :
    Set.InjOn (alternateTriple p t) ↑(fiber bad t) := by
  intro e he f hf h
  have recover (q : Finset V) : alternateTriple p t q \ t = q \ t := by
    ext v
    simp only [alternateTriple, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv | hv, hnt⟩
      · exact (hnt (hp hv)).elim
      · exact hv
    · exact fun hv => ⟨Or.inr hv, hv.2⟩
  have hdiff : e \ t = f \ t := by
    simpa only [recover] using congrArg (fun s => s \ t) h
  calc
    e = t ∪ (e \ t) := (Finset.union_sdiff_of_subset (mem_fiber.mp he).2).symm
    _ = t ∪ (f \ t) := congrArg (t ∪ ·) hdiff
    _ = f := Finset.union_sdiff_of_subset (mem_fiber.mp hf).2

/-- Each edge through the pair contributes to at most two alternate-triple
degrees in the heavy-edge argument. -/
theorem sum_alternate_degrees_le {bad remaining : Finset (Finset V)} {p t : Finset V}
    (hrem : remaining ⊆ bad) (hp : p ⊆ t) (hcp : p.card = 2) (hct : t.card = 3)
    (h4 : ∀ e ∈ bad, e.card = 4) :
    ∑ e ∈ fiber remaining t, degree bad (alternateTriple p t e) ≤ 2 * degree bad p := by
  classical
  rw [← Finset.sum_image (alternate_injOn hp)]
  apply sum_extension_degrees hcp _ _ h4
  intro q hq
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
  have he' := mem_fiber.mp he
  exact ⟨Finset.subset_union_left, alternate_card hp hcp he'.2 hct (h4 e (hrem he'.1))⟩

/-- A set either has a pair of large missing degree or all its triples have
large missing degree. This is the complement of being a good even set, with
the degree thresholds viewed as real numbers. -/
def LargeMissingDegree (missing : Finset (Finset V)) (pairLarge tripleLarge : ℝ)
    (e : Finset V) : Prop :=
  (∃ p : Finset V, p ⊆ e ∧ p.card = 2 ∧ pairLarge < (degree missing p : ℝ)) ∨
    (∀ t : Finset V, t ⊆ e → t.card = 3 → tripleLarge < (degree missing t : ℝ))

private lemma ratio_lt_potential {bad missing : Finset (Finset V)} {e s : Finset V}
    {threshold cap : ℝ} (he : e ∈ bad) (hs : s ⊆ e) (hcard : s.card = 2 ∨ s.card = 3)
    (hhigh : threshold < (degree missing s : ℝ)) (hcap : (degree bad s : ℝ) ≤ cap) :
    threshold / cap < potential bad missing e := by
  have hd : 0 < (degree bad s : ℝ) := by exact_mod_cast degree_pos he hs
  calc
    _ < (degree missing s : ℝ) / cap := div_lt_div_of_pos_right hhigh (hd.trans_le hcap)
    _ ≤ (degree missing s : ℝ) / degree bad s :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd hcap
    _ ≤ _ := ratio_le_potential hs hcard

/-- A light alternate triple supplies a high missing-to-bad ratio even when
the original triple belongs to many bad edges. -/
private lemma min_ratio_lt_potential {bad missing : Finset (Finset V)} {e t : Finset V}
    {pairLarge tripleLarge pairCap lightThreshold : ℝ}
    (he : e ∈ bad) (ht : t ⊆ e) (hct : t.card = 3)
    (hlocal : LargeMissingDegree missing pairLarge tripleLarge e)
    (hpair : ∀ p : Finset V, p.card = 2 → (degree bad p : ℝ) ≤ pairCap)
    (hcap : (degree bad t : ℝ) ≤ 2 * lightThreshold) :
    min (pairLarge / pairCap) (tripleLarge / (2 * lightThreshold)) <
      potential bad missing e := by
  rcases hlocal with ⟨p, hp, hc, hhigh⟩ | hhigh
  · exact (min_le_left _ _).trans_lt (ratio_lt_potential he hp (Or.inl hc) hhigh (hpair p hc))
  · exact (min_le_right _ _).trans_lt (ratio_lt_potential he ht (Or.inr hct) (hhigh t ht hct) hcap)

omit [DecidableEq V] in
private lemma light_card_lower {S : Finset (Finset V)} {θ fraction : ℝ}
    {weights : Finset V → ℝ}
    (hθ : 0 < θ) (hfrac : 0 ≤ fraction) (hS : θ ≤ (S.card : ℝ))
    (hweights : ∀ e ∈ S, 0 ≤ weights e)
    (hmass : ∑ e ∈ S, weights e ≤ fraction * θ ^ 2) :
    (1 - fraction) * (S.card : ℝ) ≤
      ((S.filter (fun e => weights e ≤ θ)).card : ℝ) := by
  classical
  let L := S.filter (fun e => weights e ≤ θ)
  let H := S.filter (fun e => ¬ weights e ≤ θ)
  have hcard : (L.card : ℝ) + (H.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun e => weights e ≤ θ)
  have hheavy : θ * (H.card : ℝ) ≤ ∑ e ∈ H, weights e := by
    rw [mul_comm θ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun e he => (lt_of_not_ge (Finset.mem_filter.mp he).2).le
  have hupper : θ * (H.card : ℝ) ≤ θ * (fraction * (S.card : ℝ)) := calc
    _ ≤ ∑ e ∈ H, weights e := hheavy
    _ ≤ ∑ e ∈ S, weights e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ => hweights e he
    _ ≤ fraction * θ ^ 2 := hmass
    _ = θ * (fraction * θ) := by rw [pow_two, mul_left_comm fraction θ θ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hfrac) hθ.le
  have hH := le_of_mul_le_mul_left hupper hθ
  change (1 - fraction) * (S.card : ℝ) ≤ (L.card : ℝ)
  linarith

/-- Equation (7), the strict lower bound on the total potential through a
triple with at least one remaining bad edge. -/
theorem triple_charge {bad missing good : Finset (Finset V)} {t : Finset V}
    {pairLarge tripleLarge pairCap lightThreshold fraction : ℝ}
    (h4 : ∀ e ∈ bad, e.card = 4)
    (hgoodCard : good.card ≤ 3)
    (hlocal : ∀ e ∈ bad \ good, LargeMissingDegree missing pairLarge tripleLarge e)
    (hpair : ∀ p : Finset V, p.card = 2 → (degree bad p : ℝ) ≤ pairCap)
    (hθ : 3 ≤ lightThreshold) (hfrac0 : 0 ≤ fraction) (hfrac1 : fraction < 1)
    (hcapMass : 2 * pairCap ≤ fraction * lightThreshold ^ 2)
    (hgap : 10 < min (pairLarge / pairCap) (tripleLarge / (2 * lightThreshold)) * (1 - fraction))
    (hct : t.card = 3) (hne : (fiber (bad \ good) t).Nonempty) :
    10 * ((fiber (bad \ good) t).card : ℝ) <
      ∑ e ∈ fiber (bad \ good) t, potential bad missing e := by
  classical
  let S := fiber (bad \ good) t
  let η := min (pairLarge / pairCap) (tripleLarge / (2 * lightThreshold))
  have hη0 : 0 < η := by
    by_contra! h
    have : η * (1 - fraction) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hfrac1.le)
    linarith only [this, show 10 < η * (1 - fraction) from hgap]
  have hη10 : 10 < η := by
    apply lt_of_lt_of_le hgap
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 - fraction ≤ 1 by linarith) hη0.le
  have hθ0 : 0 < lightThreshold := by linarith
  by_cases hs : (S.card : ℝ) < lightThreshold
  · have hgoodR : (good.card : ℝ) ≤ 3 := by exact_mod_cast hgoodCard
    have hsum : (degree bad t : ℝ) ≤ (S.card : ℝ) + (good.card : ℝ) := by
      exact_mod_cast degree_le_remaining_add_good (bad := bad) (good := good) t
    have hT : (degree bad t : ℝ) ≤ 2 * lightThreshold := by linarith
    have hp (e : Finset V) (he : e ∈ S) : 10 < potential bad missing e := by
      obtain ⟨he', ht⟩ := mem_fiber.mp he
      exact hη10.trans (min_ratio_lt_potential (Finset.mem_sdiff.mp he').1 ht hct
        (hlocal e he') hpair hT)
    have := Finset.sum_lt_sum (s := S) (f := fun _ => (10 : ℝ))
      (g := potential bad missing) (fun e he => (hp e he).le)
      (by obtain ⟨e, he⟩ := hne; exact ⟨e, he, hp e he⟩)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
  · have hle : lightThreshold ≤ (S.card : ℝ) := le_of_not_gt hs
    obtain ⟨p, hpt, hcp⟩ := Finset.exists_subset_card_eq
      (show 2 ≤ t.card by rw [hct]; decide)
    let w (e : Finset V) : ℝ := degree bad (alternateTriple p t e)
    let L := S.filter (fun e => w e ≤ lightThreshold)
    have hcap : ∑ e ∈ S, w e ≤ 2 * pairCap := calc
      _ ≤ 2 * (degree bad p : ℝ) := by
        have hn := sum_alternate_degrees_le
          (remaining := bad \ good) Finset.sdiff_subset hpt hcp hct h4
        change ∑ e ∈ fiber (bad \ good) t, (degree bad (alternateTriple p t e) : ℝ) ≤ _
        exact_mod_cast hn
      _ ≤ _ := by linarith only [hpair p hcp]
    have hcardL : (1 - fraction) * (S.card : ℝ) ≤ (L.card : ℝ) :=
      light_card_lower hθ0 hfrac0 hle (fun _ _ => Nat.cast_nonneg _) (hcap.trans hcapMass)
    have hLight (e : Finset V) (he : e ∈ L) : η ≤ potential bad missing e := by
      obtain ⟨heS, hlight⟩ := Finset.mem_filter.mp he
      obtain ⟨he', ht⟩ := mem_fiber.mp heS
      have heB := (Finset.mem_sdiff.mp he').1
      have hd : (degree bad (alternateTriple p t e) : ℝ) ≤ 2 * lightThreshold := by
        change (degree bad (alternateTriple p t e) : ℝ) ≤ lightThreshold at hlight
        linarith
      exact (min_ratio_lt_potential heB (alternate_subset hpt ht)
        (alternate_card hpt hcp ht hct (h4 e heB)) (hlocal e he') hpair hd).le
    have hsize : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    calc
      10 * (S.card : ℝ) < η * (1 - fraction) * (S.card : ℝ) :=
        mul_lt_mul_of_pos_right hgap hsize
      _ = η * ((1 - fraction) * (S.card : ℝ)) := mul_assoc _ _ _
      _ ≤ η * (L.card : ℝ) := mul_le_mul_of_nonneg_left hcardL hη0.le
      _ = ∑ _e ∈ L, η := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ L, potential bad missing e := Finset.sum_le_sum hLight
      _ ≤ ∑ e ∈ S, potential bad missing e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
          potential_nonneg bad missing e

variable [Fintype V]

private lemma sum_triple_fibers {edges : Finset (Finset V)}
    (h4 : ∀ e ∈ edges, e.card = 4) (weight : Finset V → ℝ) :
    ∑ t ∈ (Finset.univ : Finset V).powersetCard 3, ∑ e ∈ fiber edges t, weight e =
      4 * ∑ e ∈ edges, weight e := by
  rw [← sum_incidence edges 3 (fun _ e => weight e)]
  calc
    _ = ∑ e ∈ edges, (4 : ℝ) * weight e := by
      apply Finset.sum_congr rfl
      intro e he
      simp [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, h4 e he]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Claim 4.7. Setting `lightThreshold = ε₁ n`, `fraction = ε₁` and
`pairCap = ε₂ n²` gives the thresholds of the manuscript. -/
theorem charging_bound {bad missing good : Finset (Finset V)}
    {pairLarge tripleLarge pairCap lightThreshold fraction : ℝ}
    (h4B : ∀ e ∈ bad, e.card = 4) (h4M : ∀ e ∈ missing, e.card = 4)
    (hgood : good ⊆ bad) (hgoodCard : good.card ≤ 3)
    (hlocal : ∀ e ∈ bad \ good, LargeMissingDegree missing pairLarge tripleLarge e)
    (hpair : ∀ p : Finset V, p.card = 2 → (degree bad p : ℝ) ≤ pairCap)
    (hθ : 3 ≤ lightThreshold) (hfrac0 : 0 ≤ fraction) (hfrac1 : fraction < 1)
    (hcapMass : 2 * pairCap ≤ fraction * lightThreshold ^ 2)
    (hgap : 10 < min (pairLarge / pairCap) (tripleLarge / (2 * lightThreshold)) * (1 - fraction)) :
    (bad \ good).card ≤ missing.card ∧ bad.card ≤ missing.card + 3 ∧
      (bad.card = missing.card + 3 → bad \ good = ∅ ∧ missing = ∅) := by
  classical
  let R := bad \ good
  have hdecomp : R.card + good.card = bad.card :=
    Finset.card_sdiff_add_card_eq_card hgood
  have hstrict (hne : R.Nonempty) : R.card < missing.card := by
    let T := (Finset.univ : Finset V).powersetCard 3
    have h4R (e : Finset V) (he : e ∈ R) : e.card = 4 := h4B e (Finset.mem_sdiff.mp he).1
    have hlocal' (t : Finset V) (ht : t ∈ T) (hne' : (fiber R t).Nonempty) :
        10 * ((fiber R t).card : ℝ) < ∑ e ∈ fiber R t, potential bad missing e :=
      triple_charge h4B hgoodCard hlocal hpair hθ hfrac0 hfrac1 hcapMass hgap
        (Finset.mem_powersetCard.mp ht).2 hne'
    have hstrictSum :
        ∑ t ∈ T, 10 * ((fiber R t).card : ℝ) <
          ∑ t ∈ T, ∑ e ∈ fiber R t, potential bad missing e := by
      apply Finset.sum_lt_sum
      · intro t ht
        by_cases h : (fiber R t).Nonempty
        · exact (hlocal' t ht h).le
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      · obtain ⟨e, he⟩ := hne
        obtain ⟨t, ht⟩ := Finset.powersetCard_nonempty.mpr (show 3 ≤ e.card by rw [h4R e he]; decide)
        have ht' := Finset.mem_powersetCard.mp ht
        have htT : t ∈ T := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht'.2⟩
        exact ⟨t, htT, hlocal' t htT ⟨e, mem_fiber.mpr ⟨he, ht'.1⟩⟩⟩
    have hconst : ∑ t ∈ T, 10 * ((fiber R t).card : ℝ) = 4 * ((R.card : ℝ) * 10) := by
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
        (sum_triple_fibers h4R (fun _ => (10 : ℝ)))
    have hfun : ∑ t ∈ T, ∑ e ∈ fiber R t, potential bad missing e =
        4 * ∑ e ∈ R, potential bad missing e := sum_triple_fibers h4R _
    rw [hconst, hfun] at hstrictSum
    have hpot : ∑ e ∈ R, potential bad missing e ≤ 10 * (missing.card : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun e _ _ =>
        potential_nonneg bad missing e).trans (sum_potential_le h4M)
    have hcast : (R.card : ℝ) < missing.card := by linarith
    exact_mod_cast hcast
  have hrem : R.card ≤ missing.card := by
    by_cases h : R.Nonempty
    · exact (hstrict h).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  change R.card ≤ missing.card ∧ bad.card ≤ missing.card + 3 ∧
      (bad.card = missing.card + 3 → R = ∅ ∧ missing = ∅)
  refine ⟨hrem, by omega, ?_⟩
  intro heq
  have he : R = ∅ := by
    by_contra h
    have hne := Finset.nonempty_iff_ne_empty.mpr h
    have := hstrict hne
    omega
  have hr : R.card = 0 := Finset.card_eq_zero.mpr he
  exact ⟨he, Finset.card_eq_zero.mp (by omega)⟩

end AntiRamsey.Charging
