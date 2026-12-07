import AntiRamsey.TaoRemoval
import AntiRamsey.TaoDoubling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! Quantitative form of the rank induction in Tao's counting lemma. -/

namespace AntiRamsey

open Finset
open scoped BigOperators

section RelativeBounds

variable {I : Type*}

/-- Information propagated through the two inductions in Tao's counting argument.
The fuel can encode the rank and the number of faces of maximal rank. -/
structure TaoCountingScheme (I : Type*) where
  fuel : I → ℕ
  mass : I → ℝ
  predicted : I → ℝ
  mass_nonnegative : ∀ i, 0 ≤ mass i
  predicted_nonnegative : ∀ i, 0 ≤ predicted i

/-- The three contributions after one maximal face has been expanded.
The face deletion, its boundary, and the doubled lower-rank pattern all
have smaller fuel. -/
structure TaoCountingReduction (S : TaoCountingScheme I) (R : I) (τ : ℝ) where
  tail : I
  boundary : I
  doubled : I
  tail_lt : S.fuel tail < S.fuel R
  boundary_lt : S.fuel boundary < S.fuel R
  doubled_lt : S.fuel doubled < S.fuel R
  topWeight : ℝ
  top_nonneg : 0 ≤ topWeight
  outsideProduct : ℝ
  fineError : ℝ
  cutError : ℝ
  energy : ℝ
  energy_nonneg : 0 ≤ energy
  mass_eq : S.mass R = topWeight * S.mass tail + fineError + cutError
  predicted_eq : S.predicted R = topWeight * S.predicted tail
  doubled_eq : S.predicted doubled = S.predicted boundary * outsideProduct^2
  fine_sq_le : fineError^2 ≤ energy * S.mass boundary * S.mass doubled
  energy_scale : 4*energy*(S.predicted boundary * outsideProduct)^2 ≤
    (τ * S.predicted R)^2
  cut_abs_le : |cutError| ≤ τ * S.predicted R

/-- The numerical two-rank encoding decreases when a top face is discarded or
when the maximal rank drops, as long as `maxFaces` bounds the top count. -/
theorem tao_counting_fuel_lt {r₁ r₂ j₁ j₂ maxFaces : ℕ}
    (bound : j₁ ≤ maxFaces) (smaller : r₁ < r₂ ∨ (r₁ = r₂ ∧ j₁ < j₂)) :
    (maxFaces+1)*r₁ + j₁ < (maxFaces+1)*r₂ + j₂ := by
  rcases smaller with hr | ⟨rfl,hj⟩
  · calc
      _ < (maxFaces+1)*r₁ + (maxFaces+1) := Nat.add_lt_add_left (by omega) _
      _ = (maxFaces+1)*(r₁+1) := by ring
      _ ≤ (maxFaces+1)*r₂ := Nat.mul_le_mul_left _ hr
      _ ≤ _ := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left hj _

/-- The rank induction with a quantitative cumulative relative error.
This uses the boundary and doubled-pattern estimates only through their
upper bounds by twice the respective predicted products. -/
theorem tao_rank_induction (S : TaoCountingScheme I) (τ : ℝ) (hτ : 0 ≤ τ)
    (small : ∀ i, 2*τ*(S.fuel i : ℝ) ≤ 1)
    (step : ∀ i, S.mass i = S.predicted i ∨ Nonempty (TaoCountingReduction S i τ)) :
    ∀ i, |S.mass i - S.predicted i| ≤ 2*τ*(S.fuel i : ℝ)*S.predicted i := by
  have go (m : ℕ) : ∀ i, S.fuel i = m →
      |S.mass i - S.predicted i| ≤ 2*τ*(S.fuel i : ℝ)*S.predicted i := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      rcases step i with eq | has
      · rw [eq,sub_self,abs_zero]
        exact mul_nonneg (by positivity) (S.predicted_nonnegative i)
      obtain ⟨R⟩ := has
      have previous (j : I) (h : S.fuel j < S.fuel i) :
          |S.mass j - S.predicted j| ≤ 2*τ*(S.fuel j : ℝ)*S.predicted j :=
        ih (S.fuel j) (hi ▸ h) j rfl
      have upper (j : I) (h : S.fuel j < S.fuel i) : S.mass j ≤ 2 * S.predicted j := by
        have ht := mul_le_mul_of_nonneg_right (small j) (S.predicted_nonnegative j)
        have hp := (abs_le.mp (previous j h)).2
        linarith
      have he : |R.fineError| ≤ τ * S.predicted i := by
        apply abs_le_of_sq_le_sq _ (mul_nonneg hτ (S.predicted_nonnegative i))
        calc
          _ ≤ R.energy * S.mass R.boundary * S.mass R.doubled := R.fine_sq_le
          _ ≤ R.energy * (2 * S.predicted R.boundary) * (2 * S.predicted R.doubled) := by
            have bmax := upper R.boundary R.boundary_lt
            have dmax := upper R.doubled R.doubled_lt
            rw [mul_assoc,mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul bmax dmax (S.mass_nonnegative _) (by
                simpa using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
                  (S.predicted_nonnegative R.boundary))) R.energy_nonneg
          _ = 4 * R.energy * (S.predicted R.boundary * R.outsideProduct)^2 := by
            rw [R.doubled_eq]
            ring
          _ ≤ _ := R.energy_scale
      have ht : R.topWeight * |S.mass R.tail - S.predicted R.tail| ≤
          2*τ*(S.fuel R.tail : ℝ)*S.predicted i := by
        refine (mul_le_mul_of_nonneg_left (previous R.tail R.tail_lt) R.top_nonneg).trans_eq ?_
        rw [R.predicted_eq]
        ring
      have hnext : (S.fuel R.tail : ℝ)+1 ≤ (S.fuel i : ℝ) := by exact_mod_cast (show S.fuel R.tail + 1 ≤ S.fuel i from R.tail_lt)
      calc
        _ = |R.topWeight * (S.mass R.tail - S.predicted R.tail) +
            R.fineError + R.cutError| := by rw [R.mass_eq,R.predicted_eq]; congr 1; ring
        _ ≤ |R.topWeight * (S.mass R.tail - S.predicted R.tail)| +
            |R.fineError| + |R.cutError| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 2*τ*(S.fuel R.tail : ℝ)*S.predicted i +
            τ*S.predicted i + τ*S.predicted i := by
          rw [abs_mul,abs_of_nonneg R.top_nonneg]
          exact add_le_add (add_le_add ht he) R.cut_abs_le
        _ = 2*τ*((S.fuel R.tail : ℝ)+1)*S.predicted i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnext (by positivity)) (S.predicted_nonnegative i)
  exact fun i => go _ i rfl

/-- A quantitative condition using only the product of the deleted maximal
faces. Lower-rank weights cancel out of the scale comparison. -/
theorem tao_counting_energy_scale (energy τ lower top actual : ℝ)
    (hτ : 0 ≤ τ) (hl : 0 ≤ lower) (ht : 0 ≤ top)
    (hactual : lower*top ≤ actual) (scale : 4*energy ≤ (τ*top)^2) :
    4*energy*lower^2 ≤ (τ*actual)^2 := by
  calc
    _ ≤ (τ*top)^2*lower^2 := mul_le_mul_of_nonneg_right scale (sq_nonneg _)
    _ = (τ*(lower*top))^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hτ (mul_nonneg hl ht))
      (mul_le_mul_of_nonneg_left hactual hτ) 2

end RelativeBounds


section NormalizedCounting

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Uniform average over a finite coordinate assignment space. -/
noncomputable def taoMean (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

theorem taoMean_congr {f g : X → ℝ} (h : ∀ x, f x = g x) :
    taoMean f = taoMean g := by simp only [taoMean, h]

theorem taoMean_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ taoMean f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem taoMean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    taoMean f ≤ taoMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem taoMean_add (f g : X → ℝ) :
    taoMean (fun x => f x + g x) = taoMean f + taoMean g := by
  unfold taoMean
  rw [sum_add_distrib,add_div]

theorem taoMean_mul_left (c : ℝ) (f : X → ℝ) :
    taoMean (fun x => c * f x) = c * taoMean f := by
  unfold taoMean
  rw [← mul_sum,mul_div_assoc]

theorem taoMean_mul_right (c : ℝ) (f : X → ℝ) :
    taoMean (fun x => f x * c) = taoMean f * c := by
  simp_rw [mul_comm _ c,taoMean_mul_left]

theorem taoMean_const [Nonempty X] (v : ℝ) :
    taoMean (fun _ : X => v) = v := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold taoMean
  simp only [sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem taoMean_comm (f : X → Y → ℝ) :
    taoMean (fun x => taoMean (f x)) = taoMean (fun y => taoMean (fun x => f x y)) := by
  unfold taoMean
  rw [← Finset.sum_div,← Finset.sum_div,sum_comm,div_div,div_div,mul_comm]

theorem taoMean_sq_completions (U : X → Y → ℝ) :
    taoMean (fun x => (taoMean (U x))^2) =
      taoMean (fun x => taoMean (fun y => taoMean (fun z => U x y * U x z))) := by
  apply taoMean_congr
  intro x
  simp_rw [taoMean_mul_left]
  rw [taoMean_mul_right,pow_two]

/-- Normalized Cauchy–Schwarz for a fixed-coordinate error. The boundary
indicator occurs once in the doubled product, because the fixed coordinates
are shared. -/
theorem taoMean_boundary_energy_sq_le [Nonempty X] [Nonempty Y]
    (W U : X → Y → ℝ) (b I : X → ℝ) (ε : ℝ)
    (nan : ∀ x y, 0 ≤ W x y)
    (drop : ∀ x y, W x y ≤ I x * U x y)
    (indicator : ∀ x, I x = 0 ∨ I x = 1)
    (support : ∀ x y, I x * W x y = W x y)
    (energy : taoMean (fun x => b x^2 * I x) ≤ ε * taoMean I) :
    (taoMean (fun x => taoMean (W x) * b x))^2 ≤
      ε * taoMean I * taoMean (fun x => I x * (taoMean (U x))^2) := by
  classical
  let b' (x : X) := b x * I x
  let U' (x : X) (y : Y) := I x * U x y
  have coeff :
      (taoMean (fun x => taoMean (W x) * b x)) =
        taoMean (fun x => taoMean (W x) * b' x) := by
    apply taoMean_congr
    intro x
    rcases indicator x with h | h
    · have w : ∀ y, W x y = 0 := by
        intro y
        have := support x y
        simpa [h,eq_comm] using this
      simp [b',h,taoMean,w]
    · simp [b',h]
  have sqb : (taoMean (fun x => b' x^2)) = taoMean (fun x => b x^2 * I x) :=
    taoMean_congr fun x => by rcases indicator x with h | h <;> simp [b',h]
  have sqU : (taoMean (fun x => (taoMean (U' x))^2)) =
      taoMean (fun x => I x * (taoMean (U x))^2) := by
    apply taoMean_congr
    intro x
    change (taoMean (fun y => I x * U x y))^2 = _
    rw [taoMean_mul_left]
    rcases indicator x with h | h <;> simp [h]
  have unnorm := tao_energy_term_sq_le (univ : Finset X) (univ : Finset Y) W U' b'
    (fun x _ y _ => nan x y) (fun x _ y _ => drop x y)
  rw [← tao_doubled_completion_sum] at unnorm
  have hnorm : (taoMean (fun x => taoMean (W x) * b' x))^2 ≤
      taoMean (fun x => b' x^2) * taoMean (fun x => (taoMean (U' x))^2) := by
    have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    have hY : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [taoMean,div_mul_eq_mul_div,← Finset.sum_div,div_div,div_pow]
    field_simp [hX.ne',hY.ne']
    nlinarith
  rw [coeff]
  refine hnorm.trans ?_
  rw [sqb,sqU]
  exact mul_le_mul_of_nonneg_right energy (taoMean_nonneg (fun x => by
    have hx : 0 ≤ I x := by rcases indicator x with h | h <;> simp [h]
    exact mul_nonneg hx (sq_nonneg _)))

end NormalizedCounting


section Bundles

variable {J K V : Type*} [DecidableEq J] [DecidableEq K]

/-- A downward-closed family of faces, with an injective coordinate projection
on every face. The projection need not be injective on the ambient vertices. -/
structure TaoBundle (H : Finset (Finset J)) (K : Type*) [DecidableEq K] where
  faces : Finset (Finset K)
  projection : K → J
  down : ∀ f ∈ faces, ∀ g ⊆ f, g ∈ faces
  face_inj : ∀ g ∈ faces, Set.InjOn projection ↑g
  face_image : ∀ g ∈ faces, g.image projection ∈ H

variable {H : Finset (Finset J)}

private theorem source_preimage {π : K → J} {g : Finset K} (v : g.image π) :
    ∃ k, k ∈ g ∧ π k = v.val := mem_image.mp v.property

/-- Transport an assignment to the base coordinates of a face. -/
noncomputable def taoFaceTuple (π : K → J) (g : Finset K) (x : K → V) :
    (g.image π) → V :=
  fun v => x (Classical.choose (source_preimage v))

theorem taoFaceTuple_apply {π : K → J} {g : Finset K} (inj : Set.InjOn π ↑g)
    (x : K → V) {k : K} (hk : k ∈ g) :
    taoFaceTuple π g x ⟨π k,mem_image_of_mem π hk⟩ = x k := by
  unfold taoFaceTuple
  have hc := Classical.choose_spec (source_preimage ⟨π k,mem_image_of_mem π hk⟩)
  exact congrArg x (inj hc.1 hk hc.2)

theorem taoFaceTuple_restrict {π : K → J} {f g : Finset K} (hfg : f ⊆ g)
    (inj : Set.InjOn π ↑g) (x : K → V) :
    (fun i : f.image π => taoFaceTuple π g x ⟨i.val,image_subset_image hfg i.property⟩) =
      taoFaceTuple π f x := by
  funext i
  obtain ⟨k,hk,eq⟩ := mem_image.mp i.property
  have hi : i = ⟨π k,mem_image_of_mem π hk⟩ := Subtype.ext eq.symm
  subst i
  rw [taoFaceTuple_apply inj x (hfg hk),taoFaceTuple_apply (inj.mono hfg) x hk]

theorem taoFaceTuple_congr {π : K → J} {g : Finset K} {x x' : K → V}
    (eq : ∀ k ∈ g, x k = x' k) :
    taoFaceTuple π g x = taoFaceTuple π g x' := by
  funext v
  exact eq _ (Classical.choose_spec (source_preimage v)).1

/-- Remove one maximal face and keep the whole boundary. -/
def TaoBundle.deleteMax (B : TaoBundle H K) (g : Finset K)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) : TaoBundle H K where
  faces := B.faces.erase g
  projection := B.projection
  down := by
    intro f hf u hu
    obtain ⟨une,hm⟩ := mem_erase.mp hf
    refine mem_erase.mpr ⟨?_,B.down f hm u hu⟩
    intro eq
    exact une (maximal f hm (eq ▸ hu)).symm
  face_inj := fun f hf => B.face_inj f (mem_erase.mp hf).2
  face_image := fun f hf => B.face_image f (mem_erase.mp hf).2

/-- Restriction to lower ranks, on the same ambient sample space. -/
def TaoBundle.below (B : TaoBundle H K) (r : ℕ) : TaoBundle H K where
  faces := B.faces.filter (fun f => f.card < r)
  projection := B.projection
  down := by
    intro f hf u hu
    obtain ⟨hf,hcard⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨B.down f hf u hu,(card_le_card hu).trans_lt hcard⟩
  face_inj := fun f hf => B.face_inj f (mem_filter.mp hf).1
  face_image := fun f hf => B.face_image f (mem_filter.mp hf).1

/-- The strict boundary of a face, keeping the ambient sample space. -/
def TaoBundle.boundary (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces) :
    TaoBundle H K where
  faces := g.powerset.erase g
  projection := B.projection
  down := by
    intro f hf u hu
    obtain ⟨hf,hfg⟩ := mem_erase.mp hf
    have sub := mem_powerset.mp hfg
    refine mem_erase.mpr ⟨?_,mem_powerset.mpr (hu.trans sub)⟩
    intro eq
    exact hf (Subset.antisymm sub (eq ▸ hu))
  face_inj := fun f hf => B.face_inj f (B.down g hg f (mem_powerset.mp (mem_erase.mp hf).2))
  face_image := fun f hf => B.face_image f (B.down g hg f (mem_powerset.mp (mem_erase.mp hf).2))

theorem TaoBundle.boundary_faces_subset_delete (B : TaoBundle H K)
    (g : Finset K) (hg : g ∈ B.faces)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) :
    (B.boundary g hg).faces ⊆ (B.deleteMax g maximal).faces := by
  intro f hf
  obtain ⟨hne,sub⟩ := mem_erase.mp hf
  exact mem_erase.mpr ⟨hne,B.down g hg f (mem_powerset.mp sub)⟩

theorem tao_face_image_card {π : K → J} {g : Finset K}
    (inj : Set.InjOn π ↑g) : (g.image π).card = g.card :=
  card_image_of_injOn inj

/-- The partial assignment on the strict boundary, with one indicator for
each lower face. -/
noncomputable def taoBundleEvent (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) (x : K → V) : ℝ := by
  classical
  exact ∏ g ∈ B.faces, if taoFaceTuple B.projection g x ∈ A (g.image B.projection) then 1 else 0

open Classical in
theorem taoBundleEvent_eq_indicator (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) (x : K → V) :
    taoBundleEvent A B x =
      if ∀ g ∈ B.faces, taoFaceTuple B.projection g x ∈ A (g.image B.projection)
      then 1 else 0 := by
  classical
  unfold taoBundleEvent
  by_cases h : ∀ g ∈ B.faces, taoFaceTuple B.projection g x ∈ A (g.image B.projection)
  · rw [if_pos h]
    exact prod_eq_one (fun g hg => if_pos (h g hg))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨g,hg,hn⟩ := h
    exact prod_eq_zero hg (if_neg hn)

/-- The factorized prediction for a joint atom. -/
noncomputable def taoBundlePrediction (p : Finset J → ℝ) (B : TaoBundle H K) : ℝ :=
  ∏ g ∈ B.faces, p (g.image B.projection)

theorem taoBundlePrediction_nonnegative (p : Finset J → ℝ) (B : TaoBundle H K)
    (hn : ∀ e ∈ H, 0 ≤ p e) : 0 ≤ taoBundlePrediction p B :=
  prod_nonneg fun g hg => hn _ (B.face_image _ hg)

theorem taoBundlePrediction_deleteMax (p : Finset J → ℝ) (B : TaoBundle H K)
    (g : Finset K) (hg : g ∈ B.faces) (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) :
    taoBundlePrediction p B =
      p (g.image B.projection) * taoBundlePrediction p (B.deleteMax g maximal) := by
  unfold taoBundlePrediction
  exact (mul_prod_erase B.faces (fun f : Finset K => p (f.image B.projection)) hg).symm

end Bundles


section GoodAtoms

variable {J K V : Type*} [DecidableEq J] [DecidableEq K]

/-- Pull a tuple back to a subface. -/
def taoRestrict {e f : Finset J} (sub : f ⊆ e) (x : e → V) : f → V :=
  fun i => x ⟨i.val,sub i.property⟩

noncomputable def taoAtomIndicator (A : (e : Finset J) → Finset (e → V))
    (e : Finset J) (x : e → V) : ℝ := by
  classical
  exact if x ∈ A e then 1 else 0

/-- The product of the indicators for all strict subfaces of one source face. -/
noncomputable def taoBoundaryIndicator (A : (e : Finset J) → Finset (e → V))
    (e : Finset J) (x : e → V) : ℝ :=
  ∏ f : ↥(e.powerset.erase e),
    taoAtomIndicator A f.val (taoRestrict (mem_powerset.mp (mem_erase.mp f.property).2) x)

private theorem face_image_eq_iff {π : K → J} {g a b : Finset K}
    (inj : Set.InjOn π ↑g) (hag : a ⊆ g) (hbg : b ⊆ g) :
    a.image π = b.image π ↔ a = b := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  intro h
  ext k
  constructor
  · intro hk
    have hmem : π k ∈ b.image π := h ▸ mem_image_of_mem π hk
    obtain ⟨u,hu,eq⟩ := mem_image.mp hmem
    rw [← inj (hbg hu) (hag hk) eq]
    exact hu
  · intro hk
    have hmem : π k ∈ a.image π := h.symm ▸ mem_image_of_mem π hk
    obtain ⟨u,hu,eq⟩ := mem_image.mp hmem
    rw [← inj (hag hu) (hbg hk) eq]
    exact hu

private theorem image_strict_powerset {π : K → J} {g : Finset K}
    (inj : Set.InjOn π ↑g) :
    (g.powerset.erase g).image (fun f => f.image π) =
      (g.image π).powerset.erase (g.image π) := by
  ext f
  constructor
  · intro hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨hne,hsub⟩ := mem_erase.mp ha
    have sub := mem_powerset.mp hsub
    refine mem_erase.mpr ⟨fun eq => hne ((face_image_eq_iff inj sub (Subset.refl _)).mp eq),?_⟩
    exact mem_powerset.mpr (image_subset_image sub)
  · intro hf
    obtain ⟨hne,hsub⟩ := mem_erase.mp hf
    have sub := mem_powerset.mp hsub
    let a := g.filter (fun k => π k ∈ f)
    have a_sub : a ⊆ g := filter_subset _ _
    have a_image : a.image π = f := by
      ext j
      constructor
      · intro hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp hk).2
      · intro hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp (sub hj)
        exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hj⟩,rfl⟩
    refine mem_image.mpr ⟨a,mem_erase.mpr ⟨?_, mem_powerset.mpr a_sub⟩,a_image⟩
    intro eq
    exact hne (by rwa [eq,eq_comm] at a_image)

variable {H : Finset (Finset J)}

theorem taoBundleEvent_boundary (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces) (x : K → V) :
    taoBundleEvent A (B.boundary g hg) x =
      taoBoundaryIndicator A (g.image B.projection) (taoFaceTuple B.projection g x) := by
  classical
  let π := B.projection
  let inj := B.face_inj g hg
  have mapIdentity := image_strict_powerset inj
  let F : (g.powerset.erase g) → ((g.image π).powerset.erase (g.image π)) :=
    fun f => ⟨f.val.image π, mapIdentity ▸ mem_image_of_mem (fun s => s.image π) f.property⟩
  have injective : Function.Injective F := by
    intro a b eq
    apply Subtype.ext
    exact (face_image_eq_iff inj (mem_powerset.mp (mem_erase.mp a.property).2)
      (mem_powerset.mp (mem_erase.mp b.property).2)).mp (congrArg Subtype.val eq)
  have surjective : Function.Surjective F := by
    intro f
    have hf : f.val ∈ (g.powerset.erase g).image (fun s => s.image π) := by rw [mapIdentity]; exact f.property
    obtain ⟨a,ha,eq⟩ := mem_image.mp hf
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  unfold taoBoundaryIndicator
  let w (f : ↥((g.image π).powerset.erase (g.image π))) :=
    taoAtomIndicator A f.val (taoRestrict (mem_powerset.mp (mem_erase.mp f.property).2) (taoFaceTuple π g x))
  have eqProd : (∏ f : ↥(g.powerset.erase g), w (F f)) = ∏ f, w f :=
    Fintype.prod_equiv (Equiv.ofBijective F ⟨injective,surjective⟩) _ _ (fun _ => rfl)
  change taoBundleEvent A _ x = ∏ f, w f
  rw [← eqProd]
  rw [taoBundleEvent]
  change (∏ f ∈ g.powerset.erase g, taoAtomIndicator A (f.image π) (taoFaceTuple π f x)) =
    ∏ f : ↥(g.powerset.erase g), _
  rw [← prod_attach]
  apply Fintype.prod_congr
  intro f
  change taoAtomIndicator A (f.val.image π) (taoFaceTuple π f.val x) = _
  rw [← taoFaceTuple_restrict (mem_powerset.mp (mem_erase.mp f.property).2) inj x]
  rfl

/-- Local indicator, boundary decomposition, and discrepancy data. -/
structure TaoGoodAtomData (H : Finset (Finset J)) (V : Type*) [Fintype V] where
  atoms : (e : Finset J) → Finset (e → V)
  p : Finset J → ℝ
  fine : (e : Finset J) → (e → V) → ℝ
  residual : (e : Finset J) → (e → V) → ℝ
  p_range : ∀ e ∈ H, 0 ≤ p e ∧ p e ≤ 1
  empty_atoms : ∀ x : (∅ : Finset J) → V, x ∈ atoms ∅
  empty_weight : p ∅ = 1
  pointwise_split : ∀ e ∈ H, ∀ x : e → V, taoBoundaryIndicator atoms e x = 1 →
    taoAtomIndicator atoms e x = p e + fine e x + residual e x

private theorem taoBundleEvent_eq_zero_if_boundary_zero (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) (x : K → V)
    (zero : taoBundleEvent A (B.boundary g hg) x = 0) :
    taoBundleEvent A (B.deleteMax g maximal) x = 0 := by
  classical
  rw [taoBundleEvent_eq_indicator] at zero ⊢
  split_ifs at zero with h
  · norm_num at zero
  · exact if_neg (fun hx => h (fun f hf => hx f (B.boundary_faces_subset_delete g hg maximal hf)))

theorem taoBundleEvent_deleteMax [Fintype V] (D : TaoGoodAtomData H V)
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) (x : K → V) :
    taoBundleEvent D.atoms B x =
      taoBundleEvent D.atoms (B.deleteMax g maximal) x *
        (D.p (g.image B.projection) +
          D.fine (g.image B.projection) (taoFaceTuple B.projection g x) +
          D.residual (g.image B.projection) (taoFaceTuple B.projection g x)) := by
  classical
  let π := B.projection
  let W := taoBundleEvent D.atoms (B.deleteMax g maximal) x
  have raw : taoBundleEvent D.atoms B x =
      taoAtomIndicator D.atoms (g.image π) (taoFaceTuple π g x) * W := by
    unfold taoBundleEvent W
    exact (mul_prod_erase _ _ hg).symm
  by_cases h : taoBundleEvent D.atoms (B.boundary g hg) x = 1
  · rw [taoBundleEvent_boundary] at h
    rw [raw,D.pointwise_split _ (B.face_image g hg) _ h,mul_comm]
  · have zero : taoBundleEvent D.atoms (B.boundary g hg) x = 0 := by
      rw [taoBundleEvent_eq_indicator] at h ⊢
      split_ifs at h ⊢ <;> simp_all
    have hW : W = 0 := taoBundleEvent_eq_zero_if_boundary_zero D.atoms B g hg maximal x zero
    rw [raw,hW,mul_zero,show taoBundleEvent D.atoms (B.deleteMax g maximal) x = 0 from hW,zero_mul]

end GoodAtoms

section CutTests

variable {J V ι : Type*} [DecidableEq J] [Fintype V] [Nonempty V]

/-- A test that is an intersection of conditions on codimension-one faces. -/
def TaoCutTest (e : Finset J) (Q : (e → V) → Prop) : Prop :=
  ∃ C : (v : e) → Finset (↥(e.erase v.val) → V),
    ∀ x, Q x ↔ ∀ v : e, taoRestrict (erase_subset _ _) x ∈ C v

/-- Group conditions according to any coordinate that each condition omits. -/
theorem taoCutTest_of_omitted_coordinates (e : Finset J) (P : ι → (e → V) → Prop)
    (select : ι → e)
    (stable : ∀ i x y, (∀ k : e, k ≠ select i → x k = y k) → (P i x ↔ P i y)) :
    TaoCutTest e (fun x => ∀ i, P i x) := by
  classical
  let defaultValue : V := Classical.choice inferInstance
  let extend (v : e) (rest : ↥(e.erase v.val) → V) (k : e) : V :=
    if h : k = v then defaultValue else
      rest ⟨k.val,mem_erase.mpr ⟨fun hv => h (Subtype.ext hv),k.property⟩⟩
  let C (v : e) := univ.filter (fun r : ↥(e.erase v.val) → V =>
    ∀ i, select i = v → P i (extend v r))
  have agree (v : e) (x : e → V) (k : e) (hne : k ≠ v) :
      x k = extend v (taoRestrict (erase_subset _ _) x) k := by
    simp [extend,hne,taoRestrict]
  refine ⟨C,?_⟩
  intro x
  constructor
  · intro hx v
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    exact (stable i x _ (by simpa only [hi] using agree v x)).mp (hx i)
  · intro hx i
    have h := (mem_filter.mp (hx (select i))).2 i rfl
    exact (stable i x _ (agree (select i) x)).mpr h

open Classical in
/-- A discrepancy bound over codimension-one tests, normalized by the size of
the assignment space. -/
def TaoResidualBound (e : Finset J) (c : (e → V) → ℝ) (δ : ℝ) : Prop :=
  ∀ C : (v : e) → Finset (↥(e.erase v.val) → V),
    |taoMean (fun x => (∏ v : e,
      if taoRestrict (erase_subset _ _) x ∈ C v then (1 : ℝ) else 0) * c x)| ≤ δ

open Classical in
theorem TaoResidualBound.of_test {e : Finset J} {c : (e → V) → ℝ} {δ : ℝ}
    (h : TaoResidualBound e c δ) (Q : (e → V) → Prop) (hQ : TaoCutTest e Q) :
    |taoMean (fun x => (if Q x then (1 : ℝ) else 0) * c x)| ≤ δ := by
  classical
  obtain ⟨C,hC⟩ := hQ
  have point (x : e → V) :
      (if Q x then (1 : ℝ) else 0) =
        ∏ v : e, if taoRestrict (erase_subset _ _) x ∈ C v then (1 : ℝ) else 0 := by
    have htest := hC x
    by_cases hx : Q x
    · rw [if_pos hx]
      symm
      exact prod_eq_one (fun v _ => if_pos (htest.mp hx v))
    · rw [if_neg hx]
      obtain ⟨v,hv⟩ : ∃ v : e, taoRestrict (erase_subset _ _) x ∉ C v := by
        by_contra hn
        push_neg at hn
        exact hx (htest.mpr hn)
      symm
      exact prod_eq_zero (mem_univ v) (if_neg hv)
  have heq : (taoMean (fun x => (if Q x then (1 : ℝ) else 0) * c x)) =
      taoMean (fun x => (∏ v : e,
        if taoRestrict (erase_subset _ _) x ∈ C v then (1 : ℝ) else 0) * c x) :=
    taoMean_congr (fun x => by rw [point x])
  rw [heq]
  exact h C

end CutTests


section FreezingCoordinates

variable {J K V : Type*} [DecidableEq J] [DecidableEq K] [Fintype K]
variable [Fintype V] [Nonempty V]
variable {H : Finset (Finset J)}

/-- The source coordinates of a face and its outside assignments are
independent uniform samples. -/
noncomputable def taoFaceAssignmentSplit (π : K → J) (g : Finset K) (inj : Set.InjOn π ↑g) :
    (K → V) ≃ ((g.image π → V) × (↥(gᶜ) → V)) where
  toFun x := (taoFaceTuple π g x,fun k => x k.val)
  invFun t k := if hg : k ∈ g then t.1 ⟨π k,mem_image_of_mem π hg⟩
    else t.2 ⟨k,mem_compl.mpr hg⟩
  left_inv x := by
    funext k
    by_cases hg : k ∈ g
    · simp only [dif_pos hg]
      exact taoFaceTuple_apply inj x hg
    · simp [hg]
  right_inv t := by
    apply Prod.ext
    · funext i
      obtain ⟨k,hk,eq⟩ := mem_image.mp i.property
      have h' : i = ⟨π k,mem_image_of_mem π hk⟩ := Subtype.ext eq.symm
      subst i
      change taoFaceTuple π g (fun u => if hu : u ∈ g then t.1 ⟨π u,mem_image_of_mem π hu⟩
        else t.2 ⟨u,mem_compl.mpr hu⟩) _ = _
      rw [taoFaceTuple_apply inj _ hk,dif_pos hk]
    · funext k
      simp [mem_compl.mp k.property]

theorem taoFaceAssignmentSplit_source (π : K → J) (g : Finset K)
    (inj : Set.InjOn π ↑g) (t : g.image π → V) (y : ↥(gᶜ) → V) :
    taoFaceTuple π g ((taoFaceAssignmentSplit π g inj).symm (t,y)) = t :=
  congrArg Prod.fst ((taoFaceAssignmentSplit π g inj).apply_symm_apply (t,y))

open Classical in
theorem taoMean_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (F : Y → ℝ) : taoMean (fun x => F (e x)) = taoMean F := by
  unfold taoMean
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem taoMean_prod {X Y : Type*} [Fintype X] [Fintype Y] (F : X × Y → ℝ) :
    taoMean F = taoMean (fun x => taoMean (fun y => F (x,y))) := by
  unfold taoMean
  rw [Fintype.sum_prod_type,← Finset.sum_div,Fintype.card_prod,Nat.cast_mul,div_div,mul_comm]

theorem taoMean_abs_le_of_uniform_bound {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (δ : ℝ) (h : ∀ x, |f x| ≤ δ) : |taoMean f| ≤ δ := by
  have bound : |taoMean f| ≤ taoMean (fun x => |f x|) := by
    unfold taoMean
    rw [abs_div,abs_of_nonneg (show 0 ≤ (Fintype.card X : ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  exact bound.trans ((taoMean_mono h).trans_eq (taoMean_const δ))

/-- Reexpress a weighted average by first averaging over the outside of one
face, using the source coordinates on the face. -/
theorem taoMean_freeze (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (W : (K → V) → ℝ) (b : (g.image B.projection → V) → ℝ) :
    (taoMean (fun x => W x * b (taoFaceTuple B.projection g x))) =
      taoMean (fun t => taoMean (fun y =>
        W ((taoFaceAssignmentSplit B.projection g (B.face_inj g hg)).symm (t,y))) * b t) := by
  classical
  let split := taoFaceAssignmentSplit (V := V) B.projection g (B.face_inj g hg)
  rw [show (taoMean (fun x => W x * b (taoFaceTuple B.projection g x))) =
      taoMean (fun z => W (split.symm z) * b (taoFaceTuple B.projection g (split.symm z))) from
      (taoMean_equiv split.symm _).symm,taoMean_prod]
  apply taoMean_congr
  intro t
  rw [← taoMean_mul_right]
  exact taoMean_congr fun y => by
    rw [show taoFaceTuple B.projection g (split.symm (t,y)) = t from
      taoFaceAssignmentSplit_source B.projection g (B.face_inj g hg) t y]

end FreezingCoordinates


section BundleMass

variable {J K V : Type*} [DecidableEq J] [DecidableEq K] [Fintype K]
variable [Fintype V] [Nonempty V] {H : Finset (Finset J)}

/-- The mean of the joint atom indicator over all bundle coordinates. -/
noncomputable def taoBundleMass (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) : ℝ :=
  taoMean (taoBundleEvent A B)

theorem taoBundleEvent_cases (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) (x : K → V) :
    taoBundleEvent A B x = 0 ∨ taoBundleEvent A B x = 1 := by
  classical
  rw [taoBundleEvent_eq_indicator]
  split_ifs <;> simp

theorem taoBundleMass_nonnegative (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) : 0 ≤ taoBundleMass A B := by
  apply taoMean_nonneg
  intro x
  rcases taoBundleEvent_cases A B x with h | h <;> simp [h]

/-- Monotonicity of indicators when the face constraints are nested. -/
theorem taoBundleEvent_mono {A : (e : Finset J) → Finset (e → V)}
    {B C : TaoBundle H K} (hprojection : B.projection = C.projection)
    (faces : C.faces ⊆ B.faces) (x : K → V) :
    taoBundleEvent A B x ≤ taoBundleEvent A C x := by
  classical
  rw [taoBundleEvent_eq_indicator,taoBundleEvent_eq_indicator]
  split_ifs with h₁ h₂ h₂ <;> try norm_num
  apply h₂
  intro f hf
  let P (π : K → J) := taoFaceTuple π f x ∈ A (f.image π)
  exact (congrArg P hprojection).mp (h₁ f (faces hf))

theorem taoBundleMass_boundary (A : (e : Finset J) → Finset (e → V))
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces) :
    taoBundleMass A (B.boundary g hg) = taoMean (taoBoundaryIndicator A (g.image B.projection)) := by
  unfold taoBundleMass
  let split := taoFaceAssignmentSplit (V := V) B.projection g (B.face_inj g hg)
  rw [show (taoMean (taoBundleEvent A (B.boundary g hg))) =
      taoMean (fun z => taoBundleEvent A (B.boundary g hg) (split.symm z)) from
    (taoMean_equiv split.symm _).symm,taoMean_prod]
  apply taoMean_congr
  intro t
  calc
    _ = taoMean (fun _ : ↥(gᶜ) → V => taoBoundaryIndicator A (g.image B.projection) t) := by
      apply taoMean_congr
      intro y
      rw [taoBundleEvent_boundary,show taoFaceTuple B.projection g (split.symm (t,y)) = t from
        taoFaceAssignmentSplit_source B.projection g (B.face_inj g hg) t y]
    _ = _ := taoMean_const _

theorem taoBundleMass_deleteMax (D : TaoGoodAtomData H V)
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) :
    taoBundleMass D.atoms B =
      D.p (g.image B.projection) * taoBundleMass D.atoms (B.deleteMax g maximal) +
        taoMean (fun x => taoBundleEvent D.atoms (B.deleteMax g maximal) x *
          D.fine (g.image B.projection) (taoFaceTuple B.projection g x)) +
        taoMean (fun x => taoBundleEvent D.atoms (B.deleteMax g maximal) x *
          D.residual (g.image B.projection) (taoFaceTuple B.projection g x)) := by
  unfold taoBundleMass
  simp_rw [← taoMean_mul_left, ← taoMean_add]
  apply taoMean_congr
  intro x
  rw [taoBundleEvent_deleteMax D B g hg maximal x]
  ring

/-- The squared fine error reduces to a mean over the strict boundary and a
mean over the doubled lower-rank pattern. -/
theorem taoBundle_fine_sq_le (D : TaoGoodAtomData H V)
    (B : TaoBundle H K) (g : Finset K) (hg : g ∈ B.faces)
    (maximal : ∀ f ∈ B.faces, g ⊆ f → g = f) (ε doubledMass : ℝ)
    (henergy : taoMean (fun t =>
      D.fine (g.image B.projection) t ^ 2 * taoBoundaryIndicator D.atoms (g.image B.projection) t)
      ≤ ε * taoMean (taoBoundaryIndicator D.atoms (g.image B.projection)))
    (hdoubled : doubledMass = taoMean (fun t =>
      (taoMean (fun y => taoBundleEvent D.atoms (B.below g.card)
        ((taoFaceAssignmentSplit B.projection g (B.face_inj g hg)).symm (t,y))))^2)) :
    (taoMean (fun x => taoBundleEvent D.atoms (B.deleteMax g maximal) x *
      D.fine (g.image B.projection) (taoFaceTuple B.projection g x)))^2 ≤
      ε * taoBundleMass D.atoms (B.boundary g hg) * doubledMass := by
  classical
  let π := B.projection
  let e := g.image π
  let split := taoFaceAssignmentSplit (V := V) π g (B.face_inj g hg)
  let W (t : e → V) (y : ↥(gᶜ) → V) := taoBundleEvent D.atoms (B.deleteMax g maximal) (split.symm (t,y))
  let U (t : e → V) (y : ↥(gᶜ) → V) := taoBundleEvent D.atoms (B.below g.card) (split.symm (t,y))
  let I := taoBoundaryIndicator D.atoms e
  let b := D.fine e
  have bsub : (B.boundary g hg).faces ⊆ (B.below g.card).faces := by
    intro f hf
    obtain ⟨hne,hsub⟩ := mem_erase.mp hf
    have sub := mem_powerset.mp hsub
    exact mem_filter.mpr ⟨B.down g hg f sub, card_lt_card (ssubset_of_subset_of_ne sub hne)⟩
  have lowersub : (B.below g.card).faces ⊆ (B.deleteMax g maximal).faces := by
    intro f hf
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hf
    exact mem_erase.mpr ⟨fun eq => (lt_irrefl _ (eq ▸ hlt)),hmem⟩
  have Ieq (t : e → V) (y : ↥(gᶜ) → V) : I t =
      taoBundleEvent D.atoms (B.boundary g hg) (split.symm (t,y)) := by
    rw [taoBundleEvent_boundary]
    exact congrArg I (taoFaceAssignmentSplit_source π g (B.face_inj g hg) t y).symm
  have Icases (t : e → V) : I t = 0 ∨ I t = 1 := by
    rw [Ieq t (Classical.choice (inferInstance : Nonempty (↥(gᶜ) → V)))]
    exact taoBundleEvent_cases _ _ _
  have Wnonneg (t : e → V) (y : ↥(gᶜ) → V) : 0 ≤ W t y := by
    rcases taoBundleEvent_cases D.atoms (B.deleteMax g maximal) (split.symm (t,y)) with h | h <;>
      simp [W,h]
  have Wle (t : e → V) (y : ↥(gᶜ) → V) : W t y ≤ U t y :=
    taoBundleEvent_mono (B := B.deleteMax g maximal) (C := B.below g.card) rfl lowersub _
  have Ule (t : e → V) (y : ↥(gᶜ) → V) : U t y ≤ I t := by
    rw [Ieq t y]
    exact taoBundleEvent_mono (B := B.below g.card) (C := B.boundary g hg) rfl bsub _
  have target1 (t : e → V) (y : ↥(gᶜ) → V) : W t y ≤ I t * U t y := by
    rcases Icases t with h | h
    · have hU := (Ule t y).trans_eq h
      simpa [h] using (Wle t y).trans hU
    · simpa [h] using Wle t y
  have target2 (t : e → V) (y : ↥(gᶜ) → V) : I t * W t y = W t y := by
    rcases Icases t with h | h
    · have wz : W t y = 0 := le_antisymm (((Wle t y).trans (Ule t y)).trans_eq h) (Wnonneg t y)
      simp [h,wz]
    · simp [h]
  have supports (t : e → V) : I t * (taoMean (U t))^2 = (taoMean (U t))^2 := by
    rcases Icases t with h | h
    · have uz (y : ↥(gᶜ) → V) : U t y = 0 :=
        le_antisymm ((Ule t y).trans_eq h) ((Wnonneg t y).trans (Wle t y))
      simp [h,taoMean,uz]
    · simp [h]
  have main := taoMean_boundary_energy_sq_le W U b I ε Wnonneg target1 Icases target2 henergy
  rw [taoMean_freeze B g hg,taoBundleMass_boundary D.atoms B g hg,hdoubled]
  exact main.trans_eq (congrArg (fun R => ε * taoMean I * R) (taoMean_congr supports))

end BundleMass

end AntiRamsey

