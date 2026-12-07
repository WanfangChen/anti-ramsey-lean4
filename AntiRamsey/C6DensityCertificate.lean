import AntiRamsey.SixVertexParity
import AntiRamsey.ExternalStatements
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import AntiRamsey.PartiteRemoval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import AntiRamsey.OrderedSix

/-! The six-vertex certificate from Appendix A of Chen–Hou–Liu–Zhang–Zhao.

The local integer check enumerates all 15-bit graphs on six vertices. The
mask tables describe the ordered vertex paths, the disjoint pair positions,
and the parity templates. The geometry of these tables is checked in Lean.
The finite searches marked `decide +native` use Lean's native evaluator.
The subsequent averaging proof is deductive.
-/

namespace AntiRamsey.C6Certificate

open Finset
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def pair (i : Fin 15) : Finset (Fin 6) :=
  ![{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5},{3,4},{3,5},{4,5}] i

private theorem pair_card (i : Fin 15) : (pair i).card = 2 := by
  fin_cases i <;> decide

private theorem pair_surjective (p : Finset (Fin 6)) (hp : p.card = 2) :
    ∃ i : Fin 15, pair i = p := by
  have h : ∀ p : Finset (Fin 6), p ∈ completeEdges 2 → ∃ i : Fin 15, pair i = p := by decide +native
  exact h p (mem_completeEdges.mpr hp)

private def coPair (i : Fin 15) : Finset (Fin 6) := (pair i)ᶜ

private theorem coPair_card (i : Fin 15) : (coPair i).card = 4 := by
  rw [coPair,card_compl,Fintype.card_fin,pair_card]

private theorem coPair_surjective (e : Finset (Fin 6)) (he : e.card = 4) :
    ∃ i : Fin 15, coPair i = e := by
  obtain ⟨i,hi⟩ := pair_surjective eᶜ (by rw [card_compl,Fintype.card_fin,he])
  exact ⟨i,by simp [coPair,hi]⟩

private def encode (G : Hypergraph (Fin 6)) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 15 => decide (coPair i ∈ G))).toNat

private theorem encode_bound (G : Hypergraph (Fin 6)) : encode G < 32768 := by
  unfold encode
  have h := (BitVec.ofBoolListLE (List.ofFn fun i : Fin 15 => decide (coPair i ∈ G))).isLt
  simpa only [List.length_ofFn] using h

private theorem encode_bit (G : Hypergraph (Fin 6)) (i : Fin 15) :
    (encode G).testBit i = decide (coPair i ∈ G) := by
  unfold encode
  change (BitVec.ofBoolListLE _).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dif_pos,
    Option.getD_some]

private theorem mask_edge (G : Hypergraph (Fin 6)) (p : ℕ) (i : Fin 15)
    (contains : (encode G &&& p) = p) (inc : p.testBit i = true) :
    coPair i ∈ G := by
  have h := congrArg (fun m : ℕ => m.testBit i.val) contains
  simpa [Nat.testBit_and,encode_bit,inc] using h

private def pathWords : List Nat := [
  44790, 38310, 43710, 30750, 36150, 29670, 44610, 38130, 42450, 23010, 34890, 21930,
  43350, 30390, 42270, 22830, 27150, 20670, 35610, 29130, 34530, 21570, 26970, 20490,
  44760, 38280, 43680, 30720, 36120, 29640, 44400, 37920, 41160, 15240, 33600, 14160,
  43140, 30180, 40980, 15060, 25860, 12900, 35400, 28920, 33240, 13800, 25680, 12720,
  44550, 38070, 42390, 22950, 34830, 21870, 44370, 37890, 41130, 15210, 33570, 14130,
  41850, 22410, 40770, 14850, 18090, 11610, 34110, 21150, 33030, 13590, 17910, 11430,
  43260, 30300, 42180, 22740, 27060, 20580, 43080, 30120, 40920, 15000, 25800, 12840,
  41820, 22380, 40740, 14820, 18060, 11580, 26340, 19860, 25260, 12300, 17700, 11220,
  35490, 29010, 34410, 21450, 26850, 20370, 35310, 28830, 33150, 13710, 25590, 12630,
  34050, 21090, 32970, 13530, 17850, 11370, 26310, 19830, 25230, 12270, 17670, 11190,
  44785, 38305, 43705, 30745, 36145, 29665, 44605, 38125, 42445, 23005, 34885, 21925,
  43345, 30385, 42265, 22825, 27145, 20665, 35605, 29125, 34525, 21565, 26965, 20485,
  44725, 38245, 43645, 30685, 36085, 29605, 44185, 37705, 39865, 32305, 42925, 29965,
  39685, 24565, 35185, 28705, 31945, 24385, 44515, 38035, 42355, 22915, 34795, 21835,
  44155, 37675, 39835, 32275, 41635, 22195, 39475, 16795, 33895, 20935, 31735, 16615,
  43225, 30265, 42145, 22705, 27025, 20545, 42865, 29905, 39625, 24505, 41605, 22165,
  39445, 16765, 26125, 19645, 23965, 16405, 35455, 28975, 34375, 21415, 26815, 20335,
  35095, 28615, 31855, 24295, 33835, 20875, 31675, 16555, 26095, 19615, 23935, 16375,
  44750, 38270, 43670, 30710, 36110, 29630, 44390, 37910, 41150, 33590, 43130, 30170,
  40970, 25850, 35390, 28910, 33230, 25670, 44720, 38240, 43640, 30680, 36080, 29600,
  44180, 37700, 39860, 32300, 42920, 29960, 39680, 24560, 35180, 28700, 31940, 24380,
  44300, 37820, 41060, 33500, 44120, 37640, 39800, 32240, 40340, 39260, 32600, 31520,
  43010, 30050, 40850, 25730, 42830, 29870, 39590, 24470, 40310, 39230, 24830, 23750,
  35240, 28760, 33080, 25520, 35060, 28580, 31820, 24260, 32540, 31460, 24800, 23720,
  44535, 38055, 42375, 34815, 44355, 37875, 41115, 33555, 41835, 40755, 34095, 33015,
  44505, 38025, 42345, 34785, 44145, 37665, 39825, 32265, 41625, 39465, 33885, 31725,
  44295, 37815, 41055, 33495, 44115, 37635, 39795, 32235, 40335, 39255, 32595, 31515,
  41715, 40635, 41535, 39375, 40275, 39195, 33945, 32865, 33765, 31605, 32505, 31425,
  43240, 42160, 43060, 40900, 41800, 40720, 43210, 42130, 42850, 39610, 41590, 39430,
  43000, 40840, 42820, 39580, 40300, 39220, 41710, 40630, 41530, 39370, 40270, 39190]

private def pathMasks : List Nat := [
  21025, 25121, 13345, 25633, 14369, 22561, 17985, 19009, 7233, 22593, 11329, 25665,
  9857, 11393, 6785, 14465, 19073, 25217, 6913, 7425, 9985, 13569, 18177, 21249,
  20578, 24674, 12450, 24738, 12578, 20770, 17090, 17218, 4994, 21250, 9090, 25218,
  9410, 9602, 5442, 13570, 17730, 25666, 6466, 6530, 10434, 14466, 18626, 22594,
  17508, 18532, 3268, 18628, 3396, 17732, 17060, 17188, 1924, 18180, 2948, 19076,
  6308, 6532, 5412, 7428, 20772, 22564, 9508, 9604, 10404, 11396, 24740, 25636,
  8872, 10408, 2760, 10440, 2952, 9096, 9320, 9512, 1864, 9992, 3400, 11336,
  6248, 6472, 4904, 6920, 12584, 14376, 17192, 17224, 18536, 19016, 24680, 25128,
  4912, 5424, 1872, 5456, 1936, 5008, 6256, 6320, 2768, 6800, 3280, 7248,
  9328, 9424, 8880, 9872, 12464, 13360, 17072, 17104, 17520, 18000, 20592, 21040,
  20995, 25091, 13315, 25603, 14339, 22531, 17925, 18949, 7173, 22533, 11269, 25605,
  9737, 11273, 6665, 14345, 18953, 25097, 6673, 7185, 9745, 13329, 17937, 21009,
  20518, 24614, 12330, 24618, 12338, 20530, 16940, 16948, 4664, 8760, 9260, 9272,
  5172, 17460, 6196, 6200, 10284, 18476, 17478, 18502, 3148, 18508, 3156, 17492,
  16970, 16978, 1624, 2648, 6218, 6232, 5202, 20562, 9298, 9304, 10314, 24650,
  8842, 10378, 2700, 10380, 2712, 8856, 9350, 9362, 1684, 3220, 6278, 6292,
  4754, 12434, 17042, 17044, 18566, 24710, 4882, 5394, 1812, 5396, 1816, 4888,
  6406, 6410, 2828, 3340, 9478, 9484, 8970, 12554, 17162, 17164, 17670, 20742,
  20547, 24643, 12419, 24707, 12547, 20739, 16582, 16710, 4486, 8582, 8394, 8586,
  4426, 16714, 4434, 4498, 8402, 16594, 20517, 24613, 12329, 24617, 12337, 20529,
  16492, 16500, 4216, 8312, 8364, 8376, 4276, 16564, 4404, 4408, 8492, 16684,
  17029, 17157, 908, 916, 16969, 16977, 728, 856, 4873, 4753, 8849, 8969,
  9289, 9481, 1356, 1368, 9349, 9361, 1236, 1428, 5381, 5201, 17489, 17669,
  6225, 6289, 2260, 2264, 6405, 6409, 2380, 2444, 10373, 10313, 18505, 18565,
  17445, 18469, 3205, 3333, 16550, 16678, 1414, 2438, 2220, 1324, 1332, 2228,
  17475, 18499, 3145, 3153, 16490, 16498, 1144, 2168, 2250, 1234, 1362, 2378,
  17027, 17155, 906, 914, 16937, 16945, 696, 824, 1801, 1681, 2705, 2825,
  6185, 4394, 6275, 4274, 5379, 5169, 9265, 8370, 9475, 8490, 10371, 10281,
  8745, 2633, 8298, 842, 2156, 812, 8835, 2693, 8358, 692, 2246, 722,
  9283, 1350, 9253, 1140, 1797, 1617, 6181, 4390, 6211, 4210, 4867, 4657]

private def parityMasks : List Nat := [
  0, 32736, 32286, 510, 29149, 3645, 4035, 28707, 19899, 12891, 13221, 19525,
  15462, 17286, 17016, 15768, 11127, 21655, 21865, 10889, 23210, 9546, 9396, 23380,
  26316, 6444, 6354, 26418, 5905, 26865, 26895, 5871]

private def pathVertex (q : Nat) (i : Fin 6) : Fin 6 :=
  ⟨(q / 6^((i.val + 1)%6))%6, Nat.mod_lt _ (by decide)⟩

private theorem path_witness_check :
    ∀ j : Fin 360,
      let q := pathWords.getD j 0
      let mask := pathMasks.getD j 0
      (∀ i k : Fin 6, pathVertex q i = pathVertex q k → i = k) ∧
      (∀ e ∈ tightCycleMinus 6 0, ∃ i : Fin 15, coPair i = e.image (pathVertex q) ∧
        mask.testBit i = true) := by decide +native

private theorem copy_of_pathMask (G : Hypergraph (Fin 6)) (p : ℕ)
    (hp : p ∈ pathMasks) (contains : (encode G &&& p) = p) :
    ∃ f : Fin 6 ↪ Fin 6, copyEdges f (tightCycleMinus 6 0) ⊆ G := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hp
  let t : Fin 360 := ⟨j.val,by exact j.isLt⟩
  let q := pathWords.getD t 0
  have hp' : pathMasks.getD t 0 = p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
    exact hj
  obtain ⟨inj, check⟩ := path_witness_check t
  let f : Fin 6 ↪ Fin 6 := ⟨pathVertex q,inj⟩
  refine ⟨f, ?_⟩
  intro s hs
  obtain ⟨e,he,rfl⟩ := mem_map.mp hs
  obtain ⟨i,hi,inc⟩ := check e he
  rw [hp'] at inc
  have edge := mask_edge G p i contains inc
  rw [hi] at edge
  change e.map f ∈ G
  rwa [Finset.map_eq_image]

private def labelPartMask (a : Fin 32) : Finset (Fin 6) :=
  univ.filter (fun v => a.val.testBit v.val)

private theorem parity_label_check : ∀ a : Fin 32, ∀ i : Fin 15,
    (parityMasks.getD a 0).testBit i = decide (coPair i ∈ oddTemplate (labelPartMask a)) := by
  decide +native

private theorem hasParity_of_parityMask (G : Hypergraph (Fin 6)) (h : encode G ∈ parityMasks) :
    HasParityOn (edgeIndicator G) (univ : Finset (Fin 6)) := by
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp h
  let a' : Fin 32 := ⟨a.val,by exact a.isLt⟩
  have hpop : parityMasks.getD a' 0 = encode G := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.isLt]
    exact ha
  let b : Fin 6 → ZMod 2 := fun v => if v ∈ labelPartMask a' then 1 else 0
  have hb : labelPart b = labelPartMask a' := by
    ext v
    by_cases h : v ∈ labelPartMask a' <;> simp [labelPart,b,h]
  refine ⟨b, fun e _ he => (edgeIndicator_eq_iff_mem_template G b he).mpr ?_⟩
  obtain ⟨i,rfl⟩ := coPair_surjective e he
  have check := parity_label_check a' i
  rw [hpop,encode_bit] at check
  rw [hb]
  exact decide_eq_decide.mp check

private def edgeIndices : List Nat := List.range 15

private def disjointMasks : List Nat := [513,1025,2049,4097,8193,16385,66,130,258,4098,8194,16386,36,132,260,1028,2052,16388,40,72,264,520,2056,8200,48,80,144,528,1040,4112,4128,8224,16416,1088,2112,16448,640,2176,8320,768,1280,4352,16896,9216,6144]

private def includeMask (x y : Nat) : Bool := (x &&& y) == y

private def edgeCount (x : Nat) : Nat :=
  edgeIndices.countP (fun i => x.testBit i)

private def disjointEdgeCount (x : Nat) : Nat :=
  disjointMasks.countP (includeMask x)

private def certificate (x : Nat) : Bool :=
  decide (2 * disjointEdgeCount x < 3 * edgeCount x) ||
    (parityMasks.contains x || pathMasks.any (includeMask x))

private def certBlock (hi : ℕ) : Bool :=
  (List.range 256).all fun lo => certificate (hi*256+lo)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Exhaustive block check for the integer slack inequality of Appendix A.2. -/
private theorem certBlocks : ∀ hi : Fin 128, certBlock hi.val = true := by decide +native

private theorem certificate_of_bound (x : Nat) (hx : x < 32768) :
    2 * disjointEdgeCount x < 3 * edgeCount x ∨
      x ∈ parityMasks ∨ ∃ p ∈ pathMasks, includeMask x p = true := by
  have hi : x/256 < 128 := by omega
  have h := certBlocks ⟨x/256,hi⟩
  have hx' : certificate (x / 256 * 256 + x % 256) = true :=
    (List.all_eq_true.mp h) (x%256) (List.mem_range.mpr (by omega))
  rw [show x / 256 * 256 + x % 256 = x by omega] at hx'
  simpa [certificate] using hx'


/-- The 45 unordered disjoint pairs of two-sets on six vertices. -/
private def disjointPairs : Finset (Fin 15 × Fin 15) :=
  univ.filter (fun p => p.1 < p.2 ∧ Disjoint (pair p.1) (pair p.2))

private def pairCode (p : Fin 15 × Fin 15) : ℕ :=
  (2^p.1.val) ||| (2^p.2.val)

private theorem disjointPairs_card : disjointPairs.card = 45 := by decide

private theorem disjointMasks_image : disjointMasks.toFinset = disjointPairs.image pairCode := by decide

private theorem pairCode_inj : Set.InjOn pairCode ↑disjointPairs := by
  let P := {a // a ∈ disjointPairs}
  have h : ∀ a b : P, pairCode a.val = pairCode b.val → a.val = b.val := by decide +native
  exact fun a ha b hb eq => h ⟨a,ha⟩ ⟨b,hb⟩ eq

private theorem countP_eq_card_filter {α : Type*} [DecidableEq α]
    (l : List α) (nodup : l.Nodup) (p : α → Bool) :
    l.countP p = (l.toFinset.filter (fun x => p x = true)).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nodup.filter p),
    List.toFinset_filter]

private theorem edgeCount_eq_card (G : Hypergraph (Fin 6)) :
    edgeCount (encode G) = (univ.filter (fun i => coPair i ∈ G)).card := by
  unfold edgeCount
  rw [show edgeIndices = (List.finRange 15).map Fin.val by decide, List.countP_map]
  rw [countP_eq_card_filter _ (List.nodup_finRange _) ,List.toFinset_finRange]
  simp [encode_bit]

private theorem included_pairCode_iff (x : ℕ) (p : Fin 15 × Fin 15) :
    includeMask x (pairCode p) = true ↔ x.testBit p.1.val = true ∧ x.testBit p.2.val = true := by
  unfold includeMask
  rw [beq_iff_eq]
  constructor
  · intro eq
    have h₁ := congrArg (fun t : ℕ => t.testBit p.1.val) eq
    have h₂ := congrArg (fun t : ℕ => t.testBit p.2.val) eq
    exact ⟨by simpa [pairCode,Nat.testBit_or,Nat.testBit_two_pow] using h₁,
      by simpa [pairCode,Nat.testBit_or,Nat.testBit_two_pow] using h₂⟩
  · rintro ⟨h₁,h₂⟩
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i = p.1.val
    · subst i
      simp [pairCode,Nat.testBit_or,Nat.testBit_two_pow,h₁]
    by_cases ht : i = p.2.val
    · subst i
      simp [pairCode,Nat.testBit_or,Nat.testBit_two_pow,h₂]
    simp [pairCode,Nat.testBit_or,Ne.symm h,Ne.symm ht]

private theorem disjointEdgeCount_eq_card (G : Hypergraph (Fin 6)) :
    disjointEdgeCount (encode G) =
      (disjointPairs.filter (fun p => coPair p.1 ∈ G ∧ coPair p.2 ∈ G)).card := by
  unfold disjointEdgeCount
  rw [countP_eq_card_filter _ (by decide), disjointMasks_image]
  have eq : ((disjointPairs.image pairCode).filter
        (fun x => includeMask (encode G) x = true)) =
      (disjointPairs.filter (fun p => coPair p.1 ∈ G ∧ coPair p.2 ∈ G)).image pairCode := by
    ext x
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hb⟩
      exact ⟨p,⟨hp,(included_pairCode_iff _ _).mp hb |>.imp
        (fun h => of_decide_eq_true ((encode_bit G p.1).symm.trans h))
        (fun h => of_decide_eq_true ((encode_bit G p.2).symm.trans h))⟩,rfl⟩
    · rintro ⟨p,⟨hp,h₁,h₂⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,(included_pairCode_iff _ _).mpr ⟨by simp [encode_bit,h₁],
        by simp [encode_bit,h₂]⟩⟩
  rw [eq,card_image_of_injOn (pairCode_inj.mono (filter_subset _ _))]

private def edgePresence (G : Hypergraph (Fin 6)) (i : Fin 15) : ℝ :=
  if coPair i ∈ G then 1 else 0

private def edgeSign (G : Hypergraph (Fin 6)) (i : Fin 15) : ℝ :=
  1 - 2*edgePresence G i

private def edgeSum (G : Hypergraph (Fin 6)) : ℝ := ∑ i, edgePresence G i

private def pairSum (G : Hypergraph (Fin 6)) : ℝ :=
  ∑ p ∈ disjointPairs, edgeSign G p.1 * edgeSign G p.2

private theorem edgeCount_eq_edgeSum (G : Hypergraph (Fin 6)) :
    (edgeCount (encode G) : ℝ) = edgeSum G := by
  rw [edgeCount_eq_card]
  simp [edgeSum,edgePresence]

private theorem disjointEdgeCount_eq_sum (G : Hypergraph (Fin 6)) :
    (disjointEdgeCount (encode G) : ℝ) =
      ∑ p ∈ disjointPairs, edgePresence G p.1 * edgePresence G p.2 := by
  rw [disjointEdgeCount_eq_card]
  trans ∑ p ∈ disjointPairs, if coPair p.1 ∈ G ∧ coPair p.2 ∈ G then (1 : ℝ) else 0
  · rw [← sum_filter]
    simp
  apply sum_congr rfl
  intro p _
  by_cases h₁ : coPair p.1 ∈ G <;> by_cases h₂ : coPair p.2 ∈ G <;>
    simp [edgePresence,h₁,h₂]

private theorem pair_appearances (i : Fin 15) :
    (disjointPairs.filter (fun p => p.1 = i)).card +
      (disjointPairs.filter (fun p => p.2 = i)).card = 6 := by
  fin_cases i <;> decide

private theorem sum_pair_appearances (x : Fin 15 → ℝ) :
    (∑ p ∈ disjointPairs, (x p.1 + x p.2)) = 6 * (∑ i, x i) := by
  rw [sum_add_distrib,← sum_fiberwise' disjointPairs Prod.fst x,
    ← sum_fiberwise' disjointPairs Prod.snd x,← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← add_mul,← Nat.cast_add,pair_appearances]
  norm_num

private theorem local_score (G : Hypergraph (Fin 6)) :
    45/2 - 3*edgeSum G - pairSum G/2 =
      3 * (edgeCount (encode G) : ℝ) - 2 * (disjointEdgeCount (encode G) : ℝ) := by
  have eq : pairSum G =
      45 - 12*edgeSum G + 4*(disjointEdgeCount (encode G) : ℝ) := by
    calc
      _ = ∑ p ∈ disjointPairs, (1 - 2*(edgePresence G p.1 + edgePresence G p.2) +
          4*(edgePresence G p.1 * edgePresence G p.2)) := by
        apply sum_congr rfl
        intro p _
        unfold edgeSign
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_pair_appearances,
          ← disjointEdgeCount_eq_sum,sum_const,disjointPairs_card,nsmul_eq_mul,edgeSum]
        ring
  rw [eq, edgeCount_eq_edgeSum]
  ring

private theorem parity_slack (i : Fin 32) :
    2 * disjointEdgeCount (parityMasks.getD i 0) = 3 * edgeCount (parityMasks.getD i 0) := by
  fin_cases i <;> decide

open Classical in
private theorem nonexceptional_score (G : Hypergraph (Fin 6)) (free : Free (tightCycleMinus 6 0) G) :
    (if HasParityOn (edgeIndicator G) (univ : Finset (Fin 6)) then (0 : ℝ) else 1) ≤
      45/2 - 3*edgeSum G - pairSum G/2 := by
  classical
  rw [local_score]
  rcases certificate_of_bound (encode G) (encode_bound G) with h | h | ⟨p,hp,h⟩
  · have h' : 2 * disjointEdgeCount (encode G) + 1 ≤ 3 * edgeCount (encode G) := by omega
    have hr : 2 * (disjointEdgeCount (encode G) : ℝ) + 1 ≤ 3 * (edgeCount (encode G) : ℝ) := by
      exact_mod_cast h'
    split_ifs <;> linarith
  · rw [if_pos (hasParity_of_parityMask G h)]
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
    let j : Fin 32 := ⟨i.val,i.isLt⟩
    have eq : parityMasks.getD j 0 = encode G := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
      exact hi
    have hn := parity_slack j
    rw [eq] at hn
    have hr : (2 : ℝ) * disjointEdgeCount (encode G) = 3 * edgeCount (encode G) := by exact_mod_cast hn
    linarith
  · exact (free (copy_of_pathMask G p hp (beq_iff_eq.mp h))).elim

private theorem score_lower (G : Hypergraph (Fin 6)) :
    -(90 : ℝ) ≤ 45/2 - 3*edgeSum G - pairSum G/2 := by
  rw [local_score, disjointEdgeCount_eq_card]
  have bndN := (card_filter_le (s := disjointPairs)
    (p := fun p => coPair p.1 ∈ G ∧ coPair p.2 ∈ G)).trans_eq disjointPairs_card
  have hr : (((disjointPairs.filter (fun p => coPair p.1 ∈ G ∧ coPair p.2 ∈ G)).card : ℕ) : ℝ) ≤ 45 := by
    exact_mod_cast bndN
  have h := Nat.cast_nonneg (α := ℝ) (edgeCount (encode G))
  linarith


section
variable {V : Type*} [Fintype V]

private def splitTriples (α V : Type*) :
    ((α ⊕ (α ⊕ α)) → V) ≃ ((α → V) × ((α → V) × (α → V))) :=
  (Equiv.sumArrowEquivProdArrow α (α ⊕ α) V).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow α α V))

private theorem nonneg_sum_pair_products {A B : Type*} [Fintype A] [Fintype B]
    (η : A → B → ℝ) :
    0 ≤ ∑ x : A × (B × B), η x.1 x.2.1 * η x.1 x.2.2 := by
  rw [Fintype.sum_prod_type]
  apply sum_nonneg
  intro a _
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact mul_self_nonneg _

/-- The product of signs from two pair extensions has nonnegative sum
over all ordered assignments, with coordinate collisions allowed. -/
theorem nonneg_signed_extension_sum
    (split : (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ≃ Fin 6)
    (η : (Fin 2 → V) → (Fin 2 → V) → ℝ) :
    0 ≤ ∑ f : Fin 6 → V,
      η (fun r => f (split (.inl r))) (fun p => f (split (.inr (.inl p)))) *
        η (fun r => f (split (.inl r))) (fun q => f (split (.inr (.inr q)))) := by
  let e := (Equiv.piCongrLeft' (fun _ : Fin 6 => V) split.symm).trans (splitTriples (Fin 2) V)
  have eq : (∑ f : Fin 6 → V,
      η (fun r => f (split (.inl r))) (fun p => f (split (.inr (.inl p)))) *
        η (fun r => f (split (.inl r))) (fun q => f (split (.inr (.inr q))))) =
      (∑ x : ((Fin 2 → V) × ((Fin 2 → V) × (Fin 2 → V))),
        η x.1 x.2.1 * η x.1 x.2.2) := by
    refine Fintype.sum_equiv e _ _ fun f => ?_
    rfl
  rw [eq]
  exact nonneg_sum_pair_products η

end

/-- Discarding noninjective tuples changes a six-tuple sum by at most
36 times the uniform bound on the summand times (n^5). -/
theorem sum_injective_le_sum_all_add_collisions {n : ℕ} (A : (Fin 6 → Fin n) → ℝ)
    (D : ℝ) (nonneg : 0 ≤ D) (lower : ∀ x, -D ≤ A x) :
    ∑ x ∈ (univ.filter fun f : Fin 6 → Fin n => Function.Injective f), A x ≤
      (∑ x, A x) + (36 : ℝ) * D * (n : ℝ)^5 := by
  classical
  let S := (univ : Finset (Fin 6 → Fin n)).filter (fun f => Function.Injective f)
  let T := (univ : Finset (Fin 6 → Fin n)).filter (fun f => ¬ Function.Injective f)
  have union : S ∪ T = univ := by
    ext x
    simp [S,T,em]
  have disj : Disjoint S T := by
    exact disjoint_left.mpr (by
      intro x h₁ h₂
      exact (mem_filter.mp h₂).2 (mem_filter.mp h₁).2)
  have split : (∑ x, A x) = (∑ x ∈ S, A x) + (∑ x ∈ T, A x) := by
    rw [← sum_union disj,union]
  have smallN : T.card ≤ 36 * n^5 := card_not_injective_le 6 n
  have small : (T.card : ℝ) ≤ 36 * (n : ℝ)^5 := by exact_mod_cast smallN
  have bnd : -(36 * D * (n : ℝ)^5) ≤ ∑ x ∈ T, A x := by
    calc
      _ ≤ (T.card : ℝ) * (-D) := by
        have h := mul_le_mul_of_nonneg_right small nonneg
        nlinarith
      _ = ∑ _x ∈ T, -D := by simp
      _ ≤ _ := sum_le_sum (fun x _ => lower x)
  change (∑ x ∈ S, A x) ≤ _
  rw [split]
  linarith


/-- Averaging an integer-slack certificate. The exceptional tuples may carry
a negative score. Only the sign-product sum and the aggregate edge count
are required to pass from the local bounds to the estimate. -/
theorem card_bad_tuples_le {n : ℕ} (bad exceptional : Finset (Fin 6 → Fin n))
    (subset_injective : ∀ f ∈ bad, Function.Injective f)
    (m ξ : (Fin 6 → Fin n) → ℝ)
    (signSum : 0 ≤ ∑ f, ξ f)
    (D : ℝ) (hD : 0 ≤ D)
    (scoreLower : ∀ f, -D ≤ 45/2 - 3*m f - ξ f/2)
    (certificate : ∀ f, Function.Injective f →
      (if f ∈ bad then (1 : ℝ) else 0) ≤
        45/2 - 3*m f - ξ f/2 + (if f ∈ exceptional then D+1 else 0)) :
    (bad.card : ℝ) ≤
      (45/2 : ℝ)*(n : ℝ)^6 - 3*(∑ f, m f) +
          36*D*(n : ℝ)^5 + (D+1)*(exceptional.card : ℝ) := by
  classical
  let I := (univ : Finset (Fin 6 → Fin n)).filter (fun f => Function.Injective f)
  let A (f : Fin 6 → Fin n) := 45/2 - 3*m f - ξ f/2
  let B (f : Fin 6 → Fin n) := if f ∈ exceptional then D+1 else 0
  have b_sub : bad ⊆ I := fun f hf => mem_filter.mpr ⟨mem_univ _,subset_injective f hf⟩
  have filter_bad : I.filter (fun f => f ∈ bad) = bad := by
    ext f
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨b_sub h,h⟩⟩
  have sumBad : (bad.card : ℝ) = ∑ f ∈ I, if f ∈ bad then 1 else 0 := by
    rw [← sum_filter,filter_bad]
    simp
  have point := sum_le_sum (s := I) (fun f hf => certificate f (mem_filter.mp hf).2)
  change (∑ f ∈ I, if f ∈ bad then (1 : ℝ) else 0) ≤ ∑ f ∈ I, (A f + B f) at point
  rw [← sumBad,sum_add_distrib] at point
  have sumA : (∑ f ∈ I, A f) ≤ (∑ f, A f) + 36*D*(n : ℝ)^5 :=
    sum_injective_le_sum_all_add_collisions A D hD scoreLower
  have sumB : (∑ f ∈ I, B f) ≤ (D+1)*(exceptional.card : ℝ) := by
    calc
      _ ≤ ∑ f, B f := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro f _ _
        by_cases h : f ∈ exceptional <;> simp [B,h] <;> linarith)
      _ = _ := by
        rw [show (∑ f, B f) = ∑ f ∈ exceptional, (D+1) by
          simp only [B,← sum_filter,filter_mem_eq_inter,univ_inter]]
        simp [mul_comm] <;> ring
  have allA : (∑ f, A f) ≤ (45/2 : ℝ)*(n : ℝ)^6 - 3*(∑ f, m f) := by
    unfold A
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← Finset.sum_div univ ξ 2,sum_const,card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    rw [mul_comm ((n : ℝ)^6)]
    linarith only [signSum]
  linarith


/-- Restricting a six-tuple to four prescribed slots. Each fixed four-set
has (4!) arrangements, and the two free coordinates have (n^2) choices. -/
theorem card_tuples_with_fixed_image {n : ℕ}
    (S : Finset (Fin 6)) (hS : S.card = 4) (e : Finset (Fin n)) (he : e.card = 4) :
    ((univ : Finset (Fin 6 → Fin n)).filter (fun f => S.image f = e)).card = 24*n^2 := by
  classical
  let A := (univ : Finset (Fin 6 → Fin n)).filter (fun f => S.image f = e)
  let pack (f : ↑A) (v : ↑S) : ↑e := by
    refine ⟨f.val v,?_⟩
    rw [← (mem_filter.mp f.property).2]
    exact mem_image.mpr ⟨v.val,v.property,rfl⟩
  have packSurj (f : ↑A) : Function.Surjective (pack f) := by
    intro y
    have hy : y.val ∈ S.image f.val := by
      rw [(mem_filter.mp f.property).2]
      exact y.property
    obtain ⟨v,hv,hy⟩ := mem_image.mp hy
    exact ⟨⟨v,hv⟩,Subtype.ext hy⟩
  have packInj (f : ↑A) : Function.Injective (pack f) :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simpa using hS.trans he.symm))).mpr
      (packSurj f)
  let encode (f : ↑A) : (↑S ≃ ↑e) × (↑Sᶜ → Fin n) :=
    (Equiv.ofBijective (pack f) ⟨packInj f,packSurj f⟩, fun v => f.val v)
  have hinj : Function.Injective encode := by
    intro f g eq
    apply Subtype.ext
    funext u
    by_cases hu : u ∈ S
    · exact congrArg (fun x : (↑S ≃ ↑e) × (↑Sᶜ → Fin n) => (x.1 ⟨u,hu⟩).val) eq
    · exact congrArg (fun x : (↑S ≃ ↑e) × (↑Sᶜ → Fin n) => x.2 ⟨u,mem_compl.mpr hu⟩) eq
  have hsurj : Function.Surjective encode := by
    rintro ⟨q,r⟩
    let f : Fin 6 → Fin n := fun i =>
      if hi : i ∈ S then (q ⟨i,hi⟩).val else r ⟨i,mem_compl.mpr hi⟩
    have hf : f ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      ext x
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        simp [f,hv]
      · intro h
        let v := q.symm ⟨x,h⟩
        exact mem_image.mpr ⟨v.val,v.property, by simp [f,v.property,v]⟩
    use ⟨f,hf⟩
    apply Prod.ext
    · apply Equiv.ext
      intro v
      apply Subtype.ext
      change f v = (q v).val
      simp [f,v.property]
    · funext v
      change f v = _
      simp [f,mem_compl.mp v.property]
  have cardEq := Fintype.card_congr (Equiv.ofBijective encode ⟨hinj,hsurj⟩)
  have H : Fintype.card ↑S = Fintype.card ↑e := by simpa using hS.trans he.symm
  have perm := Fintype.card_equiv (Fintype.equivOfCardEq H)
  have hcompl : Sᶜ.card = 2 := by rw [card_compl,Fintype.card_fin,hS]
  change A.card = _
  simpa [Fintype.card_prod,Fintype.card_fun,perm,Fintype.card_coe,hS,hcompl] using cardEq

/-- Summing whether a fixed four-slot image is in a uniform hypergraph. -/
theorem sum_four_slot_edges {n : ℕ} (H : Hypergraph (Fin n)) (uniform : Uniform 4 H)
    (S : Finset (Fin 6)) (hS : S.card = 4) :
    (∑ f : Fin 6 → Fin n, if S.image f ∈ H then (1 : ℝ) else 0) =
      24*(H.card : ℝ)*(n : ℝ)^2 := by
  classical
  have h : (∑ f : Fin 6 → Fin n, if S.image f ∈ H then (1 : ℝ) else 0) =
      ∑ e ∈ H, ∑ f : Fin 6 → Fin n, if S.image f = e then (1 : ℝ) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    by_cases h : S.image f ∈ H <;> simp [h]
  rw [h]
  have fiber (e : Finset (Fin n)) (he : e ∈ H) :
      (∑ f : Fin 6 → Fin n, if S.image f = e then (1 : ℝ) else 0) = 24*(n : ℝ)^2 := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_tuples_with_fixed_image S hS e (uniform e he)
  rw [sum_congr rfl fiber]
  simp only [sum_const,nsmul_eq_mul]
  ring


private theorem mem_localFourGraph_coPair {n : ℕ}
    (H : Hypergraph (Fin n)) (f : Fin 6 → Fin n) (i : Fin 15) :
    coPair i ∈ localFourGraph H f ↔ (coPair i).image f ∈ H := by
  simp [localFourGraph,mem_completeEdges,coPair_card]

private theorem sum_edgeSum_local {n : ℕ} (H : Hypergraph (Fin n)) (uniform : Uniform 4 H) :
    (∑ f : Fin 6 → Fin n, edgeSum (localFourGraph H f)) = 360 * (H.card : ℝ) * (n : ℝ)^2 := by
  simp only [edgeSum,edgePresence,mem_localFourGraph_coPair]
  rw [sum_comm]
  simp_rw [sum_four_slot_edges H uniform _ (coPair_card _)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private abbrev SlotPairs := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)

private def slotOrder (p : Fin 15 × Fin 15) : List (Fin 6) :=
    ((List.finRange 6).filter fun i => i ∉ pair p.1 ∪ pair p.2) ++
    ((List.finRange 6).filter fun i => i ∈ pair p.2) ++
    ((List.finRange 6).filter fun i => i ∈ pair p.1)

private def slotMap (p : Fin 15 × Fin 15) : SlotPairs → Fin 6
  | .inl j => (slotOrder p).getD j.val 0
  | .inr (.inl j) => (slotOrder p).getD (j.val+2) 0
  | .inr (.inr j) => (slotOrder p).getD (j.val+4) 0

private theorem slot_check :
    ∀ p ∈ disjointPairs,
      (∀ i j : SlotPairs, slotMap p i = slotMap p j → i = j) ∧
      (coPair p.1 = (univ.image (fun r : Fin 2 => slotMap p (.inl r))) ∪
        (univ.image (fun q : Fin 2 => slotMap p (.inr (.inl q))))) ∧
      (coPair p.2 = (univ.image (fun r : Fin 2 => slotMap p (.inl r))) ∪
        (univ.image (fun q : Fin 2 => slotMap p (.inr (.inr q))))) := by
  decide +native

private theorem nonneg_sum_pairSum_local {n : ℕ} (H : Hypergraph (Fin n)) :
    0 ≤ ∑ f : Fin 6 → Fin n, pairSum (localFourGraph H f) := by
  unfold pairSum
  rw [sum_comm]
  apply sum_nonneg
  intro p hp
  obtain ⟨inj,hp₁,hp₂⟩ := slot_check p hp
  let e0 : SlotPairs ≃ Fin 6 :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let split := Equiv.ofBijective (slotMap p) ⟨inj,
    (Finite.injective_iff_surjective_of_equiv e0).mp inj⟩
  let η (r q : Fin 2 → Fin n) : ℝ :=
    1 - 2*(if univ.image r ∪ univ.image q ∈ H then 1 else 0)
  have avg := nonneg_signed_extension_sum split η
  refine avg.trans_eq ?_
  apply sum_congr rfl
  intro f _
  have left : (univ.image fun r : Fin 2 => f (split (.inl r))) ∪
      (univ.image fun r : Fin 2 => f (split (.inr (.inl r)))) = (coPair p.1).image f := by
    rw [hp₁,image_union,image_image,image_image]
    rfl
  have right : (univ.image fun r : Fin 2 => f (split (.inl r))) ∪
      (univ.image fun r : Fin 2 => f (split (.inr (.inr r)))) = (coPair p.2).image f := by
    rw [hp₂,image_union,image_image,image_image]
    rfl
  simp only [η,left,right,edgeSign,edgePresence,mem_localFourGraph_coPair]

/-- The quantitative six-vertex estimate behind CHLZZ Lemma 3.7.
The last term permits exceptional six-sets containing the forbidden page. -/
theorem card_badSixSets_le_certificate {n : ℕ} (H : Hypergraph (Fin n)) (uniform : Uniform 4 H) :
    ((badSixSets H).card : ℝ) ≤
      (45/2 : ℝ)*(n : ℝ)^6 - 1080*(H.card : ℝ)*(n : ℝ)^2 +
        3240*(n : ℝ)^5 + (91 * (6 : ℝ)^6) * (copyCount (tightCycleMinus 6 0) H : ℝ) := by
  classical
  let m (f : Fin 6 → Fin n) := edgeSum (localFourGraph H f)
  let ξ (f : Fin 6 → Fin n) := pairSum (localFourGraph H f)
  have h_inj (f : Fin 6 → Fin n) (hf : f ∈ orderedBadSix H) : Function.Injective f :=
    (mem_filter.mp hf).2.1
  have use_cert (f : Fin 6 → Fin n) (inj : Function.Injective f) :
      (if f ∈ orderedBadSix H then (1 : ℝ) else 0) ≤
        45/2 - 3*m f - ξ f/2 + (if f ∈ orderedSixPages H then (90 : ℝ)+1 else 0) := by
    have hb : f ∈ orderedBadSix H ↔
        ¬HasParityOn (edgeIndicator (localFourGraph H f)) univ := by
      simp [orderedBadSix,inj]
    have he : f ∈ orderedSixPages H ↔ ¬Free (tightCycleMinus 6 0) (localFourGraph H f) := by
      simp [orderedSixPages,inj]
    by_cases free : Free (tightCycleMinus 6 0) (localFourGraph H f)
    · have h := nonexceptional_score (localFourGraph H f) free
      by_cases parity : HasParityOn (edgeIndicator (localFourGraph H f)) univ
      · simpa [m,ξ,hb,he,free,parity] using h
      · simpa [m,ξ,hb,he,free,parity] using h
    · rw [if_pos (he.mpr free)]
      have lo := score_lower (localFourGraph H f)
      change -(90 : ℝ) ≤ 45/2 - 3*m f - ξ f/2 at lo
      split_ifs <;> linarith
  have E := card_bad_tuples_le (orderedBadSix H) (orderedSixPages H) h_inj m ξ
    (nonneg_sum_pairSum_local H) 90 (by norm_num) (fun f => score_lower (localFourGraph H f)) use_cert
  change ((orderedBadSix H).card : ℝ) ≤
    45/2*(n : ℝ)^6 - 3*(∑ f, edgeSum (localFourGraph H f)) +
      36*90*(n : ℝ)^5 + (90+1)*((orderedSixPages H).card : ℝ) at E
  rw [sum_edgeSum_local H uniform] at E
  have hbad : ((badSixSets H).card : ℝ) ≤ ((orderedBadSix H).card : ℝ) := by
    exact_mod_cast card_badSixSets_le_ordered H
  have hcopies : ((orderedSixPages H).card : ℝ) ≤
      (6 : ℝ)^6*(copyCount (tightCycleMinus 6 0) H : ℝ) := by
    exact_mod_cast card_orderedSixPages_le H
  linarith

end AntiRamsey.C6Certificate



