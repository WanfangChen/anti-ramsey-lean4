import AntiRamsey.ExternalStatements

/-! The six-vertex certificate used in the local extension step. -/

namespace AntiRamsey

open Finset

private def positionLabel (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 3
  | _ => 1

/-- In the six-cycle certificate, 0 denotes the new vertex v.
The five old labels are 1, 2, 3, 4, 5. -/
def localExtensionSixOrder : Fin 6 ↪ Fin 6 :=
  ⟨positionLabel, by decide⟩

/-- Relabel the link pattern's vertices by the manuscript labels 1 through 5. -/
def localExtensionSixLabels : Fin 5 ↪ Fin 6 where
  toFun i := ⟨i.val + 1, by have h := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have eq : i.val + 1 = j.val + 1 := congrArg Fin.val h
    omega

/-- Delete the first window from the cycle in the prescribed order. -/
def localExtensionSixPage : Hypergraph (Fin 6) :=
  cyclePage localExtensionSixOrder 0

theorem localExtensionSix_omitted :
    cycleEdge localExtensionSixOrder 0 = {0, 2, 4, 5} := by decide

set_option maxRecDepth 12000 in
/-- Exactly the three prescribed link triples give the remaining edges through v. -/
theorem localExtensionSix_prescribed :
    (localExtensionSixPage.filter fun e => (0 : Fin 6) ∈ e) =
      (copyEdges localExtensionSixLabels linkPatternEdges).image (insert (0 : Fin 6)) := by
  decide

set_option maxRecDepth 12000 in
/-- Each of the four link patterns has all old edges in its odd-bipartite template. -/
theorem localExtensionSix_old : ∀ p : Fin 4,
    (localExtensionSixPage.filter fun e => (0 : Fin 6) ∉ e) ⊆
      oddTemplate ((linkPatternBlue p).map localExtensionSixLabels) := by
  decide

end AntiRamsey
