/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Fiber-Sharing Incidence Graphs of Binary Relations

This module defines the fiber-sharing (co-incidence) simple graph `SimpleGraph.incidenceGraph R`
attached to a binary relation `R : Comp → Pre → Prop`, joining distinct vertices `c₁ ≠ c₂`
whenever there exists `y : Pre` with `R c₁ y ∧ R c₂ y`. Under uniqueness (`∀ c, ∃! y, R c y`),
`incidenceGraph R` is a disjoint union of cliques indexed by the occupied fibers of `R`: two
vertices are reachable (equivalently, lie in the same connected component) if and only if they
share a `Pre`-witness. Under both uniqueness and surjectivity (`∀ y, ∃ c, R c y`), the connected
components stand in canonical bijection with `Pre`, and `incidenceGraph R` is connected if and only
if `Pre` is nonempty and subsingleton. All definitions and theorems are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.SimpleGraph.incidenceGraph`: the fiber-sharing simple graph on `Comp` induced by
  `R : Comp → Pre → Prop`.
* `PaperLib.SimpleGraph.incidenceGraphConnectedComponentEquiv`: canonical equivalence
  `(incidenceGraph R).ConnectedComponent ≃ Pre` under uniqueness and surjectivity of `R`.

## Main results

* `PaperLib.SimpleGraph.incidenceGraph_adj`: adjacency criterion in `incidenceGraph R`.
* `PaperLib.SimpleGraph.incidenceGraph_reachable_iff`,
  `PaperLib.SimpleGraph.incidenceGraph_connectedComponentMk_eq_iff`: reachability and connected
  component equality under uniqueness `∀ c, ∃! y, R c y` (disjoint union of cliques on the
  occupied fibers of `R`).
* `PaperLib.SimpleGraph.incidenceGraphConnectedComponentEquiv_mk_eq_iff`,
  `PaperLib.SimpleGraph.incidenceGraphConnectedComponentEquiv_symm_eq_mk_iff`: forward and inverse
  characterizations of `incidenceGraphConnectedComponentEquiv`.
* `PaperLib.SimpleGraph.connected_incidenceGraph_iff`,
  `PaperLib.SimpleGraph.subsingleton_of_connected_incidenceGraph`,
  `PaperLib.SimpleGraph.natCard_eq_one_of_connected_incidenceGraph`,
  `PaperLib.SimpleGraph.fintypeCard_eq_one_of_connected_incidenceGraph`: connectedness criterion and
  single-target cardinality corollaries.

## References

* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.

## Tags

simple graph, incidence graph, binary relation, connected components, disjoint cliques
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section IncidenceGraph

variable {Comp Pre : Type*} (R : Comp → Pre → Prop)

/-- Fiber-sharing (co-incidence) simple graph attached to a binary relation `R : Comp → Pre → Prop`:
two vertices `c₁, c₂ : Comp` are adjacent if and only if `c₁ ≠ c₂` and there exists `y : Pre`
with `R c₁ y ∧ R c₂ y`. -/
@[expose]
def incidenceGraph : SimpleGraph Comp where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ y, R c₁ y ∧ R c₂ y
  symm := ⟨fun _ _ ⟨hne, y, h₁, h₂⟩ ↦ ⟨hne.symm, y, h₂, h₁⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency criterion for `PaperLib.SimpleGraph.incidenceGraph R`: distinct vertices `c₁ ≠ c₂`
are adjacent if and only if they share a related element `y : Pre`. -/
theorem incidenceGraph_adj (c₁ c₂ : Comp) :
    (incidenceGraph R).Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ y, R c₁ y ∧ R c₂ y := Iff.rfl

/-- Under `∀ c, ∃! y, R c y`, `incidenceGraph R` is a disjoint union of cliques indexed by the
occupied fibers of `R`: two vertices `c₁` and `c₂` are reachable if and only if there exists
`y : Pre` with `R c₁ y ∧ R c₂ y`. -/
theorem incidenceGraph_reachable_iff (huniq : ∀ c, ∃! y, R c y) (c₁ c₂ : Comp) :
    (incidenceGraph R).Reachable c₁ c₂ ↔ ∃ y, R c₁ y ∧ R c₂ y := by
  refine ⟨fun h ↦ ?_, fun ⟨y, h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨p⟩ := h
    induction p with
    | nil =>
      obtain ⟨y, hy, _⟩ := huniq _
      exact ⟨y, hy, hy⟩
    | cons hadj _ ih =>
      obtain ⟨_, y₁, hc₁, hc'₁⟩ := hadj
      obtain ⟨y₂, hc'₂, hc₂⟩ := ih
      exact ⟨y₁, hc₁, (huniq _).unique hc'₁ hc'₂ ▸ hc₂⟩
  · by_cases heq : c₁ = c₂
    · subst heq
      exact Reachable.refl c₁
    · exact Adj.reachable ⟨heq, y, h₁, h₂⟩

/-- Under `∀ c, ∃! y, R c y`, two vertices `c₁` and `c₂` lie in the same connected component of
`incidenceGraph R` (equivalently, the same clique fiber) if and only if there exists `y : Pre` with
`R c₁ y ∧ R c₂ y`. -/
theorem incidenceGraph_connectedComponentMk_eq_iff (huniq : ∀ c, ∃! y, R c y) (c₁ c₂ : Comp) :
    (incidenceGraph R).connectedComponentMk c₁ = (incidenceGraph R).connectedComponentMk c₂ ↔
      ∃ y, R c₁ y ∧ R c₂ y :=
  ConnectedComponent.eq.trans (incidenceGraph_reachable_iff R huniq c₁ c₂)

section BijectionAndConnectivity

variable (huniq : ∀ c, ∃! y, R c y) (hsurj : ∀ y, ∃ c, R c y)

/-- Canonical bijection between the connected components of `incidenceGraph R` and `Pre` when
every `c : Comp` relates to a unique `y : Pre` and every `y : Pre` is related to some `c : Comp`.
-/
noncomputable def incidenceGraphConnectedComponentEquiv :
    (incidenceGraph R).ConnectedComponent ≃ Pre where
  toFun := Quot.lift (fun c ↦ Classical.choose (huniq c)) fun c₁ c₂ hreach ↦ by
    obtain ⟨y, h₁, h₂⟩ := (incidenceGraph_reachable_iff R huniq c₁ c₂).mp hreach
    exact ((huniq c₁).unique (Classical.choose_spec (huniq c₁)).1 h₁).trans
      ((huniq c₂).unique (Classical.choose_spec (huniq c₂)).1 h₂).symm
  invFun y := (incidenceGraph R).connectedComponentMk (Classical.choose (hsurj y))
  left_inv q := ConnectedComponent.ind (fun c ↦ by
    change (incidenceGraph R).connectedComponentMk
      (Classical.choose (hsurj (Classical.choose (huniq c)))) =
      (incidenceGraph R).connectedComponentMk c
    rw [incidenceGraph_connectedComponentMk_eq_iff R huniq]
    exact ⟨Classical.choose (huniq c), Classical.choose_spec (hsurj _),
      (Classical.choose_spec (huniq c)).1⟩) q
  right_inv y :=
    (huniq _).unique (Classical.choose_spec (huniq _)).1 (Classical.choose_spec (hsurj y))

/-- Forward characterization of `incidenceGraphConnectedComponentEquiv` on the connected component
of `c : Comp`. -/
@[simp]
theorem incidenceGraphConnectedComponentEquiv_mk_eq_iff (c : Comp) (y : Pre) :
    incidenceGraphConnectedComponentEquiv R huniq hsurj
        ((incidenceGraph R).connectedComponentMk c) = y ↔ R c y :=
  ⟨fun h ↦ h ▸ (Classical.choose_spec (huniq c)).1,
    fun h ↦ (huniq c).unique (Classical.choose_spec (huniq c)).1 h⟩

/-- Inverse characterization of `incidenceGraphConnectedComponentEquiv` at `y : Pre`. -/
@[simp]
theorem incidenceGraphConnectedComponentEquiv_symm_eq_mk_iff (y : Pre) (c : Comp) :
    (incidenceGraphConnectedComponentEquiv R huniq hsurj).symm y =
        (incidenceGraph R).connectedComponentMk c ↔ R c y := by
  rw [Equiv.symm_apply_eq, eq_comm, incidenceGraphConnectedComponentEquiv_mk_eq_iff]

include huniq hsurj

/-- Under uniqueness and surjectivity of `R`, `incidenceGraph R` is connected if and only if
`Pre` is nonempty and a subsingleton. -/
theorem connected_incidenceGraph_iff :
    (incidenceGraph R).Connected ↔ Nonempty Pre ∧ Subsingleton Pre := by
  refine ⟨fun hconn ↦ ?_, fun ⟨⟨y₀⟩, _⟩ ↦ ?_⟩
  · refine ⟨let ⟨c⟩ := hconn.nonempty; ⟨Classical.choose (huniq c)⟩, ⟨fun y₁ y₂ ↦ ?_⟩⟩
    obtain ⟨c₁, hc₁⟩ := hsurj y₁
    obtain ⟨c₂, hc₂⟩ := hsurj y₂
    obtain ⟨y, hy₁, hy₂⟩ := (incidenceGraph_reachable_iff R huniq c₁ c₂).mp (hconn c₁ c₂)
    exact ((huniq c₁).unique hc₁ hy₁).trans ((huniq c₂).unique hc₂ hy₂).symm
  · obtain ⟨c₀, _⟩ := hsurj y₀
    have : Nonempty Comp := ⟨c₀⟩
    refine _root_.SimpleGraph.Connected.mk fun c₁ c₂ ↦
      (incidenceGraph_reachable_iff R huniq c₁ c₂).mpr ?_
    obtain ⟨y₁, hy₁, _⟩ := huniq c₁
    obtain ⟨y₂, hy₂, _⟩ := huniq c₂
    exact ⟨y₁, hy₁, Subsingleton.elim y₂ y₁ ▸ hy₂⟩

/-- If `incidenceGraph R` is connected under uniqueness and surjectivity of `R`, then `Pre` is a
`Subsingleton`. -/
theorem subsingleton_of_connected_incidenceGraph (hconn : (incidenceGraph R).Connected) :
    Subsingleton Pre :=
  ((connected_incidenceGraph_iff R huniq hsurj).mp hconn).2

/-- If `incidenceGraph R` is connected under uniqueness and surjectivity of `R`, then
`Nat.card Pre = 1`. -/
theorem natCard_eq_one_of_connected_incidenceGraph (hconn : (incidenceGraph R).Connected) :
    Nat.card Pre = 1 := by
  obtain ⟨⟨y₀⟩, _⟩ := (connected_incidenceGraph_iff R huniq hsurj).mp hconn
  have : Unique Pre := ⟨⟨y₀⟩, fun y ↦ Subsingleton.elim y y₀⟩
  exact Nat.card_unique

/-- If `incidenceGraph R` is connected under uniqueness and surjectivity of `R` on finite `Pre`,
then `Fintype.card Pre = 1`. -/
theorem fintypeCard_eq_one_of_connected_incidenceGraph [Fintype Pre]
    (hconn : (incidenceGraph R).Connected) : Fintype.card Pre = 1 :=
  (Nat.card_eq_fintype_card (α := Pre)).symm.trans
    (natCard_eq_one_of_connected_incidenceGraph R huniq hsurj hconn)

end BijectionAndConnectivity

section Witnesses

private theorem connected_incidenceGraph_finOne :
    (incidenceGraph (fun (_ : Fin 2) (_ : Fin 1) ↦ True)).Connected ∧ Fintype.card (Fin 1) = 1 :=
  ⟨(connected_incidenceGraph_iff _ (fun _ ↦ ⟨0, trivial, fun y _ ↦ Subsingleton.elim y 0⟩)
    fun _ ↦ ⟨0, trivial⟩).mpr ⟨⟨0⟩, inferInstance⟩, by simp⟩

private theorem not_connected_incidenceGraph_finTwo :
    ¬ (incidenceGraph (fun (c y : Fin 2) ↦ c = y)).Connected ∧ Fintype.card (Fin 2) = 2 := by
  refine ⟨fun hconn ↦ ?_, by simp⟩
  have h := fintypeCard_eq_one_of_connected_incidenceGraph (fun c y : Fin 2 ↦ c = y)
    (fun c ↦ ⟨c, rfl, fun _ h ↦ h.symm⟩) (fun y ↦ ⟨y, rfl⟩) hconn
  simp at h

example : (incidenceGraph (fun (_ : Fin 2) (_ : Fin 1) ↦ True)).Connected :=
  connected_incidenceGraph_finOne.1

example : ¬ (incidenceGraph (fun (c y : Fin 2) ↦ c = y)).Connected :=
  not_connected_incidenceGraph_finTwo.1

end Witnesses

end IncidenceGraph

end PaperLib.SimpleGraph
