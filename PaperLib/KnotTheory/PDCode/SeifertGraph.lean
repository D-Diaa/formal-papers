module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.KnotTheory.PDCode.Oriented.DisjointUnion
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Seifert
public import TauCeti.KnotTheory.PDCode.RotateCrossing
public import TauCeti.KnotTheory.PDCode.Trefoil

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Transport

/-!
# Seifert Graphs and Signed Smoothings of Oriented PD-Codes

This module defines the Seifert graph $\Gamma(D)$ and its positive and negative subgraphs
$\Gamma_+(D)$ and $\Gamma_-(D)$ for any oriented planar diagram code `D : TauCeti.OrientedPDCode n`,
with connected-component counts $O(D)$, $O_+(D)$, and $O_-(D)$ (used in Lewark's slice–Bennequin
inequality and signed-smoothing bounds). Vertices are `D.SeifertCircle`; each crossing `i : Fin n`
joins the circles at opposite slots `0` and `2`, which coincide as an unordered pair with slots `1`
and `3` (`seifertCircle_crossing_pair_eq`).

## Main declarations

* `SimpleGraph.connectedComponentEquivOfLabels`, `natCard_connectedComponent_eq_of_labels`,
  `connectedComponentBotEquiv`, `connectedComponentSumEquiv`, `natCard_connectedComponent_sum`.
* `TauCeti.OrientedPDCode.seifertCircleCount`, `seifertCircle_crossing_pair_eq`,
  `seifertCircle_crossing_pair_eq_of_slot`.
* `TauCeti.OrientedPDCode.seifertGraph`, `posSeifertGraph`, `negSeifertGraph`,
  `posSeifertGraph_sup_negSeifertGraph`.
* `TauCeti.OrientedPDCode.seifertComponentCount`, `posSeifertComponentCount`,
  `negSeifertComponentCount`, bounds, sign-homogeneous evaluations, and labelling helpers.
* Graph isomorphisms and component-count laws for `mirror`, `reverse`, `relabel`,
  `rotateCrossing`, and `disjointUnion`.
* Benchmarks on `empty`, `unknot`, `positiveKink`, `rightHandedTrefoilPDCode`, mirrors, and
  `positiveKink.disjointUnion positiveKink.mirror`.
-/

public section

namespace SimpleGraph

variable {V W ι : Type*}

private theorem eq_of_walk_of_adj {G : SimpleGraph V} {f : V → ι}
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v) {u v : V} (p : G.Walk u v) : f u = f v := by
  induction p with | nil => rfl | cons h _ ih => exact (hadj h).trans ih

section Labels
variable (G : SimpleGraph V) (f : V → ι) (hsurj : Function.Surjective f)
  (hadj : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v) (hreach : ∀ ⦃u v : V⦄, f u = f v → G.Reachable u v)

/-- A surjective vertex labelling `f : V → ι` constant along edges of `G` with pairwise reachable
fibers induces a bijection `G.ConnectedComponent ≃ ι`. -/
noncomputable def connectedComponentEquivOfLabels : G.ConnectedComponent ≃ ι :=
  Equiv.ofBijective (ConnectedComponent.lift f fun _ _ p _ ↦ eq_of_walk_of_adj hadj p)
    ⟨fun c₁ c₂ h ↦ by
        induction c₁ using ConnectedComponent.ind with | _ u =>
        induction c₂ using ConnectedComponent.ind with | _ v =>
        exact ConnectedComponent.sound (hreach h),
      fun y ↦ let ⟨v, hv⟩ := hsurj y; ⟨G.connectedComponentMk v, hv⟩⟩

@[simp] theorem connectedComponentEquivOfLabels_mk (v : V) :
    G.connectedComponentEquivOfLabels f hsurj hadj hreach (G.connectedComponentMk v) = f v := (rfl)
end Labels

/-- A surjective vertex labelling constant on edges with connected fibers computes
`Nat.card G.ConnectedComponent = Nat.card ι`. -/
theorem natCard_connectedComponent_eq_of_labels (G : SimpleGraph V) (f : V → ι)
    (hsurj : Function.Surjective f) (hadj : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v)
    (hreach : ∀ ⦃u v : V⦄, f u = f v → G.Reachable u v) :
    Nat.card G.ConnectedComponent = Nat.card ι :=
  Nat.card_congr (G.connectedComponentEquivOfLabels f hsurj hadj hreach)

/-- The connected components of the edgeless graph `⊥` on `V` are canonically equivalent to `V`. -/
noncomputable def connectedComponentBotEquiv (V : Type*) :
    (⊥ : SimpleGraph V).ConnectedComponent ≃ V :=
  (⊥ : SimpleGraph V).connectedComponentEquivOfLabels id Function.surjective_id
    (fun _ _ h ↦ False.elim h) (fun _ _ h ↦ by change _ = _ at h; subst h; rfl)

@[simp] theorem connectedComponentBotEquiv_mk (v : V) :
    connectedComponentBotEquiv V ((⊥ : SimpleGraph V).connectedComponentMk v) = v := (rfl)

@[simp] theorem natCard_connectedComponent_bot (V : Type*) :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V :=
  Nat.card_congr (connectedComponentBotEquiv V)

section Sum
variable (G : SimpleGraph V) (H : SimpleGraph W)

/-- Connected components of `G ⊕g H` correspond bijectively to `G.ConnectedComponent ⊕
H.ConnectedComponent`. -/
noncomputable def connectedComponentSumEquiv :
    (G ⊕g H).ConnectedComponent ≃ G.ConnectedComponent ⊕ H.ConnectedComponent :=
  (G ⊕g H).connectedComponentEquivOfLabels (Sum.map G.connectedComponentMk H.connectedComponentMk)
    (by rintro (c | c)
        · induction c using ConnectedComponent.ind with | _ v => exact ⟨.inl v, rfl⟩
        · induction c using ConnectedComponent.ind with | _ w => exact ⟨.inr w, rfl⟩)
    (by rintro (u | u) (v | v) h
        · exact congrArg Sum.inl (ConnectedComponent.sound (sum_adj_inl.mp h).reachable)
        · simp at h
        · simp at h
        · exact congrArg Sum.inr (ConnectedComponent.sound (sum_adj_inr.mp h).reachable))
    (by rintro (u | u) (v | v) h
        · exact (ConnectedComponent.exact (Sum.inl.inj h)).map Embedding.sumInl.toHom
        · simp at h
        · simp at h
        · exact (ConnectedComponent.exact (Sum.inr.inj h)).map Embedding.sumInr.toHom)

@[simp] theorem connectedComponentSumEquiv_mk_inl (v : V) :
    connectedComponentSumEquiv G H ((G ⊕g H).connectedComponentMk (.inl v)) =
      .inl (G.connectedComponentMk v) := (rfl)

@[simp] theorem connectedComponentSumEquiv_mk_inr (w : W) :
    connectedComponentSumEquiv G H ((G ⊕g H).connectedComponentMk (.inr w)) =
      .inr (H.connectedComponentMk w) := (rfl)

/-- Connected-component count is additive under disjoint sum of finite graphs. -/
theorem natCard_connectedComponent_sum [Finite V] [Finite W] :
    Nat.card (G ⊕g H).ConnectedComponent =
      Nat.card G.ConnectedComponent + Nat.card H.ConnectedComponent := by
  rw [Nat.card_congr (connectedComponentSumEquiv G H), Nat.card_sum]
end Sum

end SimpleGraph

namespace TauCeti

open Equiv PDCode

namespace OrientedPDCode

section SeifertCircleCount
variable {n m : ℕ} (D : OrientedPDCode n)

@[simp] theorem seifertState_rotateCrossing (i : Fin n) :
    (D.rotateCrossing i).seifertState = D.seifertState := by
  funext j; rw [Bool.eq_iff_iff, seifertState_eq_true_iff, seifertState_eq_true_iff,
    crossingSign_rotateCrossing]

/-- The **Seifert circle count** $s(D)$ of `D`, including crossing-free components. -/
noncomputable def seifertCircleCount : ℕ := D.toPDCode.stateLoopCount D.seifertState

theorem seifertCircleCount_def :
    D.seifertCircleCount = D.toPDCode.stateLoopCount D.seifertState := (rfl)

theorem seifertCircleCount_eq_card : D.seifertCircleCount = Fintype.card D.SeifertCircle :=
  (D.toPDCode.card_resolvedCircle D.seifertState).symm

theorem seifertCircleCount_eq_natCard : D.seifertCircleCount = Nat.card D.SeifertCircle := by
  rw [seifertCircleCount_eq_card, Nat.card_eq_fintype_card]

theorem seifertCircleCount_eq_crossinglessComponentCount (D₀ : OrientedPDCode 0) :
    D₀.seifertCircleCount = D₀.toPDCode.crossinglessComponentCount :=
  D₀.toPDCode.stateLoopCount_eq_crossinglessComponentCount D₀.seifertState

@[simp] theorem seifertCircleCount_mirror : D.mirror.seifertCircleCount = D.seifertCircleCount := by
  rw [seifertCircleCount_def, seifertCircleCount_def, mirror_toPDCode, PDCode.stateLoopCount_mirror]
  congr 1; funext i; rw [seifertState_mirror, Bool.not_not]

@[simp] theorem seifertCircleCount_reverse :
    D.reverse.seifertCircleCount = D.seifertCircleCount := by
  rw [seifertCircleCount_def, seifertCircleCount_def, reverse_toPDCode, seifertState_reverse]

@[simp] theorem seifertCircleCount_relabel (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).seifertCircleCount = D.seifertCircleCount := by
  rw [seifertCircleCount_def, seifertCircleCount_def, relabel_toPDCode,
    PDCode.stateLoopCount_relabel, seifertState_relabel]; congr 1; funext i; simp

@[simp] theorem seifertCircleCount_rotateCrossing (i : Fin n) :
    (D.rotateCrossing i).seifertCircleCount = D.seifertCircleCount := by
  rw [seifertCircleCount_def, seifertCircleCount_def, toPDCode_rotateCrossing,
    seifertState_rotateCrossing, PDCode.stateLoopCount_rotateCrossing]

private theorem seifertState_disjointUnion_left (E : OrientedPDCode m) :
    (D.disjointUnion E).seifertState ∘ Fin.castAdd m = D.seifertState := by
  funext i; rw [Function.comp_apply, Bool.eq_iff_iff, seifertState_eq_true_iff,
    seifertState_eq_true_iff, crossingSign_disjointUnion_castAdd]

private theorem seifertState_disjointUnion_right (E : OrientedPDCode m) :
    (D.disjointUnion E).seifertState ∘ Fin.natAdd n = E.seifertState := by
  funext i; rw [Function.comp_apply, Bool.eq_iff_iff, seifertState_eq_true_iff,
    seifertState_eq_true_iff, crossingSign_disjointUnion_natAdd]

@[simp] theorem seifertCircleCount_disjointUnion (E : OrientedPDCode m) :
    (D.disjointUnion E).seifertCircleCount = D.seifertCircleCount + E.seifertCircleCount := by
  rw [seifertCircleCount_def, seifertCircleCount_def, seifertCircleCount_def,
    toPDCode_disjointUnion, PDCode.stateLoopCount_disjointUnion, seifertState_disjointUnion_left,
    seifertState_disjointUnion_right]
end SeifertCircleCount

section SlotPairing
variable {n : ℕ} (D : OrientedPDCode n)

private theorem sF0 : slotSmoothing false 0 = 3 := by simp only [slotSmoothing_false]; decide

private theorem sF1 : slotSmoothing false 1 = 2 := by simp only [slotSmoothing_false]; decide

private theorem sF2 : slotSmoothing false 2 = 1 := by simp only [slotSmoothing_false]; decide

private theorem sT0 : slotSmoothing true 0 = 1 := by simp only [slotSmoothing_true]; decide

private theorem sT2 : slotSmoothing true 2 = 3 := by simp only [slotSmoothing_true]; decide

private theorem crossingCircle_slot_eq_zero_or_two (i : Fin n) :
    ((⟦D.crossing i 1⟧ : D.CrossingCircle D.seifertState) = ⟦D.crossing i 0⟧ ∧
      (⟦D.crossing i 3⟧ : D.CrossingCircle D.seifertState) = ⟦D.crossing i 2⟧) ∨
    ((⟦D.crossing i 1⟧ : D.CrossingCircle D.seifertState) = ⟦D.crossing i 2⟧ ∧
      (⟦D.crossing i 3⟧ : D.CrossingCircle D.seifertState) = ⟦D.crossing i 0⟧) := by
  have h0 := CrossingCircle.mk_crossing_slotSmoothing (D := D.toPDCode) (s := D.seifertState) i 0
  have h2 := CrossingCircle.mk_crossing_slotSmoothing (D := D.toPDCode) (s := D.seifertState) i 2
  cases hb : D.toPDCode.smoothingChoice D.seifertState i
  · rw [hb, sF0] at h0; rw [hb, sF2] at h2; exact .inr ⟨h2, h0⟩
  · rw [hb, sT0] at h0; rw [hb, sT2] at h2; exact .inl ⟨h0, h2⟩

/-- At every crossing `i`, the unordered pair of Seifert circles meeting opposite slots `0` and `2`
coincides with the unordered pair meeting opposite slots `1` and `3`. -/
theorem seifertCircle_crossing_pair_eq (i : Fin n) :
    ({(.inl ⟦D.crossing i 0⟧ : D.SeifertCircle), .inl ⟦D.crossing i 2⟧} : Set D.SeifertCircle) =
      {.inl ⟦D.crossing i 1⟧, .inl ⟦D.crossing i 3⟧} := by
  rcases crossingCircle_slot_eq_zero_or_two D i with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · rw [h1, h3]
  · rw [h1, h3, Set.pair_comm]

/-- For any starting slot `k : Fin 4`, the unordered pair of Seifert circles meeting slots `k` and
`k + 2` coincides with the pair meeting slots `0` and `2`. -/
theorem seifertCircle_crossing_pair_eq_of_slot (i : Fin n) (k : Fin 4) :
    ({(.inl ⟦D.crossing i k⟧ : D.SeifertCircle),
        .inl ⟦D.crossing i (k + 2)⟧} : Set D.SeifertCircle) =
      {.inl ⟦D.crossing i 0⟧, .inl ⟦D.crossing i 2⟧} := by
  fin_cases k
  · rfl
  · exact (seifertCircle_crossing_pair_eq D i).symm
  · exact Set.pair_comm _ _
  · exact (Set.pair_comm _ _).trans (seifertCircle_crossing_pair_eq D i).symm

/-- Pair-membership equivalence expressing slot-shift invariance of crossing endpoints. -/
theorem seifertCircle_crossing_pair_iff (i : Fin n) (k : Fin 4) (u v : D.SeifertCircle) :
    ((u = .inl ⟦D.crossing i k⟧ ∧ v = .inl ⟦D.crossing i (k + 2)⟧) ∨
      (v = .inl ⟦D.crossing i k⟧ ∧ u = .inl ⟦D.crossing i (k + 2)⟧)) ↔
    ((u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧) ∨
      (v = .inl ⟦D.crossing i 0⟧ ∧ u = .inl ⟦D.crossing i 2⟧)) := by
  rcases crossingCircle_slot_eq_zero_or_two D i with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, h1, h3] <;> tauto
end SlotPairing

section SeifertGraphs
variable {n : ℕ} (D : OrientedPDCode n)

/-- The **Seifert graph** $\Gamma(D)$ of `D`: distinct Seifert circles joined by a crossing. -/
def seifertGraph : SimpleGraph D.SeifertCircle :=
  SimpleGraph.fromRel fun u v ↦ ∃ i : Fin n, u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧

/-- The **positive Seifert subgraph** $\Gamma_+(D)$, keeping only positive crossing edges. -/
def posSeifertGraph : SimpleGraph D.SeifertCircle :=
  SimpleGraph.fromRel fun u v ↦
    ∃ i : Fin n, D.crossingSign i = 1 ∧ u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧

/-- The **negative Seifert subgraph** $\Gamma_-(D)$, keeping only negative crossing edges. -/
def negSeifertGraph : SimpleGraph D.SeifertCircle :=
  SimpleGraph.fromRel fun u v ↦
    ∃ i : Fin n, D.crossingSign i = -1 ∧ u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧

theorem seifertGraph_def : D.seifertGraph = SimpleGraph.fromRel fun u v ↦
    ∃ i : Fin n, u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧ := (rfl)

theorem posSeifertGraph_def : D.posSeifertGraph = SimpleGraph.fromRel fun u v ↦
    ∃ i : Fin n, D.crossingSign i = 1 ∧
      u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧ := (rfl)

theorem negSeifertGraph_def : D.negSeifertGraph = SimpleGraph.fromRel fun u v ↦
    ∃ i : Fin n, D.crossingSign i = -1 ∧
      u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧ := (rfl)

private theorem fromRel_signed_adj {α ι : Type*} (P : ι → Prop) (a b : ι → α) {u v : α} :
    (SimpleGraph.fromRel fun x y ↦ ∃ i, P i ∧ x = a i ∧ y = b i).Adj u v ↔
      u ≠ v ∧ ∃ i, P i ∧ ((u = a i ∧ v = b i) ∨ (v = a i ∧ u = b i)) := by
  simp only [SimpleGraph.fromRel_adj, and_congr_right_iff]; refine fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨i, hP, h⟩ | ⟨i, hP, h⟩) <;> [exact ⟨i, hP, .inl h⟩; exact ⟨i, hP, .inr h⟩]
  · rintro ⟨i, hP, h | h⟩ <;> [exact .inl ⟨i, hP, h⟩; exact .inr ⟨i, hP, h⟩]

@[simp] theorem seifertGraph_adj {u v : D.SeifertCircle} :
    D.seifertGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n,
      (u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧) ∨
      (v = .inl ⟦D.crossing i 0⟧ ∧ u = .inl ⟦D.crossing i 2⟧) := by simp [seifertGraph, exists_or]

@[simp] theorem posSeifertGraph_adj {u v : D.SeifertCircle} :
    D.posSeifertGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n, D.crossingSign i = 1 ∧
      ((u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧) ∨
      (v = .inl ⟦D.crossing i 0⟧ ∧ u = .inl ⟦D.crossing i 2⟧)) := fromRel_signed_adj _ _ _

@[simp] theorem negSeifertGraph_adj {u v : D.SeifertCircle} :
    D.negSeifertGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n, D.crossingSign i = -1 ∧
      ((u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧) ∨
      (v = .inl ⟦D.crossing i 0⟧ ∧ u = .inl ⟦D.crossing i 2⟧)) := fromRel_signed_adj _ _ _

theorem seifertGraph_adj_iff_slot (k : Fin 4) {u v : D.SeifertCircle} :
    D.seifertGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n,
      (u = .inl ⟦D.crossing i k⟧ ∧ v = .inl ⟦D.crossing i (k + 2)⟧) ∨
      (v = .inl ⟦D.crossing i k⟧ ∧ u = .inl ⟦D.crossing i (k + 2)⟧) := by
  rw [seifertGraph_adj]; simp only [seifertCircle_crossing_pair_iff]

theorem posSeifertGraph_adj_iff_slot (k : Fin 4) {u v : D.SeifertCircle} :
    D.posSeifertGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n, D.crossingSign i = 1 ∧
      ((u = .inl ⟦D.crossing i k⟧ ∧ v = .inl ⟦D.crossing i (k + 2)⟧) ∨
      (v = .inl ⟦D.crossing i k⟧ ∧ u = .inl ⟦D.crossing i (k + 2)⟧)) := by
  rw [posSeifertGraph_adj]; simp only [seifertCircle_crossing_pair_iff]

theorem negSeifertGraph_adj_iff_slot (k : Fin 4) {u v : D.SeifertCircle} :
    D.negSeifertGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin n, D.crossingSign i = -1 ∧
      ((u = .inl ⟦D.crossing i k⟧ ∧ v = .inl ⟦D.crossing i (k + 2)⟧) ∨
      (v = .inl ⟦D.crossing i k⟧ ∧ u = .inl ⟦D.crossing i (k + 2)⟧)) := by
  rw [negSeifertGraph_adj]; simp only [seifertCircle_crossing_pair_iff]

private theorem reachable_of_ne_imp_adj {α : Type*} {G : SimpleGraph α} {u v : α}
    (h : u ≠ v → G.Adj u v) : G.Reachable u v := by
  by_cases huv : u = v; · rw [huv]
  · exact (h huv).reachable

theorem seifertGraph_reachable_crossing (i : Fin n) :
    D.seifertGraph.Reachable (.inl ⟦D.crossing i 0⟧) (.inl ⟦D.crossing i 2⟧) :=
  reachable_of_ne_imp_adj fun h ↦ D.seifertGraph_adj.mpr ⟨h, i, .inl ⟨rfl, rfl⟩⟩

theorem posSeifertGraph_reachable_crossing (i : Fin n) (hi : D.crossingSign i = 1) :
    D.posSeifertGraph.Reachable (.inl ⟦D.crossing i 0⟧) (.inl ⟦D.crossing i 2⟧) :=
  reachable_of_ne_imp_adj fun h ↦ D.posSeifertGraph_adj.mpr ⟨h, i, hi, .inl ⟨rfl, rfl⟩⟩

theorem negSeifertGraph_reachable_crossing (i : Fin n) (hi : D.crossingSign i = -1) :
    D.negSeifertGraph.Reachable (.inl ⟦D.crossing i 0⟧) (.inl ⟦D.crossing i 2⟧) :=
  reachable_of_ne_imp_adj fun h ↦ D.negSeifertGraph_adj.mpr ⟨h, i, hi, .inl ⟨rfl, rfl⟩⟩

theorem posSeifertGraph_le_seifertGraph : D.posSeifertGraph ≤ D.seifertGraph := fun _ _ h ↦ by
  rw [posSeifertGraph_adj] at h; rw [seifertGraph_adj]; exact ⟨h.1, let ⟨i, _, hi⟩ := h.2; ⟨i, hi⟩⟩

theorem negSeifertGraph_le_seifertGraph : D.negSeifertGraph ≤ D.seifertGraph := fun _ _ h ↦ by
  rw [negSeifertGraph_adj] at h; rw [seifertGraph_adj]; exact ⟨h.1, let ⟨i, _, hi⟩ := h.2; ⟨i, hi⟩⟩

/-- The union of the positive and negative Seifert subgraphs is the full Seifert graph. -/
theorem posSeifertGraph_sup_negSeifertGraph :
    D.posSeifertGraph ⊔ D.negSeifertGraph = D.seifertGraph := by
  ext u v; simp only [SimpleGraph.sup_adj, posSeifertGraph_adj, negSeifertGraph_adj,
    seifertGraph_adj]
  refine ⟨by rintro (⟨hne, i, _, hi⟩ | ⟨hne, i, _, hi⟩) <;> exact ⟨hne, i, hi⟩, ?_⟩
  rintro ⟨hne, i, hi⟩
  rcases D.crossingSign_eq_one_or_neg_one i with hpos | hneg
  · exact .inl ⟨hne, i, hpos, hi⟩
  · exact .inr ⟨hne, i, hneg, hi⟩

@[simp] theorem seifertGraph_eq_bot_of_zero_crossings (D₀ : OrientedPDCode 0) :
    D₀.seifertGraph = ⊥ := by ext u v; simp

@[simp] theorem posSeifertGraph_eq_bot_of_zero_crossings (D₀ : OrientedPDCode 0) :
    D₀.posSeifertGraph = ⊥ := by ext u v; simp

@[simp] theorem negSeifertGraph_eq_bot_of_zero_crossings (D₀ : OrientedPDCode 0) :
    D₀.negSeifertGraph = ⊥ := by ext u v; simp

theorem posSeifertGraph_eq_seifertGraph_of_all_pos (h : ∀ i, D.crossingSign i = 1) :
    D.posSeifertGraph = D.seifertGraph := by ext u v; simp [h]

theorem negSeifertGraph_eq_bot_of_all_pos (h : ∀ i, D.crossingSign i = 1) :
    D.negSeifertGraph = ⊥ := by ext u v; simp [h]

theorem negSeifertGraph_eq_seifertGraph_of_all_neg (h : ∀ i, D.crossingSign i = -1) :
    D.negSeifertGraph = D.seifertGraph := by ext u v; simp [h]

theorem posSeifertGraph_eq_bot_of_all_neg (h : ∀ i, D.crossingSign i = -1) :
    D.posSeifertGraph = ⊥ := by ext u v; simp [h]
end SeifertGraphs

section ComponentCounts
variable {n : ℕ} (D : OrientedPDCode n)

/-- The number of connected components $O(D)$ of the Seifert graph $\Gamma(D)$. -/
noncomputable def seifertComponentCount : ℕ := Nat.card D.seifertGraph.ConnectedComponent

/-- The number of connected components $O_+(D)$ of $\Gamma_+(D)$ (deleting negative crossings). -/
noncomputable def posSeifertComponentCount : ℕ := Nat.card D.posSeifertGraph.ConnectedComponent

/-- The number of connected components $O_-(D)$ of $\Gamma_-(D)$ (deleting positive crossings). -/
noncomputable def negSeifertComponentCount : ℕ := Nat.card D.negSeifertGraph.ConnectedComponent

theorem seifertComponentCount_def :
    D.seifertComponentCount = Nat.card D.seifertGraph.ConnectedComponent := (rfl)

theorem posSeifertComponentCount_def :
    D.posSeifertComponentCount = Nat.card D.posSeifertGraph.ConnectedComponent := (rfl)

theorem negSeifertComponentCount_def :
    D.negSeifertComponentCount = Nat.card D.negSeifertGraph.ConnectedComponent := (rfl)

theorem seifertComponentCount_eq_card [Fintype D.seifertGraph.ConnectedComponent] :
    D.seifertComponentCount = Fintype.card D.seifertGraph.ConnectedComponent :=
  Nat.card_eq_fintype_card

theorem posSeifertComponentCount_eq_card [Fintype D.posSeifertGraph.ConnectedComponent] :
    D.posSeifertComponentCount = Fintype.card D.posSeifertGraph.ConnectedComponent :=
  Nat.card_eq_fintype_card

theorem negSeifertComponentCount_eq_card [Fintype D.negSeifertGraph.ConnectedComponent] :
    D.negSeifertComponentCount = Fintype.card D.negSeifertGraph.ConnectedComponent :=
  Nat.card_eq_fintype_card

theorem seifertComponentCount_eq_one_iff : D.seifertComponentCount = 1 ↔ D.seifertGraph.Connected :=
  SimpleGraph.card_connectedComponent_eq_one_iff

theorem posSeifertComponentCount_eq_one_iff :
    D.posSeifertComponentCount = 1 ↔ D.posSeifertGraph.Connected :=
  SimpleGraph.card_connectedComponent_eq_one_iff

theorem negSeifertComponentCount_eq_one_iff :
    D.negSeifertComponentCount = 1 ↔ D.negSeifertGraph.Connected :=
  SimpleGraph.card_connectedComponent_eq_one_iff

/-- Deleting negative crossings cannot decrease the component count: $O(D) \le O_+(D)$. -/
theorem seifertComponentCount_le_posSeifertComponentCount :
    D.seifertComponentCount ≤ D.posSeifertComponentCount :=
  SimpleGraph.ConnectedComponent.card_le_card_of_le D.posSeifertGraph_le_seifertGraph

/-- Deleting positive crossings cannot decrease the component count: $O(D) \le O_-(D)$. -/
theorem seifertComponentCount_le_negSeifertComponentCount :
    D.seifertComponentCount ≤ D.negSeifertComponentCount :=
  SimpleGraph.ConnectedComponent.card_le_card_of_le D.negSeifertGraph_le_seifertGraph

private theorem natCard_cc_le_seifertCircleCount (G : SimpleGraph D.SeifertCircle) :
    Nat.card G.ConnectedComponent ≤ D.seifertCircleCount := by
  rw [seifertCircleCount_eq_natCard, ← SimpleGraph.natCard_connectedComponent_bot D.SeifertCircle]
  exact SimpleGraph.ConnectedComponent.card_le_card_of_le bot_le

theorem posSeifertComponentCount_le_seifertCircleCount :
    D.posSeifertComponentCount ≤ D.seifertCircleCount := D.natCard_cc_le_seifertCircleCount _

theorem negSeifertComponentCount_le_seifertCircleCount :
    D.negSeifertComponentCount ≤ D.seifertCircleCount := D.natCard_cc_le_seifertCircleCount _

theorem seifertComponentCount_le_seifertCircleCount :
    D.seifertComponentCount ≤ D.seifertCircleCount := D.natCard_cc_le_seifertCircleCount _

theorem seifertComponentCount_pos_of_nonempty (h : Nonempty D.SeifertCircle) :
    0 < D.seifertComponentCount := by
  have : Nonempty D.seifertGraph.ConnectedComponent :=
    SimpleGraph.nonempty_connectedComponent_iff.mpr h
  exact Nat.card_pos

theorem posSeifertComponentCount_pos_of_nonempty (h : Nonempty D.SeifertCircle) :
    0 < D.posSeifertComponentCount :=
  (D.seifertComponentCount_pos_of_nonempty h).trans_le
    D.seifertComponentCount_le_posSeifertComponentCount

theorem negSeifertComponentCount_pos_of_nonempty (h : Nonempty D.SeifertCircle) :
    0 < D.negSeifertComponentCount :=
  (D.seifertComponentCount_pos_of_nonempty h).trans_le
    D.seifertComponentCount_le_negSeifertComponentCount

theorem posSeifertComponentCount_eq_seifertComponentCount_of_all_pos
    (h : ∀ i, D.crossingSign i = 1) : D.posSeifertComponentCount = D.seifertComponentCount := by
  rw [posSeifertComponentCount_def, seifertComponentCount_def,
    D.posSeifertGraph_eq_seifertGraph_of_all_pos h]

theorem negSeifertComponentCount_eq_seifertCircleCount_of_all_pos (h : ∀ i, D.crossingSign i = 1) :
    D.negSeifertComponentCount = D.seifertCircleCount := by
  rw [negSeifertComponentCount_def, D.negSeifertGraph_eq_bot_of_all_pos h,
    SimpleGraph.natCard_connectedComponent_bot, seifertCircleCount_eq_natCard]

theorem negSeifertComponentCount_eq_seifertComponentCount_of_all_neg
    (h : ∀ i, D.crossingSign i = -1) : D.negSeifertComponentCount = D.seifertComponentCount := by
  rw [negSeifertComponentCount_def, seifertComponentCount_def,
    D.negSeifertGraph_eq_seifertGraph_of_all_neg h]

theorem posSeifertComponentCount_eq_seifertCircleCount_of_all_neg (h : ∀ i, D.crossingSign i = -1) :
    D.posSeifertComponentCount = D.seifertCircleCount := by
  rw [posSeifertComponentCount_def, D.posSeifertGraph_eq_bot_of_all_neg h,
    SimpleGraph.natCard_connectedComponent_bot, seifertCircleCount_eq_natCard]

private theorem natCard_eq_crossingless_of_bot (D₀ : OrientedPDCode 0)
    {G : SimpleGraph D₀.SeifertCircle} (hG : G = ⊥) :
    Nat.card G.ConnectedComponent = D₀.toPDCode.crossinglessComponentCount := by
  rw [hG, SimpleGraph.natCard_connectedComponent_bot, ← seifertCircleCount_eq_natCard,
    seifertCircleCount_eq_crossinglessComponentCount]

theorem seifertComponentCount_eq_crossinglessComponentCount (D₀ : OrientedPDCode 0) :
    D₀.seifertComponentCount = D₀.toPDCode.crossinglessComponentCount :=
  natCard_eq_crossingless_of_bot D₀ D₀.seifertGraph_eq_bot_of_zero_crossings

theorem posSeifertComponentCount_eq_crossinglessComponentCount (D₀ : OrientedPDCode 0) :
    D₀.posSeifertComponentCount = D₀.toPDCode.crossinglessComponentCount :=
  natCard_eq_crossingless_of_bot D₀ D₀.posSeifertGraph_eq_bot_of_zero_crossings

theorem negSeifertComponentCount_eq_crossinglessComponentCount (D₀ : OrientedPDCode 0) :
    D₀.negSeifertComponentCount = D₀.toPDCode.crossinglessComponentCount :=
  natCard_eq_crossingless_of_bot D₀ D₀.negSeifertGraph_eq_bot_of_zero_crossings

private theorem signedComponentCount_eq_of_labels {ι : Type*} {G : SimpleGraph D.SeifertCircle}
    (P : ℤ → Prop) (hG : ∀ u v, G.Adj u v → ∃ i, P (D.crossingSign i) ∧
      ((u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧) ∨
        (v = .inl ⟦D.crossing i 0⟧ ∧ u = .inl ⟦D.crossing i 2⟧)))
    (f : D.SeifertCircle → ι) (hsurj : Function.Surjective f)
    (hcross : ∀ i, P (D.crossingSign i) → f (.inl ⟦D.crossing i 0⟧) = f (.inl ⟦D.crossing i 2⟧))
    (hreach : ∀ ⦃u v⦄, f u = f v → G.Reachable u v) : Nat.card G.ConnectedComponent = Nat.card ι :=
  G.natCard_connectedComponent_eq_of_labels f hsurj (by
    rintro u v huv; obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hG u v huv
    · exact hcross i hi
    · exact (hcross i hi).symm) hreach

/-- Compute `D.seifertComponentCount` from a surjective labelling constant across crossings. -/
theorem seifertComponentCount_eq_of_labels {ι : Type*} (f : D.SeifertCircle → ι)
    (hsurj : Function.Surjective f)
    (hcross : ∀ i : Fin n, f (.inl ⟦D.crossing i 0⟧) = f (.inl ⟦D.crossing i 2⟧))
    (hreach : ∀ ⦃u v : D.SeifertCircle⦄, f u = f v → D.seifertGraph.Reachable u v) :
    D.seifertComponentCount = Nat.card ι :=
  D.signedComponentCount_eq_of_labels (fun _ ↦ True)
    (fun _ _ h ↦ let ⟨_, i, hi⟩ := D.seifertGraph_adj.mp h; ⟨i, trivial, hi⟩)
    f hsurj (fun i _ ↦ hcross i) hreach

/-- Compute `D.posSeifertComponentCount` from a surjective labelling across positive crossings. -/
theorem posSeifertComponentCount_eq_of_labels {ι : Type*} (f : D.SeifertCircle → ι)
    (hsurj : Function.Surjective f)
    (hcross : ∀ i : Fin n, D.crossingSign i = 1 →
      f (.inl ⟦D.crossing i 0⟧) = f (.inl ⟦D.crossing i 2⟧))
    (hreach : ∀ ⦃u v : D.SeifertCircle⦄, f u = f v → D.posSeifertGraph.Reachable u v) :
    D.posSeifertComponentCount = Nat.card ι :=
  D.signedComponentCount_eq_of_labels (· = 1) (fun _ _ h ↦ (D.posSeifertGraph_adj.mp h).2)
    f hsurj hcross hreach

/-- Compute `D.negSeifertComponentCount` from a surjective labelling across negative crossings. -/
theorem negSeifertComponentCount_eq_of_labels {ι : Type*} (f : D.SeifertCircle → ι)
    (hsurj : Function.Surjective f)
    (hcross : ∀ i : Fin n, D.crossingSign i = -1 →
      f (.inl ⟦D.crossing i 0⟧) = f (.inl ⟦D.crossing i 2⟧))
    (hreach : ∀ ⦃u v : D.SeifertCircle⦄, f u = f v → D.negSeifertGraph.Reachable u v) :
    D.negSeifertComponentCount = Nat.card ι :=
  D.signedComponentCount_eq_of_labels (· = -1) (fun _ _ h ↦ (D.negSeifertGraph_adj.mp h).2)
    f hsurj hcross hreach
end ComponentCounts

section Symmetries
variable {n m : ℕ}

private abbrev CrossingPair (D : OrientedPDCode n) (i : Fin n) (u v : D.SeifertCircle) : Prop :=
  (u = .inl ⟦D.crossing i 0⟧ ∧ v = .inl ⟦D.crossing i 2⟧) ∨
    (v = .inl ⟦D.crossing i 0⟧ ∧ u = .inl ⟦D.crossing i 2⟧)

private abbrev SignedAdj (D : OrientedPDCode n) (P : ℤ → Prop) (u v : D.SeifertCircle) : Prop :=
  u ≠ v ∧ ∃ i : Fin n, P (D.crossingSign i) ∧ CrossingPair D i u v

private abbrev PairEquiv {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (e : D₁.SeifertCircle ≃ D₂.SeifertCircle) (cross : Fin n ≃ Fin m) : Prop :=
  ∀ i u v, CrossingPair D₂ (cross i) (e u) (e v) ↔ CrossingPair D₁ i u v

private def mkSmoothingEquiv {D₁ : PDCode n} {D₂ : PDCode m} {s₁ : Fin n → Bool} {s₂ : Fin m → Bool}
    (half : Fin (4 * n) ≃ Fin (4 * m))
    (hcross : D₁.crossinglessComponentCount = D₂.crossinglessComponentCount)
    (hedge : ∀ x, D₂.edgePair.val (half x) = half (D₁.edgePair.val x))
    (hstate : ∀ x, D₂.statePerm s₂ (half x) = half (D₁.statePerm s₁ x)) :
    D₁.SmoothingEquiv s₁ D₂ s₂ where
  halfEdgeEquiv := half; crossinglessEquiv := finCongr hcross
  edgePair_apply := hedge; statePerm_apply := hstate

private def mkSeifertEquiv {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (half : Fin (4 * n) ≃ Fin (4 * m))
    (hcross : D₁.toPDCode.crossinglessComponentCount = D₂.toPDCode.crossinglessComponentCount)
    (hedge : ∀ x, D₂.toPDCode.edgePair.val (half x) = half (D₁.toPDCode.edgePair.val x))
    (hstate : ∀ x, D₂.toPDCode.statePerm D₂.seifertState (half x) =
      half (D₁.toPDCode.statePerm D₁.seifertState x)) : D₁.SeifertCircle ≃ D₂.SeifertCircle :=
  (mkSmoothingEquiv half hcross hedge hstate).resolvedCircleCongr

private theorem mkSeifertEquiv_inl_mk {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (half : Fin (4 * n) ≃ Fin (4 * m)) (hcross hedge hstate) (x : Fin (4 * n)) :
    mkSeifertEquiv (D₁ := D₁) (D₂ := D₂) half hcross hedge hstate (.inl ⟦x⟧) = .inl ⟦half x⟧ := by
  rw [mkSeifertEquiv, PDCode.SmoothingEquiv.resolvedCircleCongr_inl,
    PDCode.SmoothingEquiv.crossingCircleCongr_mk]; rfl

private def mkIso {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (e : D₁.SeifertCircle ≃ D₂.SeifertCircle) (cross : Fin n ≃ Fin m) (P₁ P₂ : ℤ → Prop)
    {G₁ : SimpleGraph D₁.SeifertCircle} {G₂ : SimpleGraph D₂.SeifertCircle}
    (hG₁ : ∀ u v, G₁.Adj u v ↔ SignedAdj D₁ P₁ u v) (hG₂ : ∀ u v, G₂.Adj u v ↔ SignedAdj D₂ P₂ u v)
    (hsign : ∀ i, P₂ (D₂.crossingSign (cross i)) ↔ P₁ (D₁.crossingSign i))
    (hpair : PairEquiv e cross) : G₁ ≃g G₂ where
  toEquiv := e
  map_rel_iff' {u v} := by
    rw [hG₂, hG₁, SignedAdj, SignedAdj, e.injective.ne_iff, ← cross.exists_congr_right]
    simp only [hsign, hpair]

private theorem seifertGraph_adj_true (D : OrientedPDCode n) (u v : D.SeifertCircle) :
    D.seifertGraph.Adj u v ↔ SignedAdj D (fun _ ↦ True) u v := by
  simp [seifertGraph_adj, SignedAdj, CrossingPair]

private theorem pair_iff_of_map {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (e : D₁.SeifertCircle ≃ D₂.SeifertCircle) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (hc : ∀ i k, D₂.crossing (cross i) k = half (D₁.crossing i k))
    (he : ∀ x, e (.inl ⟦x⟧) = .inl ⟦half x⟧) : PairEquiv e cross := fun _ _ _ ↦ by
  simp only [CrossingPair, hc, ← he, e.apply_eq_iff_eq]

private def mkSeifertIso {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (e : D₁.SeifertCircle ≃ D₂.SeifertCircle) (cross : Fin n ≃ Fin m) (hp : PairEquiv e cross) :
    D₁.seifertGraph ≃g D₂.seifertGraph :=
  mkIso e cross (fun _ ↦ True) (fun _ ↦ True) (seifertGraph_adj_true _) (seifertGraph_adj_true _)
    (fun _ ↦ Iff.rfl) hp

private def mkPosIso {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (e : D₁.SeifertCircle ≃ D₂.SeifertCircle) (cross : Fin n ≃ Fin m)
    (hsign : ∀ i, D₂.crossingSign (cross i) = D₁.crossingSign i) (hp : PairEquiv e cross) :
    D₁.posSeifertGraph ≃g D₂.posSeifertGraph :=
  mkIso e cross (· = 1) (· = 1) (fun _ _ ↦ posSeifertGraph_adj _) (fun _ _ ↦ posSeifertGraph_adj _)
    (fun i ↦ by rw [hsign]) hp

private def mkNegIso {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    (e : D₁.SeifertCircle ≃ D₂.SeifertCircle) (cross : Fin n ≃ Fin m)
    (hsign : ∀ i, D₂.crossingSign (cross i) = D₁.crossingSign i) (hp : PairEquiv e cross) :
    D₁.negSeifertGraph ≃g D₂.negSeifertGraph :=
  mkIso e cross (· = -1) (· = -1) (fun _ _ ↦ negSeifertGraph_adj _)
    (fun _ _ ↦ negSeifertGraph_adj _) (fun i ↦ by rw [hsign]) hp

section Mirror
variable (D : OrientedPDCode n)
/-- Canonical bijection `D.mirror.SeifertCircle ≃ D.SeifertCircle`. -/
def mirrorSeifertCircleEquiv : D.mirror.SeifertCircle ≃ D.SeifertCircle :=
  mkSeifertEquiv (Equiv.refl _) (by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp [mirror_toPDCode, PDCode.statePerm_mirror])

@[simp] theorem mirrorSeifertCircleEquiv_inl_mk (x : Fin (4 * n)) :
    D.mirrorSeifertCircleEquiv (.inl ⟦x⟧) = .inl ⟦x⟧ := mkSeifertEquiv_inl_mk _ _ _ _ x

private theorem mirror_pair_iff : PairEquiv D.mirrorSeifertCircleEquiv (Equiv.refl _) :=
  pair_iff_of_map _ (Equiv.refl _) (Equiv.refl _) (fun _ _ ↦ by simp)
    D.mirrorSeifertCircleEquiv_inl_mk

/-- Mirroring induces `D.mirror.seifertGraph ≃g D.seifertGraph`. -/
def mirrorSeifertGraphIso : D.mirror.seifertGraph ≃g D.seifertGraph :=
  mkSeifertIso D.mirrorSeifertCircleEquiv (Equiv.refl _) D.mirror_pair_iff

/-- Mirroring induces `D.mirror.posSeifertGraph ≃g D.negSeifertGraph`. -/
def mirrorPosSeifertGraphIso : D.mirror.posSeifertGraph ≃g D.negSeifertGraph :=
  mkIso D.mirrorSeifertCircleEquiv (Equiv.refl _) (· = 1) (· = -1) (fun _ _ ↦ posSeifertGraph_adj _)
    (fun _ _ ↦ negSeifertGraph_adj _)
    (fun i ↦ by simp only [Equiv.refl_apply, crossingSign_mirror]; omega) D.mirror_pair_iff

/-- Mirroring induces `D.mirror.negSeifertGraph ≃g D.posSeifertGraph`. -/
def mirrorNegSeifertGraphIso : D.mirror.negSeifertGraph ≃g D.posSeifertGraph :=
  mkIso D.mirrorSeifertCircleEquiv (Equiv.refl _) (· = -1) (· = 1) (fun _ _ ↦ negSeifertGraph_adj _)
    (fun _ _ ↦ posSeifertGraph_adj _)
    (fun i ↦ by simp only [Equiv.refl_apply, crossingSign_mirror]; omega) D.mirror_pair_iff

@[simp] theorem seifertComponentCount_mirror :
    D.mirror.seifertComponentCount = D.seifertComponentCount :=
  Nat.card_congr D.mirrorSeifertGraphIso.connectedComponentEquiv

@[simp] theorem posSeifertComponentCount_mirror :
    D.mirror.posSeifertComponentCount = D.negSeifertComponentCount :=
  Nat.card_congr D.mirrorPosSeifertGraphIso.connectedComponentEquiv

@[simp] theorem negSeifertComponentCount_mirror :
    D.mirror.negSeifertComponentCount = D.posSeifertComponentCount :=
  Nat.card_congr D.mirrorNegSeifertGraphIso.connectedComponentEquiv
end Mirror

section Reverse
variable (D : OrientedPDCode n)
/-- Canonical bijection `D.reverse.SeifertCircle ≃ D.SeifertCircle`. -/
def reverseSeifertCircleEquiv : D.reverse.SeifertCircle ≃ D.SeifertCircle :=
  mkSeifertEquiv (Equiv.refl _) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp [seifertState_reverse])

@[simp] theorem reverseSeifertCircleEquiv_inl_mk (x : Fin (4 * n)) :
    D.reverseSeifertCircleEquiv (.inl ⟦x⟧) = .inl ⟦x⟧ := mkSeifertEquiv_inl_mk _ _ _ _ x

private theorem reverse_pair_iff : PairEquiv D.reverseSeifertCircleEquiv (Equiv.refl _) :=
  pair_iff_of_map _ (Equiv.refl _) (Equiv.refl _) (fun _ _ ↦ by simp)
    D.reverseSeifertCircleEquiv_inl_mk

/-- Global orientation reversal induces `D.reverse.seifertGraph ≃g D.seifertGraph`. -/
def reverseSeifertGraphIso : D.reverse.seifertGraph ≃g D.seifertGraph :=
  mkSeifertIso D.reverseSeifertCircleEquiv (Equiv.refl _) D.reverse_pair_iff

/-- Global orientation reversal induces `D.reverse.posSeifertGraph ≃g D.posSeifertGraph`. -/
def reversePosSeifertGraphIso : D.reverse.posSeifertGraph ≃g D.posSeifertGraph :=
  mkPosIso D.reverseSeifertCircleEquiv (Equiv.refl _) (fun _ ↦ by simp) D.reverse_pair_iff

/-- Global orientation reversal induces `D.reverse.negSeifertGraph ≃g D.negSeifertGraph`. -/
def reverseNegSeifertGraphIso : D.reverse.negSeifertGraph ≃g D.negSeifertGraph :=
  mkNegIso D.reverseSeifertCircleEquiv (Equiv.refl _) (fun _ ↦ by simp) D.reverse_pair_iff

@[simp] theorem seifertComponentCount_reverse :
    D.reverse.seifertComponentCount = D.seifertComponentCount :=
  Nat.card_congr D.reverseSeifertGraphIso.connectedComponentEquiv

@[simp] theorem posSeifertComponentCount_reverse :
    D.reverse.posSeifertComponentCount = D.posSeifertComponentCount :=
  Nat.card_congr D.reversePosSeifertGraphIso.connectedComponentEquiv

@[simp] theorem negSeifertComponentCount_reverse :
    D.reverse.negSeifertComponentCount = D.negSeifertComponentCount :=
  Nat.card_congr D.reverseNegSeifertGraphIso.connectedComponentEquiv
end Reverse

section Relabel
variable (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
/-- Canonical bijection `D.SeifertCircle ≃ (D.relabel half cross).SeifertCircle`. -/
def relabelSeifertCircleEquiv : D.SeifertCircle ≃ (D.relabel half cross).SeifertCircle :=
  mkSeifertEquiv half (by simp) (fun _ ↦ by simp [relabel_toPDCode]) fun _ ↦ by
    have hs : (D.seifertState ∘ cross.symm) ∘ cross = D.seifertState := by funext i; simp
    simp [relabel_toPDCode, PDCode.statePerm_relabel, seifertState_relabel, hs,
      Equiv.permCongr_apply]

@[simp] theorem relabelSeifertCircleEquiv_inl_mk (x : Fin (4 * n)) :
    D.relabelSeifertCircleEquiv half cross (.inl ⟦x⟧) = .inl ⟦half x⟧ :=
  mkSeifertEquiv_inl_mk _ _ _ _ x

private theorem relabel_pair_iff : PairEquiv (D.relabelSeifertCircleEquiv half cross) cross :=
  pair_iff_of_map _ half cross (fun _ _ ↦ by simp [relabel_toPDCode])
    (D.relabelSeifertCircleEquiv_inl_mk half cross)

/-- Relabelling induces `D.seifertGraph ≃g (D.relabel half cross).seifertGraph`. -/
def relabelSeifertGraphIso : D.seifertGraph ≃g (D.relabel half cross).seifertGraph :=
  mkSeifertIso (D.relabelSeifertCircleEquiv half cross) cross (D.relabel_pair_iff half cross)

/-- Relabelling induces `D.posSeifertGraph ≃g (D.relabel half cross).posSeifertGraph`. -/
def relabelPosSeifertGraphIso : D.posSeifertGraph ≃g (D.relabel half cross).posSeifertGraph :=
  mkPosIso (D.relabelSeifertCircleEquiv half cross) cross (fun _ ↦ by simp [crossingSign_relabel])
    (D.relabel_pair_iff half cross)

/-- Relabelling induces `D.negSeifertGraph ≃g (D.relabel half cross).negSeifertGraph`. -/
def relabelNegSeifertGraphIso : D.negSeifertGraph ≃g (D.relabel half cross).negSeifertGraph :=
  mkNegIso (D.relabelSeifertCircleEquiv half cross) cross (fun _ ↦ by simp [crossingSign_relabel])
    (D.relabel_pair_iff half cross)

@[simp] theorem seifertComponentCount_relabel :
    (D.relabel half cross).seifertComponentCount = D.seifertComponentCount :=
  (Nat.card_congr (D.relabelSeifertGraphIso half cross).connectedComponentEquiv).symm

@[simp] theorem posSeifertComponentCount_relabel :
    (D.relabel half cross).posSeifertComponentCount = D.posSeifertComponentCount :=
  (Nat.card_congr (D.relabelPosSeifertGraphIso half cross).connectedComponentEquiv).symm

@[simp] theorem negSeifertComponentCount_relabel :
    (D.relabel half cross).negSeifertComponentCount = D.negSeifertComponentCount :=
  (Nat.card_congr (D.relabelNegSeifertGraphIso half cross).connectedComponentEquiv).symm
end Relabel

section RotateCrossing
variable (D : OrientedPDCode n) (i : Fin n)
/-- Canonical bijection `D.SeifertCircle ≃ (D.rotateCrossing i).SeifertCircle`. -/
def rotateCrossingSeifertCircleEquiv : D.SeifertCircle ≃ (D.rotateCrossing i).SeifertCircle :=
  mkSeifertEquiv (Equiv.refl _) (by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp [seifertState_rotateCrossing])

@[simp] theorem rotateCrossingSeifertCircleEquiv_inl_mk (x : Fin (4 * n)) :
    D.rotateCrossingSeifertCircleEquiv i (.inl ⟦x⟧) = .inl ⟦x⟧ := mkSeifertEquiv_inl_mk _ _ _ _ x

private theorem rotateCrossing_pair_iff :
    PairEquiv (D.rotateCrossingSeifertCircleEquiv i) (Equiv.refl _) := fun j u v ↦ by
  by_cases hji : j = i
  · subst hji
    have h0 : (D.rotateCrossing j).crossing j 0 = D.crossing j 1 := by simp [PDCode.crossing_apply]
    have h2 : (D.rotateCrossing j).crossing j 2 = D.crossing j (1 + 2) := by
      simp [PDCode.crossing_apply]
    simp only [Equiv.refl_apply, CrossingPair, h0, h2,
      ← rotateCrossingSeifertCircleEquiv_inl_mk D j (D.crossing j _),
      (D.rotateCrossingSeifertCircleEquiv j).apply_eq_iff_eq]
    exact seifertCircle_crossing_pair_iff D j 1 u v
  · have hc (k : Fin 4) : (D.rotateCrossing i).crossing j k = D.crossing j k := by
      simp [PDCode.crossing_apply, hji]
    simp only [Equiv.refl_apply, CrossingPair, hc,
      ← rotateCrossingSeifertCircleEquiv_inl_mk D i (D.crossing j _),
      (D.rotateCrossingSeifertCircleEquiv i).apply_eq_iff_eq]

/-- Rotating crossing `i` induces `D.seifertGraph ≃g (D.rotateCrossing i).seifertGraph`. -/
def rotateCrossingSeifertGraphIso : D.seifertGraph ≃g (D.rotateCrossing i).seifertGraph :=
  mkSeifertIso (D.rotateCrossingSeifertCircleEquiv i) (Equiv.refl _) (rotateCrossing_pair_iff D i)

/-- Rotating crossing `i` induces `D.posSeifertGraph ≃g (D.rotateCrossing i).posSeifertGraph`. -/
def rotateCrossingPosSeifertGraphIso : D.posSeifertGraph ≃g (D.rotateCrossing i).posSeifertGraph :=
  mkPosIso (D.rotateCrossingSeifertCircleEquiv i) (Equiv.refl _) (fun _ ↦ by simp)
    (rotateCrossing_pair_iff D i)

/-- Rotating crossing `i` induces `D.negSeifertGraph ≃g (D.rotateCrossing i).negSeifertGraph`. -/
def rotateCrossingNegSeifertGraphIso : D.negSeifertGraph ≃g (D.rotateCrossing i).negSeifertGraph :=
  mkNegIso (D.rotateCrossingSeifertCircleEquiv i) (Equiv.refl _) (fun _ ↦ by simp)
    (rotateCrossing_pair_iff D i)

@[simp] theorem seifertComponentCount_rotateCrossing :
    (D.rotateCrossing i).seifertComponentCount = D.seifertComponentCount :=
  (Nat.card_congr (D.rotateCrossingSeifertGraphIso i).connectedComponentEquiv).symm

@[simp] theorem posSeifertComponentCount_rotateCrossing :
    (D.rotateCrossing i).posSeifertComponentCount = D.posSeifertComponentCount :=
  (Nat.card_congr (D.rotateCrossingPosSeifertGraphIso i).connectedComponentEquiv).symm

@[simp] theorem negSeifertComponentCount_rotateCrossing :
    (D.rotateCrossing i).negSeifertComponentCount = D.negSeifertComponentCount :=
  (Nat.card_congr (D.rotateCrossingNegSeifertGraphIso i).connectedComponentEquiv).symm
end RotateCrossing

section DisjointUnion
variable (D : OrientedPDCode n) (E : OrientedPDCode m)
/-- Canonical bijection `(D.disjointUnion E).SeifertCircle ≃ D.SeifertCircle ⊕ E.SeifertCircle`. -/
def disjointUnionSeifertCircleEquiv :
    (D.disjointUnion E).SeifertCircle ≃ D.SeifertCircle ⊕ E.SeifertCircle :=
  ((mkSmoothingEquiv (D₁ := (D.disjointUnion E).toPDCode)
      (D₂ := D.toPDCode.disjointUnion E.toPDCode) (s₁ := (D.disjointUnion E).seifertState)
      (s₂ := (D.disjointUnion E).seifertState) (Equiv.refl _) (by simp [toPDCode_disjointUnion])
      (fun _ ↦ by simp [toPDCode_disjointUnion])
      (fun _ ↦ by simp [toPDCode_disjointUnion])).resolvedCircleCongr.trans
    (disjointUnionResolvedCircleEquiv D.toPDCode E.toPDCode
      (D.disjointUnion E).seifertState)).trans
    ((mkSmoothingEquiv (Equiv.refl _) rfl (fun _ ↦ rfl)
        (fun _ ↦ by rw [seifertState_disjointUnion_left]; rfl)).resolvedCircleCongr.sumCongr
      (mkSmoothingEquiv (Equiv.refl _) rfl (fun _ ↦ rfl)
        (fun _ ↦ by rw [seifertState_disjointUnion_right]; rfl)).resolvedCircleCongr)

@[simp] theorem disjointUnionSeifertCircleEquiv_inl_mk_inl (x : Fin (4 * n)) :
    D.disjointUnionSeifertCircleEquiv E
      (.inl ⟦disjointUnionHalfEdgeEquiv n m (.inl x)⟧) = .inl (.inl ⟦x⟧) := by
  simp [disjointUnionSeifertCircleEquiv, mkSmoothingEquiv]

@[simp] theorem disjointUnionSeifertCircleEquiv_inl_mk_inr (y : Fin (4 * m)) :
    D.disjointUnionSeifertCircleEquiv E
      (.inl ⟦disjointUnionHalfEdgeEquiv n m (.inr y)⟧) = .inr (.inl ⟦y⟧) := by
  simp [disjointUnionSeifertCircleEquiv, mkSmoothingEquiv]

private def mkDisjointUnionIso (P : ℤ → Prop) {GD : SimpleGraph D.SeifertCircle}
    {GE : SimpleGraph E.SeifertCircle} {GDE : SimpleGraph (D.disjointUnion E).SeifertCircle}
    (hD : ∀ u v, GD.Adj u v ↔ SignedAdj D P u v) (hE : ∀ u v, GE.Adj u v ↔ SignedAdj E P u v)
    (hDE : ∀ u v, GDE.Adj u v ↔ SignedAdj (D.disjointUnion E) P u v) : GDE ≃g (GD ⊕g GE) :=
  let e := D.disjointUnionSeifertCircleEquiv E
  ({ toEquiv := e.symm
     map_rel_iff' := fun {a b} ↦ by
       have hcast (i : Fin n) (k : Fin 4) : (.inl ⟦(D.disjointUnion E).crossing (Fin.castAdd m i) k⟧
           : (D.disjointUnion E).SeifertCircle) = e.symm (.inl (.inl ⟦D.crossing i k⟧)) := by
         rw [show (D.disjointUnion E).crossing (Fin.castAdd m i) k =
               disjointUnionHalfEdgeEquiv n m (.inl (D.crossing i k)) by
             simp [toPDCode_disjointUnion],
           e.symm_apply_eq.mpr (D.disjointUnionSeifertCircleEquiv_inl_mk_inl E _).symm]
       have hnat (i : Fin m) (k : Fin 4) : (.inl ⟦(D.disjointUnion E).crossing (Fin.natAdd n i) k⟧ :
           (D.disjointUnion E).SeifertCircle) = e.symm (.inr (.inl ⟦E.crossing i k⟧)) := by
         rw [show (D.disjointUnion E).crossing (Fin.natAdd n i) k =
               disjointUnionHalfEdgeEquiv n m (.inr (E.crossing i k)) by
             simp [toPDCode_disjointUnion],
           e.symm_apply_eq.mpr (D.disjointUnionSeifertCircleEquiv_inl_mk_inr E _).symm]
       rw [hDE, SignedAdj, e.symm.injective.ne_iff, ← finSumFinEquiv.exists_congr_right, Sum.exists]
       simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, CrossingPair,
         crossingSign_disjointUnion_castAdd, crossingSign_disjointUnion_natAdd, hcast, hnat,
         e.symm.apply_eq_iff_eq]
       rcases a with u | u <;> rcases b with v | v <;> simp [hD, hE, SignedAdj, CrossingPair] } :
    (GD ⊕g GE) ≃g GDE).symm

/-- `(D.disjointUnion E).seifertGraph ≃g D.seifertGraph ⊕g E.seifertGraph`. -/
def disjointUnionSeifertGraphIso :
    (D.disjointUnion E).seifertGraph ≃g (D.seifertGraph ⊕g E.seifertGraph) :=
  mkDisjointUnionIso D E (fun _ ↦ True) (seifertGraph_adj_true _) (seifertGraph_adj_true _)
    (seifertGraph_adj_true _)

/-- `(D.disjointUnion E).posSeifertGraph ≃g D.posSeifertGraph ⊕g E.posSeifertGraph`. -/
def disjointUnionPosSeifertGraphIso :
    (D.disjointUnion E).posSeifertGraph ≃g (D.posSeifertGraph ⊕g E.posSeifertGraph) :=
  mkDisjointUnionIso D E (· = 1) (fun _ _ ↦ posSeifertGraph_adj _)
    (fun _ _ ↦ posSeifertGraph_adj _) (fun _ _ ↦ posSeifertGraph_adj _)

/-- `(D.disjointUnion E).negSeifertGraph ≃g D.negSeifertGraph ⊕g E.negSeifertGraph`. -/
def disjointUnionNegSeifertGraphIso :
    (D.disjointUnion E).negSeifertGraph ≃g (D.negSeifertGraph ⊕g E.negSeifertGraph) :=
  mkDisjointUnionIso D E (· = -1) (fun _ _ ↦ negSeifertGraph_adj _)
    (fun _ _ ↦ negSeifertGraph_adj _) (fun _ _ ↦ negSeifertGraph_adj _)

private theorem natCard_sum_of_iso {V₁ V₂ V₃ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} (e : G₃ ≃g (G₁ ⊕g G₂)) :
    Nat.card G₃.ConnectedComponent =
      Nat.card G₁.ConnectedComponent + Nat.card G₂.ConnectedComponent := by
  rw [Nat.card_congr e.connectedComponentEquiv, SimpleGraph.natCard_connectedComponent_sum]

@[simp] theorem seifertComponentCount_disjointUnion :
    (D.disjointUnion E).seifertComponentCount =
      D.seifertComponentCount + E.seifertComponentCount :=
  natCard_sum_of_iso (D.disjointUnionSeifertGraphIso E)

@[simp] theorem posSeifertComponentCount_disjointUnion :
    (D.disjointUnion E).posSeifertComponentCount =
      D.posSeifertComponentCount + E.posSeifertComponentCount :=
  natCard_sum_of_iso (D.disjointUnionPosSeifertGraphIso E)

@[simp] theorem negSeifertComponentCount_disjointUnion :
    (D.disjointUnion E).negSeifertComponentCount =
      D.negSeifertComponentCount + E.negSeifertComponentCount :=
  natCard_sum_of_iso (D.disjointUnionNegSeifertGraphIso E)
end DisjointUnion
end Symmetries

section Benchmarks

private theorem empty_crossingless : empty.toPDCode.crossinglessComponentCount = 0 := by
  rw [← empty.card_crossinglessComponents]; simp

private theorem unknot_crossingless (o : Bool) :
    (unknot o).toPDCode.crossinglessComponentCount = 1 := by
  rw [← (unknot o).card_crossinglessComponents]; simp

@[simp] theorem seifertCircleCount_empty : empty.seifertCircleCount = 0 :=
  empty.seifertCircleCount_eq_crossinglessComponentCount.trans empty_crossingless

@[simp] theorem seifertComponentCount_empty : empty.seifertComponentCount = 0 :=
  empty.seifertComponentCount_eq_crossinglessComponentCount.trans empty_crossingless

@[simp] theorem posSeifertComponentCount_empty : empty.posSeifertComponentCount = 0 :=
  empty.posSeifertComponentCount_eq_crossinglessComponentCount.trans empty_crossingless

@[simp] theorem negSeifertComponentCount_empty : empty.negSeifertComponentCount = 0 :=
  empty.negSeifertComponentCount_eq_crossinglessComponentCount.trans empty_crossingless

@[simp] theorem seifertCircleCount_unknot (o : Bool) : (unknot o).seifertCircleCount = 1 :=
  (unknot o).seifertCircleCount_eq_crossinglessComponentCount.trans (unknot_crossingless o)

@[simp] theorem seifertComponentCount_unknot (o : Bool) : (unknot o).seifertComponentCount = 1 :=
  (unknot o).seifertComponentCount_eq_crossinglessComponentCount.trans (unknot_crossingless o)

@[simp] theorem posSeifertComponentCount_unknot (o : Bool) :
    (unknot o).posSeifertComponentCount = 1 :=
  (unknot o).posSeifertComponentCount_eq_crossinglessComponentCount.trans (unknot_crossingless o)

@[simp] theorem negSeifertComponentCount_unknot (o : Bool) :
    (unknot o).negSeifertComponentCount = 1 :=
  (unknot o).negSeifertComponentCount_eq_crossinglessComponentCount.trans (unknot_crossingless o)

private theorem seifertState_positiveKink : positiveKink.seifertState = fun _ ↦ true := by
  funext i; rw [seifertState_eq_true_iff]; exact crossingSign_positiveKink i

@[simp] theorem seifertCircleCount_positiveKink : positiveKink.seifertCircleCount = 2 := by
  rw [seifertCircleCount_def, seifertState_positiveKink, toPDCode_positiveKink]
  exact PDCode.stateLoopCount_kink_true

/-- The Seifert graph of `positiveKink` is connected. -/
theorem connected_seifertGraph_positiveKink : positiveKink.seifertGraph.Connected := by
  have : Nonempty positiveKink.SeifertCircle := ⟨.inl ⟦positiveKink.crossing 0 0⟧⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach (w : positiveKink.SeifertCircle) :
      positiveKink.seifertGraph.Reachable (.inl ⟦positiveKink.crossing 0 0⟧) w := by
    rcases w with w | j
    · induction w using Quotient.inductionOn with
      | _ x =>
        obtain ⟨⟨i, k⟩, hik⟩ := (crossingSlotEquiv 1).surjective (positiveKink.halfEdge.symm x)
        rw [show x = positiveKink.crossing i k by rw [crossing_apply, hik, Equiv.apply_symm_apply]]
        fin_cases i
        rcases crossingCircle_slot_eq_zero_or_two positiveKink 0 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h3] <;>
          first | exact .refl _ | exact positiveKink.seifertGraph_reachable_crossing 0
    · exact Fin.elim0 (j.cast (by simp))
  exact (hreach u).symm.trans (hreach v)

@[simp] theorem seifertComponentCount_positiveKink : positiveKink.seifertComponentCount = 1 :=
  positiveKink.seifertComponentCount_eq_one_iff.mpr connected_seifertGraph_positiveKink

@[simp] theorem posSeifertComponentCount_positiveKink : positiveKink.posSeifertComponentCount = 1 :=
  (positiveKink.posSeifertComponentCount_eq_seifertComponentCount_of_all_pos
    crossingSign_positiveKink).trans seifertComponentCount_positiveKink

@[simp] theorem negSeifertComponentCount_positiveKink : positiveKink.negSeifertComponentCount = 2 :=
  (positiveKink.negSeifertComponentCount_eq_seifertCircleCount_of_all_pos
    crossingSign_positiveKink).trans seifertCircleCount_positiveKink

/-- The negative kink `positiveKink.mirror` has `s = 2`, `O = 1`, `O_+ = 2`, and `O_- = 1`. -/
theorem seifertCounts_mirror_positiveKink :
    positiveKink.mirror.seifertCircleCount = 2 ∧ positiveKink.mirror.seifertComponentCount = 1 ∧
      positiveKink.mirror.posSeifertComponentCount = 2 ∧
      positiveKink.mirror.negSeifertComponentCount = 1 := by simp

/-- `positiveKink.disjointUnion positiveKink.mirror` witnesses strict inequalities
$O(D) < O_+(D) < s(D)$ and $O(D) < O_-(D) < s(D)$ simultaneously ($2 < 3 < 4$). -/
theorem seifertComponentCount_strict_witness :
    let D := positiveKink.disjointUnion positiveKink.mirror
    D.seifertComponentCount = 2 ∧ D.posSeifertComponentCount = 3 ∧
      D.negSeifertComponentCount = 3 ∧ D.seifertCircleCount = 4 := by simp

private abbrev TrefoilC :=
  rightHandedTrefoilPDCode.CrossingCircle rightHandedTrefoilPDCode.seifertState

private theorem trefoil_crossing (j : Fin 3) (k : Fin 4) :
    rightHandedTrefoilPDCode.crossing j k = crossingSlotEquiv 3 (j, k) := by
  rw [crossing_apply, rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply]

private theorem trefoil_smoothChoice (i : Fin 3) :
    rightHandedTrefoilPDCode.toPDCode.smoothingChoice rightHandedTrefoilPDCode.seifertState i =
      false := by
  rw [smoothingChoice_seifertState, trefoil_crossing, trefoil_crossing,
    rightHandedTrefoilPDCode_orientation_crossing, rightHandedTrefoilPDCode_orientation_crossing]
  decide

private theorem trefoil_color_inv {x y : Fin (4 * 3)}
    (h : rightHandedTrefoilPDCode.toPDCode.CircleStep rightHandedTrefoilPDCode.seifertState x y) :
    decide (x.val % 4 = 1 ∨ x.val % 4 = 2) = decide (y.val % 4 = 1 ∨ y.val % 4 = 2) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 3).surjective x
  rcases h with rfl | rfl
  · rw [rightHandedTrefoilPDCode_edgePair_apply, crossingSlotEquiv_apply_val_mod_four,
      crossingSlotEquiv_apply_val_mod_four]; fin_cases i <;> fin_cases s <;> simp
  · have h1 := smoothingTurn_crossing rightHandedTrefoilPDCode.toPDCode
      (rightHandedTrefoilPDCode.toPDCode.smoothingChoice rightHandedTrefoilPDCode.seifertState) i s
    rw [trefoil_crossing, rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply,
      trefoil_smoothChoice] at h1
    rw [h1, crossingSlotEquiv_apply_val_mod_four, crossingSlotEquiv_apply_val_mod_four]
    fin_cases s <;> simp only [slotSmoothing_false] <;> decide

private theorem trefoil_mk_eq (i : Fin 3) (s : Fin 4) :
    (⟦rightHandedTrefoilPDCode.crossing i s⟧ : TrefoilC) =
      if s = 1 ∨ s = 2 then ⟦rightHandedTrefoilPDCode.crossing 0 2⟧
      else ⟦rightHandedTrefoilPDCode.crossing 0 0⟧ := by
  have he (j₁ j₂ : Fin 3) (k₁ k₂ : Fin 4) (h : rightHandedTrefoilArcPair.val (j₁, k₁) = (j₂, k₂)) :
      (⟦crossingSlotEquiv 3 (j₂, k₂)⟧ : TrefoilC) = ⟦crossingSlotEquiv 3 (j₁, k₁)⟧ := by
    rw [← h, ← rightHandedTrefoilPDCode_edgePair_apply]; exact CrossingCircle.mk_edgePair _
  have hs (j : Fin 3) (k : Fin 4) :
      (⟦crossingSlotEquiv 3 (j, slotSmoothing false k)⟧ : TrefoilC) =
        ⟦crossingSlotEquiv 3 (j, k)⟧ := by
    simpa [trefoil_crossing, trefoil_smoothChoice] using
      CrossingCircle.mk_crossing_slotSmoothing (D := rightHandedTrefoilPDCode.toPDCode)
        (s := rightHandedTrefoilPDCode.seifertState) j k
  have h03 : (⟦crossingSlotEquiv 3 (0, 3)⟧ : TrefoilC) = ⟦crossingSlotEquiv 3 (0, 0)⟧ :=
    sF0 ▸ hs 0 0
  have h10 := (he 0 1 3 0 (by simp)).trans h03; have h13 := (sF0 ▸ hs 1 0).trans h10
  have h20 := (he 1 2 3 0 (by simp)).trans h13; have h23 := (sF0 ▸ hs 2 0).trans h20
  have h11 : (⟦crossingSlotEquiv 3 (1, 1)⟧ : TrefoilC) = ⟦crossingSlotEquiv 3 (0, 2)⟧ :=
    he 0 1 2 1 (by simp)
  have h12 := (sF1 ▸ hs 1 1).trans h11; have h21 := (he 1 2 2 1 (by simp)).trans h12
  have h22 := (sF1 ▸ hs 2 1).trans h21; have h01 := (he 2 0 2 1 (by simp)).trans h22
  simp only [trefoil_crossing]
  fin_cases i <;> fin_cases s <;> simp [h03, h10, h13, h20, h23, h11, h12, h21, h22, h01]

private def trefoilSeifertCircleEquivBool : rightHandedTrefoilPDCode.SeifertCircle ≃ Bool where
  toFun := Sum.elim
    (Quotient.lift (fun x : Fin (4 * 3) ↦ decide (x.val % 4 = 1 ∨ x.val % 4 = 2)) fun _ _ h ↦ by
      induction h with
      | rel _ _ hr => exact trefoil_color_inv hr | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
    (fun j ↦ Fin.elim0 (j.cast rightHandedTrefoilPDCode_crossinglessComponentCount))
  invFun b := if b then .inl ⟦rightHandedTrefoilPDCode.crossing 0 2⟧
    else .inl ⟦rightHandedTrefoilPDCode.crossing 0 0⟧
  left_inv c := by
    rcases c with c | j
    · induction c using Quotient.inductionOn with
      | _ x =>
        obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 3).surjective x
        simp only [Sum.elim_inl, Quotient.lift_mk, crossingSlotEquiv_apply_val_mod_four]
        rw [← trefoil_crossing, trefoil_mk_eq i s]; fin_cases s <;> simp
    · exact Fin.elim0 (j.cast rightHandedTrefoilPDCode_crossinglessComponentCount)
  right_inv b := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Quotient.lift_mk,
      trefoil_crossing, crossingSlotEquiv_apply_val_mod_four] <;> decide

@[simp] theorem seifertCircleCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.seifertCircleCount = 2 := by
  rw [seifertCircleCount_eq_card, Fintype.card_congr trefoilSeifertCircleEquivBool]
  exact Fintype.card_bool

/-- The Seifert graph of the right-handed trefoil is connected. -/
theorem connected_seifertGraph_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.seifertGraph.Connected := by
  have : Nonempty rightHandedTrefoilPDCode.SeifertCircle :=
    ⟨.inl ⟦rightHandedTrefoilPDCode.crossing 0 0⟧⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach (w : rightHandedTrefoilPDCode.SeifertCircle) :
      rightHandedTrefoilPDCode.seifertGraph.Reachable
        (.inl ⟦rightHandedTrefoilPDCode.crossing 0 0⟧) w := by
    have hw := trefoilSeifertCircleEquivBool.symm_apply_apply w
    cases hb : trefoilSeifertCircleEquivBool w <;> rw [hb] at hw
    · exact hw ▸ SimpleGraph.Reachable.refl _
    · exact hw ▸ rightHandedTrefoilPDCode.seifertGraph_reachable_crossing 0
  exact (hreach u).symm.trans (hreach v)

@[simp] theorem seifertComponentCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.seifertComponentCount = 1 :=
  rightHandedTrefoilPDCode.seifertComponentCount_eq_one_iff.mpr
    connected_seifertGraph_rightHandedTrefoilPDCode

@[simp] theorem posSeifertComponentCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.posSeifertComponentCount = 1 :=
  (rightHandedTrefoilPDCode.posSeifertComponentCount_eq_seifertComponentCount_of_all_pos
    rightHandedTrefoilPDCode_crossingSign).trans seifertComponentCount_rightHandedTrefoilPDCode

@[simp] theorem negSeifertComponentCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.negSeifertComponentCount = 2 :=
  (rightHandedTrefoilPDCode.negSeifertComponentCount_eq_seifertCircleCount_of_all_pos
    rightHandedTrefoilPDCode_crossingSign).trans seifertCircleCount_rightHandedTrefoilPDCode

/-- The left-handed trefoil `rightHandedTrefoilPDCode.mirror` has `s = 2`, `O = 1`, `O_+ = 2`, and
`O_- = 1`. -/
theorem seifertCounts_mirror_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.mirror.seifertCircleCount = 2 ∧
      rightHandedTrefoilPDCode.mirror.seifertComponentCount = 1 ∧
      rightHandedTrefoilPDCode.mirror.posSeifertComponentCount = 2 ∧
      rightHandedTrefoilPDCode.mirror.negSeifertComponentCount = 1 := by simp

/-- The right-handed trefoil witnesses `O_+(T_{2,3}) ≠ O_-(T_{2,3})` ($1 \neq 2$). -/
theorem posSeifertComponentCount_ne_negSeifertComponentCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.posSeifertComponentCount ≠
      rightHandedTrefoilPDCode.negSeifertComponentCount := by simp

end Benchmarks
end OrientedPDCode
end TauCeti
