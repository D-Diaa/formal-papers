/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.BlockCutPath
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Cyclic Snakes, Variable Cyclic Snakes, and Canonical Inductive Model

Universe-polymorphic structural theory of uniform cyclic snakes ($kC_n$) and variable cyclic
snakes on canonical `SimpleGraph` and `blockCutGraph` carriers under standard Lean axioms,
without convenience finiteness typeclasses on the ambient vertex type.

## Main declarations

- **Intrinsic cyclic snake and variable cyclic snake predicates**:
  `SimpleGraph.IsCyclicSnake`, `SimpleGraph.IsVariableCyclicSnake`,
  `SimpleGraph.IsVariableCyclicSnakeWithString`, `SimpleGraph.IsCyclicSnakeWithString`,
  `SimpleGraph.IsLinearCyclicSnake`, `SimpleGraph.IsEvenCyclicSnake`,
  `SimpleGraph.isLinearCyclicSnake_iff_forall_isBlock_dist`,
  `SimpleGraph.IsVariableCyclicSnake.edgeSet_ncard_eq`,
  `SimpleGraph.IsCyclicSnake.edgeSet_ncard_eq`.
- **Canonical recursive construction and existence**:
  `SimpleGraph.VariableSnakeCarrier`, `SimpleGraph.CyclicSnakeCarrier`,
  `SimpleGraph.variableSnakeAttachVertex`, `SimpleGraph.variableCyclicSnake`,
  `SimpleGraph.variableCyclicSnakeSuccIso`, `SimpleGraph.cyclicSnake`,
  `SimpleGraph.cyclicSnakeIsoVariable`, `SimpleGraph.cyclicSnakeSuccIso`,
  `SimpleGraph.variableSnakeBaseEmb`, `SimpleGraph.cyclicSnakeBaseEmb`,
  `SimpleGraph.variableSnakeFirstBlock`, `SimpleGraph.cyclicSnakeFirstBlock`,
  `SimpleGraph.variableSnakeLastBlock`, `SimpleGraph.variableSnakeLastCut`,
  `SimpleGraph.isVariableCyclicSnakeWithString_variableCyclicSnake`,
  `SimpleGraph.isVariableCyclicSnake_variableCyclicSnake`,
  `SimpleGraph.isCyclicSnakeWithString_cyclicSnake`,
  `SimpleGraph.isCyclicSnake_cyclicSnake`.
-/

public section

namespace SimpleGraph

open Set

/-! ### 1. Intrinsic Predicates for Cyclic Snakes and Variable Cyclic Snakes -/

section Predicates

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is a **`(k, n)`-cyclic snake** ($kC_n$, with `k ≥ 1` and `n ≥ 3`) if `G`
is connected, its block-cut graph is isomorphic to `pathGraph (2 * k - 1)`, and every block of
`G` induces `cycleGraph n`. -/
def IsCyclicSnake (G : SimpleGraph V) (k n : ℕ) : Prop :=
  G.Connected ∧ 1 ≤ k ∧ 3 ≤ n ∧ Nonempty (pathGraph (2 * k - 1) ≃g G.blockCutGraph) ∧
    ∀ B, G.IsBlock B → Nonempty (G.induce B ≃g cycleGraph n)

theorem isCyclicSnake_def (G : SimpleGraph V) (k n : ℕ) :
    G.IsCyclicSnake k n = (G.Connected ∧ 1 ≤ k ∧ 3 ≤ n ∧
      Nonempty (pathGraph (2 * k - 1) ≃g G.blockCutGraph) ∧
      ∀ B, G.IsBlock B → Nonempty (G.induce B ≃g cycleGraph n)) := by rfl

@[simp] theorem isCyclicSnake_iff {k n : ℕ} :
    G.IsCyclicSnake k n ↔ G.Connected ∧ 1 ≤ k ∧ 3 ≤ n ∧
      Nonempty (pathGraph (2 * k - 1) ≃g G.blockCutGraph) ∧
      ∀ B, G.IsBlock B → Nonempty (G.induce B ≃g cycleGraph n) := Iff.rfl

theorem IsCyclicSnake.one_le {k n : ℕ} (h : G.IsCyclicSnake k n) : 1 ≤ k :=
  (isCyclicSnake_iff.mp h).2.1

theorem IsCyclicSnake.three_le {k n : ℕ} (h : G.IsCyclicSnake k n) : 3 ≤ n :=
  (isCyclicSnake_iff.mp h).2.2.1

/-- Every `(k, n)`-cyclic snake is an `n`-uniform cactus. -/
theorem IsCyclicSnake.isUniformCactus {k n : ℕ} (h : G.IsCyclicSnake k n) :
    G.IsUniformCactus n := by
  obtain ⟨hconn, -, hn, -, hB⟩ := isCyclicSnake_iff.mp h; exact ⟨hn, hconn, hB⟩

/-- Every `(k, n)`-cyclic snake is a cactus graph. -/
theorem IsCyclicSnake.isCactus {k n : ℕ} (h : G.IsCyclicSnake k n) : G.IsCactus :=
  h.isUniformCactus.isCactus

/-- Every `(k, n)`-cyclic snake has `k` blocks. -/
theorem IsCyclicSnake.blockCount_eq {k n : ℕ} (h : G.IsCyclicSnake k n) : G.blockCount = k := by
  obtain ⟨-, -, hn, ⟨φ⟩, hB⟩ := isCyclicSnake_iff.mp h
  exact blockCount_eq_of_blockCutGraph_iso_pathGraph φ
    (isBlock_finite_of_iso_cycleGraph fun B hBb ↦ ⟨n, hn, hB B hBb⟩)

/-- A simple graph `G` is a **variable cyclic snake** with `k ≥ 1` blocks of cycle lengths
`m : Fin k → ℕ` (`m t ≥ 3`) if `G` is connected, every block is a cycle block, and there exists
`φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph` whose `t`-th block induces `cycleGraph (m t)`. -/
def IsVariableCyclicSnake (G : SimpleGraph V) (k : ℕ) (m : Fin k → ℕ) : Prop :=
  G.Connected ∧ 1 ≤ k ∧ (∀ t : Fin k, 3 ≤ m t) ∧
    (∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) ∧
    ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
      ∀ (t : Fin k) (B : G.BlockVertex),
        φ ⟨2 * t.val, by omega⟩ = .inl B → Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t))

theorem isVariableCyclicSnake_def (G : SimpleGraph V) (k : ℕ) (m : Fin k → ℕ) :
    G.IsVariableCyclicSnake k m = (G.Connected ∧ 1 ≤ k ∧ (∀ t : Fin k, 3 ≤ m t) ∧
      (∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) ∧
      ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
        ∀ (t : Fin k) (B : G.BlockVertex), φ ⟨2 * t.val, by omega⟩ = .inl B →
          Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t))) := by rfl

@[simp] theorem isVariableCyclicSnake_iff {k : ℕ} {m : Fin k → ℕ} :
    G.IsVariableCyclicSnake k m ↔ G.Connected ∧ 1 ≤ k ∧ (∀ t : Fin k, 3 ≤ m t) ∧
      (∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) ∧
      ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
        ∀ (t : Fin k) (B : G.BlockVertex), φ ⟨2 * t.val, by omega⟩ = .inl B →
          Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t)) := Iff.rfl

private lemma isVariableCyclicSnake_of_iso (e : G ≃g H) {k : ℕ} {m : Fin k → ℕ}
    (h : G.IsVariableCyclicSnake k m) : H.IsVariableCyclicSnake k m := by
  obtain ⟨hconn, hk, hm, hB, φ, hφ⟩ := isVariableCyclicSnake_iff.mp h
  refine isVariableCyclicSnake_iff.mpr
    ⟨e.connected_iff.mp hconn, hk, hm, fun C hC ↦ ?_, φ.trans e.blockCutGraphIso, ?_⟩
  · obtain ⟨n, hn, ⟨ψ⟩⟩ := hB (e.symm '' C) ((e.symm.isBlock_image_iff (B := C)).mpr hC)
    exact ⟨n, hn, ⟨(e.symm.induce e.symm.injective.injOn.bijOn_image).trans ψ⟩⟩
  · intro t C hC
    have hC' := congrArg e.blockCutGraphIso.symm hC
    rw [RelIso.trans_apply, RelIso.symm_apply_apply, Iso.blockCutGraphIso_symm_apply_inl] at hC'
    obtain ⟨ψ⟩ := hφ t _ hC'
    exact ⟨(e.symm.induce e.symm.injective.injOn.bijOn_image).trans ψ⟩

/-- `IsVariableCyclicSnake` is invariant under graph isomorphism. -/
theorem Iso.isVariableCyclicSnake_iff (e : G ≃g H) {k : ℕ} {m : Fin k → ℕ} :
    H.IsVariableCyclicSnake k m ↔ G.IsVariableCyclicSnake k m :=
  ⟨isVariableCyclicSnake_of_iso e.symm, isVariableCyclicSnake_of_iso e⟩

/-- A uniform `(k, n)`-cyclic snake is precisely a variable cyclic snake with constant cycle-size
tuple `fun _ ↦ n`. -/
theorem isCyclicSnake_iff_isVariableCyclicSnake {k n : ℕ} :
    G.IsCyclicSnake k n ↔ G.IsVariableCyclicSnake k (fun _ ↦ n) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hconn, hk, hn, ⟨φ⟩, hB⟩ := isCyclicSnake_iff.mp h
    exact isVariableCyclicSnake_iff.mpr
      ⟨hconn, hk, fun _ ↦ hn, fun B hBb ↦ ⟨n, hn, hB B hBb⟩, φ, fun _ B _ ↦ hB B.1 B.2⟩
  · obtain ⟨hconn, hk, hm, hB, φ, hφ⟩ := isVariableCyclicSnake_iff.mp h
    have hfin := isBlock_finite_of_iso_cycleGraph hB
    refine isCyclicSnake_iff.mpr ⟨hconn, hk, hm ⟨0, hk⟩, ⟨φ⟩, fun B hBb ↦ ?_⟩
    let t := (blockAlongPathEquiv φ hfin).symm ⟨B, hBb⟩
    have ht : blockAlongPath φ hfin t = ⟨B, hBb⟩ :=
      (blockAlongPathEquiv_apply φ hfin t).symm.trans
        ((blockAlongPathEquiv φ hfin).apply_symm_apply ⟨B, hBb⟩)
    exact hφ t ⟨B, hBb⟩ ((blockAlongPath_spec φ hfin t).trans (congrArg Sum.inl ht))

/-- `IsCyclicSnake` is invariant under graph isomorphism. -/
theorem Iso.isCyclicSnake_iff (e : G ≃g H) {k n : ℕ} :
    H.IsCyclicSnake k n ↔ G.IsCyclicSnake k n := by
  rw [isCyclicSnake_iff_isVariableCyclicSnake, isCyclicSnake_iff_isVariableCyclicSnake,
    e.isVariableCyclicSnake_iff]

/-- Every variable cyclic snake is a cactus graph. -/
theorem IsVariableCyclicSnake.isCactus {k : ℕ} {m : Fin k → ℕ}
    (h : G.IsVariableCyclicSnake k m) : G.IsCactus := by
  obtain ⟨hconn, -, -, hB, -, -⟩ := isVariableCyclicSnake_iff.mp h
  exact ⟨hconn, fun B hBb ↦ Or.inr (Or.inr ⟨hBb, hB B hBb⟩)⟩

/-- Every variable cyclic snake with parameters `(k, m)` has `k` blocks. -/
theorem IsVariableCyclicSnake.blockCount_eq {k : ℕ} {m : Fin k → ℕ}
    (h : G.IsVariableCyclicSnake k m) : G.blockCount = k := by
  obtain ⟨-, -, -, hB, φ, -⟩ := isVariableCyclicSnake_iff.mp h
  exact blockCount_eq_of_blockCutGraph_iso_pathGraph φ (isBlock_finite_of_iso_cycleGraph hB)

private lemma iso_edgeSet_ncard {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map e '' G₁.edgeSet = G₂.edgeSet := by
    ext z; induction z using Sym2.ind with | _ u w =>
    simp only [mem_image, mem_edgeSet]
    refine ⟨?_, fun huw ↦ ⟨s(e.symm u, e.symm w), e.symm.map_adj_iff.mpr huw, by simp⟩⟩
    rintro ⟨s, hs, hse⟩; induction s using Sym2.ind with | _ a b =>
    rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.map_adj_iff.mpr hs
    · exact (e.map_adj_iff.mpr hs).symm
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma ncard_iUnion_fin_disjoint {α : Type*} [Finite α] :
    ∀ (k : ℕ) (E : Fin k → Set α), (∀ s t, s ≠ t → Disjoint (E s) (E t)) →
      (⋃ t : Fin k, E t).ncard = ∑ t : Fin k, (E t).ncard
  | 0, _, _ => by simp
  | k + 1, E, hdisj => by
    have hunion : (⋃ t : Fin (k + 1), E t) = (⋃ t : Fin k, E t.castSucc) ∪ E (Fin.last k) := by
      ext x; simp only [mem_iUnion, mem_union]
      exact ⟨fun ⟨t, hxt⟩ ↦ (Fin.eq_castSucc_or_eq_last t).elim
        (fun ⟨s, hs⟩ ↦ Or.inl ⟨s, hs ▸ hxt⟩) (fun hl ↦ Or.inr (hl ▸ hxt)),
        fun h ↦ h.elim (fun ⟨s, hs⟩ ↦ ⟨s.castSucc, hs⟩) (fun hl ↦ ⟨Fin.last k, hl⟩)⟩
    have hd : Disjoint (⋃ t : Fin k, E t.castSucc) (E (Fin.last k)) :=
      Set.disjoint_iUnion_left.mpr fun s ↦ hdisj _ _ (Fin.castSucc_ne_last s)
    rw [hunion, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
      ncard_iUnion_fin_disjoint k _ (fun _ _ hst ↦ hdisj _ _ (Fin.castSucc_inj.not.mpr hst)),
      Fin.sum_univ_castSucc]

/-- The edge count of a variable cyclic snake with cycle sizes `m` equals `∑ t : Fin k, m t`. -/
theorem IsVariableCyclicSnake.edgeSet_ncard_eq {k : ℕ} {m : Fin k → ℕ}
    (h : G.IsVariableCyclicSnake k m) : G.edgeSet.ncard = ∑ t : Fin k, m t := by
  obtain ⟨-, -, hm, hB, φ, hφ⟩ := isVariableCyclicSnake_iff.mp h
  have : Finite V := finite_of_blockCutGraph_iso_pathGraph ⟨φ⟩ hB
  have hfin := isBlock_finite_of_iso_cycleGraph hB
  let E : Fin k → Set (Sym2 V) := fun t ↦
    Sym2.map (Subtype.val : ↥(blockAlongPath φ hfin t : Set V) → V) ''
      (G.induce (blockAlongPath φ hfin t : Set V)).edgeSet
  have hcov : G.edgeSet = ⋃ t : Fin k, E t := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [E, mem_edgeSet, mem_iUnion, mem_image]
    refine ⟨fun huv ↦ ?_, fun ⟨_, s, hs, hse⟩ ↦ ?_⟩
    · obtain ⟨B, hBb, huvB⟩ := huv.exists_isBlock_superset_pair
      let t := (blockAlongPathEquiv φ hfin).symm ⟨B, hBb⟩
      have ht : (blockAlongPath φ hfin t : Set V) = B :=
        congrArg Subtype.val ((blockAlongPathEquiv_apply φ hfin t).symm.trans
          ((blockAlongPathEquiv φ hfin).apply_symm_apply ⟨B, hBb⟩))
      exact ⟨t, s(⟨u, ht.symm ▸ huvB (by simp)⟩, ⟨v, ht.symm ▸ huvB (by simp)⟩), huv, rfl⟩
    · induction s using Sym2.ind with | _ a b =>
      change s(a.1, b.1) = s(u, v) at hse
      rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hs; exact hs.symm]
  have hdisj : ∀ s t, s ≠ t → Disjoint (E s) (E t) := by
    intro s t hst; rw [Set.disjoint_left]; rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, -, heq⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    change s(c.1, d.1) = s(a.1, b.1) at heq
    have haT : a.1 ∈ (blockAlongPath φ hfin t : Set V) := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨-, h2⟩ <;> [exact h1 ▸ c.2; exact h2 ▸ d.2]
    have hbT : b.1 ∈ (blockAlongPath φ hfin t : Set V) := by
      rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩ <;> [exact h2 ▸ d.2; exact h1 ▸ c.2]
    have heq_blk : blockAlongPathEquiv φ hfin s = blockAlongPathEquiv φ hfin t := by
      rw [blockAlongPathEquiv_apply, blockAlongPathEquiv_apply]
      exact Subtype.ext ((blockAlongPath φ hfin s).2.eq_of_adj_mem (blockAlongPath φ hfin t).2
        (G.mem_edgeSet.mp he₁) a.2 b.2 haT hbT)
    exact hst ((blockAlongPathEquiv φ hfin).injective heq_blk)
  rw [hcov, ncard_iUnion_fin_disjoint k E hdisj]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  obtain ⟨ψ⟩ := hφ t (blockAlongPath φ hfin t) (blockAlongPath_spec φ hfin t)
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    iso_edgeSet_ncard ψ, cycleGraph_edgeSet_ncard (hm t)]

/-- Every `(k, n)`-cyclic snake has `k * n` edges. -/
theorem IsCyclicSnake.edgeSet_ncard_eq {k n : ℕ} (h : G.IsCyclicSnake k n) :
    G.edgeSet.ncard = k * n := by
  rw [(isCyclicSnake_iff_isVariableCyclicSnake.mp h).edgeSet_ncard_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A simple graph `G` is a **variable cyclic snake with string** `d : Fin (k - 2) → ℕ` and
cycle lengths `m : Fin k → ℕ` if `φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph` witnesses both
the cycle lengths `m t` and the consecutive cut-vertex distances `d i`. -/
def IsVariableCyclicSnakeWithString (G : SimpleGraph V) (k : ℕ) (m : Fin k → ℕ)
    (d : Fin (k - 2) → ℕ) : Prop :=
  G.Connected ∧ 1 ≤ k ∧ (∀ t : Fin k, 3 ≤ m t) ∧
    (∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) ∧
    ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
      (∀ (t : Fin k) (B : G.BlockVertex), φ ⟨2 * t.val, by omega⟩ = .inl B →
        Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t))) ∧
      ∀ (i : Fin (k - 2)) (c₁ c₂ : G.CutVertex), φ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
        φ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ → G.dist (c₁ : V) (c₂ : V) = d i

theorem isVariableCyclicSnakeWithString_def (G : SimpleGraph V) (k : ℕ) (m : Fin k → ℕ)
    (d : Fin (k - 2) → ℕ) :
    G.IsVariableCyclicSnakeWithString k m d = (G.Connected ∧ 1 ≤ k ∧ (∀ t : Fin k, 3 ≤ m t) ∧
      (∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) ∧
      ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
        (∀ (t : Fin k) (B : G.BlockVertex), φ ⟨2 * t.val, by omega⟩ = .inl B →
          Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t))) ∧
        ∀ (i : Fin (k - 2)) (c₁ c₂ : G.CutVertex), φ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
          φ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ → G.dist (c₁ : V) (c₂ : V) = d i) := by
  rfl

@[simp] theorem isVariableCyclicSnakeWithString_iff {k : ℕ} {m : Fin k → ℕ}
    {d : Fin (k - 2) → ℕ} :
    G.IsVariableCyclicSnakeWithString k m d ↔ G.Connected ∧ 1 ≤ k ∧ (∀ t : Fin k, 3 ≤ m t) ∧
      (∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) ∧
      ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
        (∀ (t : Fin k) (B : G.BlockVertex), φ ⟨2 * t.val, by omega⟩ = .inl B →
          Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t))) ∧
        ∀ (i : Fin (k - 2)) (c₁ c₂ : G.CutVertex), φ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
          φ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ →
            G.dist (c₁ : V) (c₂ : V) = d i := Iff.rfl

private lemma isVariableCyclicSnakeWithString_of_iso (e : G ≃g H) {k : ℕ} {m : Fin k → ℕ}
    {d : Fin (k - 2) → ℕ} (h : G.IsVariableCyclicSnakeWithString k m d) :
    H.IsVariableCyclicSnakeWithString k m d := by
  obtain ⟨hconn, hk, hm, hB, φ, hφB, hφd⟩ := isVariableCyclicSnakeWithString_iff.mp h
  refine isVariableCyclicSnakeWithString_iff.mpr
    ⟨e.connected_iff.mp hconn, hk, hm, fun C hC ↦ ?_, φ.trans e.blockCutGraphIso, ?_, ?_⟩
  · obtain ⟨n, hn, ⟨ψ⟩⟩ := hB (e.symm '' C) ((e.symm.isBlock_image_iff (B := C)).mpr hC)
    exact ⟨n, hn, ⟨(e.symm.induce e.symm.injective.injOn.bijOn_image).trans ψ⟩⟩
  · intro t C hC
    have hC' := congrArg e.blockCutGraphIso.symm hC
    rw [RelIso.trans_apply, RelIso.symm_apply_apply, Iso.blockCutGraphIso_symm_apply_inl] at hC'
    obtain ⟨ψ⟩ := hφB t _ hC'
    exact ⟨(e.symm.induce e.symm.injective.injOn.bijOn_image).trans ψ⟩
  · intro i c₁ c₂ hc₁ hc₂; rw [← e.symm.dist_eq c₁.1 c₂.1]
    have hc₁' := congrArg e.blockCutGraphIso.symm hc₁
    have hc₂' := congrArg e.blockCutGraphIso.symm hc₂
    rw [RelIso.trans_apply, RelIso.symm_apply_apply, Iso.blockCutGraphIso_symm_apply_inr] at hc₁'
    rw [RelIso.trans_apply, RelIso.symm_apply_apply, Iso.blockCutGraphIso_symm_apply_inr] at hc₂'
    exact hφd i _ _ hc₁' hc₂'

/-- `IsVariableCyclicSnakeWithString` is invariant under graph isomorphism. -/
theorem Iso.isVariableCyclicSnakeWithString_iff (e : G ≃g H) {k : ℕ} {m : Fin k → ℕ}
    {d : Fin (k - 2) → ℕ} :
    H.IsVariableCyclicSnakeWithString k m d ↔ G.IsVariableCyclicSnakeWithString k m d :=
  ⟨isVariableCyclicSnakeWithString_of_iso e.symm, isVariableCyclicSnakeWithString_of_iso e⟩

/-- Forgetting the string recovers `IsVariableCyclicSnake`. -/
theorem IsVariableCyclicSnakeWithString.isVariableCyclicSnake {k : ℕ} {m : Fin k → ℕ}
    {d : Fin (k - 2) → ℕ} (h : G.IsVariableCyclicSnakeWithString k m d) :
    G.IsVariableCyclicSnake k m :=
  let ⟨hconn, hk, hm, hB, φ, hφB, _⟩ := isVariableCyclicSnakeWithString_iff.mp h
  isVariableCyclicSnake_iff.mpr ⟨hconn, hk, hm, hB, φ, hφB⟩

/-- Every entry `d i` of the string of a variable cyclic snake satisfies
`1 ≤ d i ≤ m (i + 1) / 2`. -/
theorem IsVariableCyclicSnakeWithString.bounds {k : ℕ} {m : Fin k → ℕ} {d : Fin (k - 2) → ℕ}
    (h : G.IsVariableCyclicSnakeWithString k m d) (i : Fin (k - 2)) :
    1 ≤ d i ∧ d i ≤ m ⟨i.val + 1, by omega⟩ / 2 := by
  obtain ⟨-, -, hm, hB, φ, hφB, hφd⟩ := isVariableCyclicSnakeWithString_iff.mp h
  have hfin := isBlock_finite_of_iso_cycleGraph hB
  rw [← hφd i _ _ (cutAlongPath_spec φ hfin ⟨i.val, by omega⟩)
    (cutAlongPath_spec φ hfin ⟨i.val + 1, by omega⟩)]
  exact cutAlongPath_dist_bounds (hm ⟨i.val + 1, by omega⟩) φ hfin i
    (hφB ⟨i.val + 1, by omega⟩ _ (blockAlongPath_spec φ hfin _))

/-- Every variable cyclic snake admits a string `d : Fin (k - 2) → ℕ`. -/
theorem IsVariableCyclicSnake.exists_isVariableCyclicSnakeWithString {k : ℕ} {m : Fin k → ℕ}
    (h : G.IsVariableCyclicSnake k m) :
    ∃ d : Fin (k - 2) → ℕ, G.IsVariableCyclicSnakeWithString k m d := by
  obtain ⟨hconn, hk, hm, hB, φ, hφB⟩ := isVariableCyclicSnake_iff.mp h
  have hfin := isBlock_finite_of_iso_cycleGraph hB
  refine ⟨fun i ↦ G.dist (cutAlongPath φ hfin ⟨i.val, by omega⟩ : V)
      (cutAlongPath φ hfin ⟨i.val + 1, by omega⟩ : V),
    isVariableCyclicSnakeWithString_iff.mpr ⟨hconn, hk, hm, hB, φ, hφB, fun i c₁ c₂ hc₁ hc₂ ↦ ?_⟩⟩
  obtain rfl := Sum.inr.inj (hc₁.symm.trans (cutAlongPath_spec φ hfin ⟨i.val, by omega⟩))
  obtain rfl := Sum.inr.inj (hc₂.symm.trans (cutAlongPath_spec φ hfin ⟨i.val + 1, by omega⟩))
  rfl

/-- Reversing a variable cyclic snake reverses both its cycle-size tuple `m` and its string `d`. -/
theorem IsVariableCyclicSnakeWithString.reverse {k : ℕ} {m : Fin k → ℕ} {d : Fin (k - 2) → ℕ}
    (h : G.IsVariableCyclicSnakeWithString k m d) :
    G.IsVariableCyclicSnakeWithString k (m ∘ Fin.rev) (d ∘ Fin.rev) := by
  obtain ⟨hconn, hk, hm, hB, φ, hφB, hφd⟩ := isVariableCyclicSnakeWithString_iff.mp h
  have hfin := isBlock_finite_of_iso_cycleGraph hB
  let φ' := (pathGraphRevIso (2 * k - 1)).trans φ
  refine isVariableCyclicSnakeWithString_iff.mpr ⟨hconn, hk, fun t ↦ hm t.rev, hB, φ', ?_, ?_⟩
  · intro t B hBt
    obtain rfl := Sum.inl.inj (hBt.symm.trans (blockAlongPath_spec φ' hfin t))
    rw [blockAlongPath_pathGraphRevIso]; exact hφB t.rev _ (blockAlongPath_spec φ hfin t.rev)
  · intro i c₁ c₂ hc₁ hc₂
    obtain rfl := Sum.inr.inj (hc₁.symm.trans (cutAlongPath_spec φ' hfin ⟨i.val, by omega⟩))
    obtain rfl := Sum.inr.inj (hc₂.symm.trans (cutAlongPath_spec φ' hfin ⟨i.val + 1, by omega⟩))
    rw [cutAlongPath_pathGraphRevIso, cutAlongPath_pathGraphRevIso, dist_comm]
    have h1 : (⟨i.val + 1, by omega⟩ : Fin (k - 1)).rev = ⟨i.rev.val, by omega⟩ := by
      ext; dsimp; have := i.isLt; omega
    have h2 : (⟨i.val, by omega⟩ : Fin (k - 1)).rev = ⟨i.rev.val + 1, by omega⟩ := by
      ext; dsimp; have := i.isLt; omega
    rw [h1, h2]
    exact hφd i.rev _ _ (cutAlongPath_spec φ hfin ⟨i.rev.val, by omega⟩)
      (cutAlongPath_spec φ hfin ⟨i.rev.val + 1, by omega⟩)

/-- A uniform **`(k, n)`-cyclic snake with string** `d : Fin (k - 2) → ℕ`. -/
def IsCyclicSnakeWithString (G : SimpleGraph V) (k n : ℕ) (d : Fin (k - 2) → ℕ) : Prop :=
  G.IsVariableCyclicSnakeWithString k (fun _ ↦ n) d

theorem isCyclicSnakeWithString_def (G : SimpleGraph V) (k n : ℕ) (d : Fin (k - 2) → ℕ) :
    G.IsCyclicSnakeWithString k n d = G.IsVariableCyclicSnakeWithString k (fun _ ↦ n) d := by rfl

theorem isCyclicSnakeWithString_iff_variable {k n : ℕ} {d : Fin (k - 2) → ℕ} :
    G.IsCyclicSnakeWithString k n d ↔ G.IsVariableCyclicSnakeWithString k (fun _ ↦ n) d := by
  rw [isCyclicSnakeWithString_def]

@[simp] theorem isCyclicSnakeWithString_iff {k n : ℕ} {d : Fin (k - 2) → ℕ} :
    G.IsCyclicSnakeWithString k n d ↔ G.Connected ∧ 1 ≤ k ∧ (∀ _ : Fin k, 3 ≤ n) ∧
      (∀ B, G.IsBlock B → ∃ m ≥ 3, Nonempty (G.induce B ≃g cycleGraph m)) ∧
      ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
        (∀ (t : Fin k) (B : G.BlockVertex), φ ⟨2 * t.val, by omega⟩ = .inl B →
          Nonempty (G.induce (B : Set V) ≃g cycleGraph n)) ∧
        ∀ (i : Fin (k - 2)) (c₁ c₂ : G.CutVertex), φ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
          φ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ →
            G.dist (c₁ : V) (c₂ : V) = d i := by
  rw [isCyclicSnakeWithString_iff_variable, isVariableCyclicSnakeWithString_iff]

/-- `IsCyclicSnakeWithString` is invariant under graph isomorphism. -/
theorem Iso.isCyclicSnakeWithString_iff (e : G ≃g H) {k n : ℕ} {d : Fin (k - 2) → ℕ} :
    H.IsCyclicSnakeWithString k n d ↔ G.IsCyclicSnakeWithString k n d := by
  rw [isCyclicSnakeWithString_iff_variable, isCyclicSnakeWithString_iff_variable,
    e.isVariableCyclicSnakeWithString_iff]

/-- Every `(k, n)`-cyclic snake with string `d` is a `(k, n)`-cyclic snake. -/
theorem IsCyclicSnakeWithString.isCyclicSnake {k n : ℕ} {d : Fin (k - 2) → ℕ}
    (h : G.IsCyclicSnakeWithString k n d) : G.IsCyclicSnake k n :=
  isCyclicSnake_iff_isVariableCyclicSnake.mpr
    (isCyclicSnakeWithString_iff_variable.mp h).isVariableCyclicSnake

/-- Every entry `d i` of the string of a `(k, n)`-cyclic snake satisfies `1 ≤ d i ≤ n / 2`. -/
theorem IsCyclicSnakeWithString.bounds {k n : ℕ} {d : Fin (k - 2) → ℕ}
    (h : G.IsCyclicSnakeWithString k n d) (i : Fin (k - 2)) :
    1 ≤ d i ∧ d i ≤ n / 2 :=
  IsVariableCyclicSnakeWithString.bounds (isCyclicSnakeWithString_iff_variable.mp h) i

/-- Every `(k, n)`-cyclic snake admits a string `d : Fin (k - 2) → ℕ`. -/
theorem IsCyclicSnake.exists_isCyclicSnakeWithString {k n : ℕ} (h : G.IsCyclicSnake k n) :
    ∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d := by
  obtain ⟨d, hd⟩ :=
    (isCyclicSnake_iff_isVariableCyclicSnake.mp h).exists_isVariableCyclicSnakeWithString
  exact ⟨d, isCyclicSnakeWithString_iff_variable.mpr hd⟩

/-- Reversing a `(k, n)`-cyclic snake with string `d` yields string `d ∘ Fin.rev`. -/
theorem IsCyclicSnakeWithString.reverse {k n : ℕ} {d : Fin (k - 2) → ℕ}
    (h : G.IsCyclicSnakeWithString k n d) : G.IsCyclicSnakeWithString k n (d ∘ Fin.rev) :=
  isCyclicSnakeWithString_iff_variable.mpr
    (IsVariableCyclicSnakeWithString.reverse (isCyclicSnakeWithString_iff_variable.mp h))

/-- A `(k, n)`-cyclic snake is **linear** when all consecutive cut-vertex distances are `n / 2`. -/
def IsLinearCyclicSnake (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d ∧ ∀ i, d i = n / 2

theorem isLinearCyclicSnake_def (G : SimpleGraph V) (k n : ℕ) :
    G.IsLinearCyclicSnake k n =
      (∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d ∧ ∀ i, d i = n / 2) := by rfl

@[simp] theorem isLinearCyclicSnake_iff {k n : ℕ} :
    G.IsLinearCyclicSnake k n ↔
      ∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d ∧ ∀ i, d i = n / 2 := Iff.rfl

/-- `IsLinearCyclicSnake` is invariant under graph isomorphism. -/
theorem Iso.isLinearCyclicSnake_iff (e : G ≃g H) {k n : ℕ} :
    H.IsLinearCyclicSnake k n ↔ G.IsLinearCyclicSnake k n :=
  exists_congr fun _ ↦ and_congr_left fun _ ↦ e.isCyclicSnakeWithString_iff

/-- Every linear `(k, n)`-cyclic snake is a `(k, n)`-cyclic snake. -/
theorem IsLinearCyclicSnake.isCyclicSnake {k n : ℕ} (h : G.IsLinearCyclicSnake k n) :
    G.IsCyclicSnake k n := let ⟨_, hd, _⟩ := isLinearCyclicSnake_iff.mp h; hd.isCyclicSnake

/-- Intrinsic characterization of linear cyclic snakes: `G` is a `(k, n)`-cyclic snake in which
every pair of distinct cut vertices belonging to a common block has distance `n / 2`. -/
theorem isLinearCyclicSnake_iff_forall_isBlock_dist {k n : ℕ} :
    G.IsLinearCyclicSnake k n ↔
      G.IsCyclicSnake k n ∧
        ∀ B, G.IsBlock B → ∀ u ∈ B, ∀ v ∈ B,
          G.IsCutVertex u → G.IsCutVertex v → u ≠ v → G.dist u v = n / 2 := by
  constructor
  · rintro ⟨d, hd, hdn⟩; refine ⟨hd.isCyclicSnake, ?_⟩
    obtain ⟨-, hk, -, hB, φ, -, hφd⟩ := isCyclicSnakeWithString_iff.mp hd
    have hfin := isBlock_finite_of_iso_cycleGraph hB
    intro B hBb u huB v hvB huC hvC huv
    let t := (blockAlongPathEquiv φ hfin).symm ⟨B, hBb⟩
    have ht : (blockAlongPath φ hfin t : Set V) = B :=
      congrArg Subtype.val ((blockAlongPathEquiv_apply φ hfin t).symm.trans
        ((blockAlongPathEquiv φ hfin).apply_symm_apply ⟨B, hBb⟩))
    have hu_int : u ∈ (blockAlongPath φ hfin t : Set V) ∩ {x | G.IsCutVertex x} :=
      ⟨ht.symm ▸ huB, huC⟩
    have hv_int : v ∈ (blockAlongPath φ hfin t : Set V) ∩ {x | G.IsCutVertex x} :=
      ⟨ht.symm ▸ hvB, hvC⟩
    by_cases ht0 : t.val = 0
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [show t = ⟨0, Nat.zero_lt_one⟩ from Fin.ext ht0,
          blockAlongPath_zero_inter_isCutVertex_eq_empty] at hu_int; exact False.elim hu_int
      · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0,
          blockAlongPath_zero_inter_isCutVertex_eq_singleton hk2] at hu_int hv_int
        exact absurd (hu_int.trans hv_int.symm) huv
    · by_cases htl : t.val = k - 1
      · have hk2 : 2 ≤ k := by have := t.isLt; omega
        rw [show t = ⟨k - 1, by omega⟩ from Fin.ext htl,
          blockAlongPath_last_inter_isCutVertex_eq_singleton hk2] at hu_int hv_int
        exact absurd (hu_int.trans hv_int.symm) huv
      · let i : Fin (k - 2) := ⟨t.val - 1, by have := t.isLt; omega⟩
        rw [show t = ⟨i.val + 1, by omega⟩ from by ext; dsimp [i]; omega,
          blockAlongPath_succ_inter_isCutVertex_eq_pair] at hu_int hv_int
        have hdi := (hφd i _ _ (cutAlongPath_spec φ hfin ⟨i.val, by omega⟩)
          (cutAlongPath_spec φ hfin ⟨i.val + 1, by omega⟩)).trans (hdn i)
        rcases hu_int with rfl | rfl <;> rcases hv_int with rfl | rfl
        · exact absurd rfl huv
        · exact hdi
        · exact dist_comm ▸ hdi
        · exact absurd rfl huv
  · rintro ⟨hS, hdist⟩; obtain ⟨d, hd⟩ := hS.exists_isCyclicSnakeWithString
    refine isLinearCyclicSnake_iff.mpr ⟨d, hd, fun i ↦ ?_⟩
    obtain ⟨-, -, -, hB, φ, -, hφd⟩ := isCyclicSnakeWithString_iff.mp hd
    have hfin := isBlock_finite_of_iso_cycleGraph hB
    set c₁ := cutAlongPath φ hfin ⟨i.val, by omega⟩
    set c₂ := cutAlongPath φ hfin ⟨i.val + 1, by omega⟩
    set B := blockAlongPath φ hfin ⟨i.val + 1, by omega⟩
    rw [← hφd i c₁ c₂ (cutAlongPath_spec φ hfin ⟨i.val, by omega⟩)
      (cutAlongPath_spec φ hfin ⟨i.val + 1, by omega⟩)]
    exact hdist B.1 B.2 c₁.1 ((mem_blockAlongPath_cutAlongPath_iff φ hfin _ _).mpr (Or.inr rfl))
      c₂.1 ((mem_blockAlongPath_cutAlongPath_iff φ hfin _ _).mpr (Or.inl rfl)) c₁.2 c₂.2
      (cutAlongPath_coe_ne_succ φ hfin i)

/-- A `(k, n)`-cyclic snake is **even** when every entry of its string is even. -/
def IsEvenCyclicSnake (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d ∧ ∀ i, Even (d i)

theorem isEvenCyclicSnake_def (G : SimpleGraph V) (k n : ℕ) :
    G.IsEvenCyclicSnake k n =
      (∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d ∧ ∀ i, Even (d i)) := by rfl

@[simp] theorem isEvenCyclicSnake_iff {k n : ℕ} :
    G.IsEvenCyclicSnake k n ↔
      ∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d ∧ ∀ i, Even (d i) := Iff.rfl

/-- `IsEvenCyclicSnake` is invariant under graph isomorphism. -/
theorem Iso.isEvenCyclicSnake_iff (e : G ≃g H) {k n : ℕ} :
    H.IsEvenCyclicSnake k n ↔ G.IsEvenCyclicSnake k n :=
  exists_congr fun _ ↦ and_congr_left fun _ ↦ e.isCyclicSnakeWithString_iff

/-- Every even `(k, n)`-cyclic snake is a `(k, n)`-cyclic snake. -/
theorem IsEvenCyclicSnake.isCyclicSnake {k n : ℕ} (h : G.IsEvenCyclicSnake k n) :
    G.IsCyclicSnake k n := let ⟨_, hd, _⟩ := isEvenCyclicSnake_iff.mp h; hd.isCyclicSnake

end Predicates

/-! ### 2. Canonical Inductive Model and Existence -/

section CanonicalModel

/-- Vertex carrier type of the canonical variable cyclic snake with `k` blocks of cycle lengths
`m : Fin k → ℕ`, constructed recursively by iterated `Sum` with `Fin (m_t - 1)`. -/
@[expose]
def VariableSnakeCarrier : ∀ (k : ℕ), (Fin k → ℕ) → Type
  | 0, _ => Empty
  | 1, m => Fin (m ⟨0, Nat.zero_lt_one⟩)
  | k + 2, m =>
      VariableSnakeCarrier (k + 1) (fun t ↦ m t.castSucc) ⊕ Fin (m (Fin.last (k + 1)) - 1)

/-- Vertex carrier type of the canonical uniform `(k, n)`-cyclic snake. -/
abbrev CyclicSnakeCarrier (k n : ℕ) : Type :=
  VariableSnakeCarrier k (fun _ ↦ n)

private def snakeAttachOpt : ∀ (k : ℕ) (m : Fin k → ℕ), ℕ → Option (VariableSnakeCarrier k m)
  | 0, _, _ => none
  | 1, m, _ => if h : 0 < m ⟨0, Nat.zero_lt_one⟩ then some ⟨0, h⟩ else none
  | r + 2, m, dNext =>
      if h : 2 ≤ m (Fin.last (r + 1)) then
        some (Sum.inr ⟨min (max dNext 1) (m (Fin.last (r + 1)) - 1) - 1, by omega⟩)
      else none

/-- Canonical attachment vertex in `VariableSnakeCarrier k m` used to attach a `(k + 1)`-th
cycle at chord distance `dNext`. -/
def variableSnakeAttachVertex :
    ∀ (k : ℕ) (m : Fin k → ℕ), ℕ → (∀ t, 3 ≤ m t) → 1 ≤ k → VariableSnakeCarrier k m
  | 0, _, _, _, hk => absurd hk (by omega)
  | 1, m, _, hm, _ => ⟨0, by have := hm ⟨0, Nat.zero_lt_one⟩; omega⟩
  | r + 2, m, dNext, hm, _ =>
      have hM : 2 ≤ m (Fin.last (r + 1)) := by have := hm (Fin.last (r + 1)); omega
      Sum.inr ⟨min (max dNext 1) (m (Fin.last (r + 1)) - 1) - 1, by omega⟩

@[simp] theorem variableSnakeAttachVertex_one (m : Fin 1 → ℕ) (dNext : ℕ)
    (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ 1) :
    variableSnakeAttachVertex 1 m dNext hm hk =
      ⟨0, by have := hm ⟨0, Nat.zero_lt_one⟩; omega⟩ := by rfl

@[simp] theorem variableSnakeAttachVertex_succ (r : ℕ) (m : Fin (r + 2) → ℕ) (dNext : ℕ)
    (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ r + 2) :
    variableSnakeAttachVertex (r + 2) m dNext hm hk =
      Sum.inr ⟨min (max dNext 1) (m (Fin.last (r + 1)) - 1) - 1,
        by have := hm (Fin.last (r + 1)); omega⟩ := by rfl

private lemma snakeAttachOpt_eq_some :
    ∀ (k : ℕ) (m : Fin k → ℕ) (dNext : ℕ) (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ k),
      snakeAttachOpt k m dNext = some (variableSnakeAttachVertex k m dNext hm hk)
  | 0, _, _, _, hk => absurd hk (by omega)
  | 1, m, _, hm, _ => by
      dsimp [snakeAttachOpt, variableSnakeAttachVertex]
      split_ifs with h
      · rfl
      · have h0 := hm ⟨0, Nat.zero_lt_one⟩
        exact absurd (lt_of_lt_of_le (by omega) h0) h
  | r + 2, m, _, hm, _ => by
      dsimp [snakeAttachOpt, variableSnakeAttachVertex]
      split_ifs with h
      · rfl
      · have h0 := hm (Fin.last (r + 1)); exact absurd h0 (by omega)

/-- Canonical variable cyclic snake on `VariableSnakeCarrier k m` with cycle lengths `m` and
string `d`, formed recursively from `cycleGraph (m 0)` via `attachCycle`. -/
noncomputable def variableCyclicSnake :
    ∀ (k : ℕ) (m : Fin k → ℕ), (Fin (k - 2) → ℕ) → SimpleGraph (VariableSnakeCarrier k m)
  | 0, _, _ => ⊥
  | 1, m, _ => cycleGraph (m ⟨0, Nat.zero_lt_one⟩)
  | k + 2, m, d =>
      let m' : Fin (k + 1) → ℕ := fun t ↦ m t.castSucc
      let d' : Fin (k + 1 - 2) → ℕ := fun i ↦ d ⟨i.val, by omega⟩
      let dNext : ℕ := if _ : 1 ≤ k then d ⟨k - 1, by omega⟩ else 1
      match snakeAttachOpt (k + 1) m' dNext with
      | some v₀ => attachCycle (variableCyclicSnake (k + 1) m' d') v₀ (m (Fin.last (k + 1)))
      | none => ⊥

@[simp] theorem variableCyclicSnake_one (m : Fin 1 → ℕ) (d : Fin (1 - 2) → ℕ) :
    variableCyclicSnake 1 m d = cycleGraph (m ⟨0, Nat.zero_lt_one⟩) := by rfl

theorem variableCyclicSnake_succ (k : ℕ) (m : Fin (k + 2) → ℕ) (d : Fin (k + 2 - 2) → ℕ)
    (hm : ∀ t : Fin (k + 1), 3 ≤ m t.castSucc) :
    variableCyclicSnake (k + 2) m d =
      attachCycle
        (variableCyclicSnake (k + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩))
        (variableSnakeAttachVertex (k + 1) (fun t ↦ m t.castSucc)
          (if _ : 1 ≤ k then d ⟨k - 1, by omega⟩ else 1) hm (by omega))
        (m (Fin.last (k + 1))) := by
  dsimp [variableCyclicSnake]; rw [snakeAttachOpt_eq_some (k + 1) _ _ hm (by omega)]

/-- Identity graph isomorphism identifying `variableCyclicSnake (r + 2) m d` with its
recursive `attachCycle` step without dependent carrier rewrites. -/
noncomputable def variableCyclicSnakeSuccIso (r : ℕ) (m : Fin (r + 2) → ℕ)
    (d : Fin (r + 2 - 2) → ℕ) (hm : ∀ t : Fin (r + 1), 3 ≤ m t.castSucc) :
    variableCyclicSnake (r + 2) m d ≃g
      attachCycle
        (variableCyclicSnake (r + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩))
        (variableSnakeAttachVertex (r + 1) (fun t ↦ m t.castSucc)
          (if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1) hm (by omega))
        (m (Fin.last (r + 1))) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rw [variableCyclicSnake_succ r m d hm]; exact Iff.rfl

@[simp] theorem variableCyclicSnakeSuccIso_apply (r : ℕ) (m : Fin (r + 2) → ℕ)
    (d : Fin (r + 2 - 2) → ℕ) (hm : ∀ t : Fin (r + 1), 3 ≤ m t.castSucc)
    (x : VariableSnakeCarrier (r + 2) m) :
    variableCyclicSnakeSuccIso r m d hm x = x := by rfl

@[simp] theorem variableCyclicSnakeSuccIso_symm_apply (r : ℕ) (m : Fin (r + 2) → ℕ)
    (d : Fin (r + 2 - 2) → ℕ) (hm : ∀ t : Fin (r + 1), 3 ≤ m t.castSucc)
    (x : VariableSnakeCarrier (r + 1) (fun t ↦ m t.castSucc) ⊕ Fin (m (Fin.last (r + 1)) - 1)) :
    (variableCyclicSnakeSuccIso r m d hm).symm x = x := by rfl

/-- Canonical uniform `(k, n)`-cyclic snake with string `d : Fin (k - 2) → ℕ`. -/
noncomputable def cyclicSnake (k n : ℕ) (d : Fin (k - 2) → ℕ) :
    SimpleGraph (CyclicSnakeCarrier k n) :=
  variableCyclicSnake k (fun _ ↦ n) d

theorem cyclicSnake_def (k n : ℕ) (d : Fin (k - 2) → ℕ) :
    cyclicSnake k n d = variableCyclicSnake k (fun _ ↦ n) d := by rfl

@[simp] theorem cyclicSnake_one (n : ℕ) (d : Fin (1 - 2) → ℕ) :
    cyclicSnake 1 n d = cycleGraph n := by rfl

theorem cyclicSnake_succ (k n : ℕ) (hn : 3 ≤ n) (d : Fin (k + 2 - 2) → ℕ) :
    cyclicSnake (k + 2) n d =
      attachCycle (cyclicSnake (k + 1) n (fun i ↦ d ⟨i.val, by omega⟩))
        (variableSnakeAttachVertex (k + 1) (fun _ ↦ n)
          (if _ : 1 ≤ k then d ⟨k - 1, by omega⟩ else 1) (fun _ ↦ hn) (by omega)) n :=
  variableCyclicSnake_succ k (fun _ ↦ n) d (fun _ ↦ hn)

/-- Identity graph isomorphism identifying `cyclicSnake k n d` with
`variableCyclicSnake k (fun _ ↦ n) d`. -/
noncomputable def cyclicSnakeIsoVariable (k n : ℕ) (d : Fin (k - 2) → ℕ) :
    cyclicSnake k n d ≃g variableCyclicSnake k (fun _ ↦ n) d where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rw [cyclicSnake_def]; exact Iff.rfl

@[simp] theorem cyclicSnakeIsoVariable_apply (k n : ℕ) (d : Fin (k - 2) → ℕ)
    (x : CyclicSnakeCarrier k n) : cyclicSnakeIsoVariable k n d x = x := by rfl

@[simp] theorem cyclicSnakeIsoVariable_symm_apply (k n : ℕ) (d : Fin (k - 2) → ℕ)
    (x : VariableSnakeCarrier k (fun _ ↦ n)) :
    (cyclicSnakeIsoVariable k n d).symm x = x := by rfl

/-- Identity graph isomorphism identifying `cyclicSnake (r + 2) n d` with its recursive
`attachCycle` step without dependent carrier rewrites. -/
noncomputable def cyclicSnakeSuccIso (r n : ℕ) (hn : 3 ≤ n) (d : Fin (r + 2 - 2) → ℕ) :
    cyclicSnake (r + 2) n d ≃g
      attachCycle (cyclicSnake (r + 1) n (fun i ↦ d ⟨i.val, by omega⟩))
        (variableSnakeAttachVertex (r + 1) (fun _ ↦ n)
          (if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1) (fun _ ↦ hn) (by omega)) n where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rw [cyclicSnake_succ r n hn d]; exact Iff.rfl

@[simp] theorem cyclicSnakeSuccIso_apply (r n : ℕ) (hn : 3 ≤ n) (d : Fin (r + 2 - 2) → ℕ)
    (x : CyclicSnakeCarrier (r + 2) n) : cyclicSnakeSuccIso r n hn d x = x := by rfl

@[simp] theorem cyclicSnakeSuccIso_symm_apply (r n : ℕ) (hn : 3 ≤ n) (d : Fin (r + 2 - 2) → ℕ)
    (x : CyclicSnakeCarrier (r + 1) n ⊕ Fin (n - 1)) :
    (cyclicSnakeSuccIso r n hn d).symm x = x := by rfl

private def attachCycleInlEmb {U : Type*} (G₀ : SimpleGraph U) (u₀ : U) (M : ℕ) :
    G₀ ↪g attachCycle G₀ u₀ M where
  toFun := Sum.inl; inj' := Sum.inl_injective; map_rel_iff' := by simp

private noncomputable def variableSnakeInlEmb (r : ℕ) (m : Fin (r + 2) → ℕ)
    (d : Fin (r + 2 - 2) → ℕ) (hm : ∀ t : Fin (r + 1), 3 ≤ m t.castSucc) :
    variableCyclicSnake (r + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩) ↪g
      variableCyclicSnake (r + 2) m d :=
  (attachCycleInlEmb _ _ _).trans (variableCyclicSnakeSuccIso r m d hm).symm.toRelEmbedding

/-- Canonical induced embedding of the base cycle `cycleGraph (m 0)` into
`variableCyclicSnake k m d`. -/
noncomputable def variableSnakeBaseEmb :
    ∀ (k : ℕ) (m : Fin k → ℕ) (d : Fin (k - 2) → ℕ),
      (∀ t, 3 ≤ m t) → (hk : 1 ≤ k) → cycleGraph (m ⟨0, hk⟩) ↪g variableCyclicSnake k m d
  | 0, _, _, _, hk => absurd hk (by omega)
  | 1, _, _, _, _ => RelEmbedding.refl _
  | r + 2, m, d, hm, _ =>
      (variableSnakeBaseEmb (r + 1) (fun t ↦ m t.castSucc)
        (fun i ↦ d ⟨i.val, by omega⟩) (fun t ↦ hm t.castSucc) (by omega)).trans
        (variableSnakeInlEmb r m d (fun t ↦ hm t.castSucc))

@[simp] theorem variableSnakeBaseEmb_one (m : Fin 1 → ℕ) (d : Fin (1 - 2) → ℕ)
    (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ 1) (a : Fin (m ⟨0, hk⟩)) :
    variableSnakeBaseEmb 1 m d hm hk a = a := by rfl

theorem variableSnakeBaseEmb_succ_apply (r : ℕ) (m : Fin (r + 2) → ℕ)
    (d : Fin (r + 2 - 2) → ℕ) (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ r + 2)
    (a : Fin (m ⟨0, hk⟩)) :
    variableSnakeBaseEmb (r + 2) m d hm hk a =
      Sum.inl (variableSnakeBaseEmb (r + 1) (fun t ↦ m t.castSucc)
        (fun i ↦ d ⟨i.val, by omega⟩) (fun t ↦ hm t.castSucc) (by omega) a) := by
  dsimp [variableSnakeBaseEmb, variableSnakeInlEmb, attachCycleInlEmb]
  rfl

/-- Canonical induced embedding of the base cycle `cycleGraph n` into `cyclicSnake k n d`. -/
noncomputable def cyclicSnakeBaseEmb (k n : ℕ) (d : Fin (k - 2) → ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    cycleGraph n ↪g cyclicSnake k n d :=
  (variableSnakeBaseEmb k (fun _ ↦ n) d (fun _ ↦ hn) hk).trans
    (cyclicSnakeIsoVariable k n d).symm.toRelEmbedding

theorem cyclicSnakeBaseEmb_apply (k n : ℕ) (d : Fin (k - 2) → ℕ) (hn : 3 ≤ n)
    (hk : 1 ≤ k) (a : Fin n) :
    cyclicSnakeBaseEmb k n d hn hk a =
      variableSnakeBaseEmb k (fun _ ↦ n) d (fun _ ↦ hn) hk a := by
  dsimp [cyclicSnakeBaseEmb]
  rfl

@[simp] theorem cyclicSnakeBaseEmb_one (n : ℕ) (d : Fin (1 - 2) → ℕ) (hn : 3 ≤ n) (hk : 1 ≤ 1)
    (a : Fin n) : cyclicSnakeBaseEmb 1 n d hn hk a = a := by
  rw [cyclicSnakeBaseEmb_apply]; rfl

@[simp] theorem cyclicSnakeBaseEmb_succ_apply (r n : ℕ) (d : Fin (r + 2 - 2) → ℕ) (hn : 3 ≤ n)
    (hk : 1 ≤ r + 2) (a : Fin n) :
    cyclicSnakeBaseEmb (r + 2) n d hn hk a =
      Sum.inl (cyclicSnakeBaseEmb (r + 1) n (fun i ↦ d ⟨i.val, by omega⟩) hn (by omega) a) := by
  rw [cyclicSnakeBaseEmb_apply, cyclicSnakeBaseEmb_apply, variableSnakeBaseEmb_succ_apply]

/-- Vertex set of the base first-cycle block in `variableCyclicSnake k m d`. -/
noncomputable def variableSnakeFirstBlock (k : ℕ) (m : Fin k → ℕ) (d : Fin (k - 2) → ℕ)
    (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ k) : Set (VariableSnakeCarrier k m) :=
  Set.range (variableSnakeBaseEmb k m d hm hk)

theorem variableSnakeFirstBlock_def (k : ℕ) (m : Fin k → ℕ) (d : Fin (k - 2) → ℕ)
    (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ k) :
    variableSnakeFirstBlock k m d hm hk = Set.range (variableSnakeBaseEmb k m d hm hk) := by rfl

/-- Vertex set of the base first-cycle block in `cyclicSnake k n d`. -/
noncomputable def cyclicSnakeFirstBlock (k n : ℕ) (d : Fin (k - 2) → ℕ) (hn : 3 ≤ n)
    (hk : 1 ≤ k) : Set (CyclicSnakeCarrier k n) :=
  Set.range (cyclicSnakeBaseEmb k n d hn hk)

theorem cyclicSnakeFirstBlock_def (k n : ℕ) (d : Fin (k - 2) → ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    cyclicSnakeFirstBlock k n d hn hk = Set.range (cyclicSnakeBaseEmb k n d hn hk) := by rfl

theorem cyclicSnakeFirstBlock_eq_variable (k n : ℕ) (d : Fin (k - 2) → ℕ) (hn : 3 ≤ n)
    (hk : 1 ≤ k) :
    cyclicSnakeFirstBlock k n d hn hk =
      variableSnakeFirstBlock k (fun _ ↦ n) d (fun _ ↦ hn) hk := by
  ext x; simp [cyclicSnakeFirstBlock_def, variableSnakeFirstBlock_def, cyclicSnakeBaseEmb_apply]

/-- Vertex set of the terminal block in `variableCyclicSnake k m d`. -/
def variableSnakeLastBlock :
    ∀ (k : ℕ) (m : Fin k → ℕ) (_ : Fin (k - 2) → ℕ),
      (∀ t, 3 ≤ m t) → 1 ≤ k → Set (VariableSnakeCarrier k m)
  | 0, _, _, _, hk => absurd hk (by omega)
  | 1, _, _, _, _ => Set.univ
  | r + 2, m, d, hm, _ =>
      attachRightSet
        (variableSnakeAttachVertex (r + 1) (fun t ↦ m t.castSucc)
          (if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1) (fun t ↦ hm t.castSucc) (by omega))
        (Fin (m (Fin.last (r + 1)) - 1))

@[simp] theorem variableSnakeLastBlock_one (m : Fin 1 → ℕ) (d : Fin (1 - 2) → ℕ)
    (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ 1) : variableSnakeLastBlock 1 m d hm hk = Set.univ := by rfl

@[simp] theorem variableSnakeLastBlock_succ (r : ℕ) (m : Fin (r + 2) → ℕ)
    (d : Fin (r + 2 - 2) → ℕ) (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ r + 2) :
    variableSnakeLastBlock (r + 2) m d hm hk =
      attachRightSet
        (variableSnakeAttachVertex (r + 1) (fun t ↦ m t.castSucc)
          (if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1) (fun t ↦ hm t.castSucc) (by omega))
        (Fin (m (Fin.last (r + 1)) - 1)) := by rfl

/-- Terminal cut vertex (`c_{k - 2}`) in `VariableSnakeCarrier k m` when `2 ≤ k`. -/
def variableSnakeLastCut :
    ∀ (k : ℕ) (m : Fin k → ℕ) (_ : Fin (k - 2) → ℕ),
      (∀ t, 3 ≤ m t) → 2 ≤ k → VariableSnakeCarrier k m
  | 0, _, _, _, hk2 => absurd hk2 (by omega)
  | 1, _, _, _, hk2 => absurd hk2 (by omega)
  | r + 2, m, d, hm, _ =>
      Sum.inl (variableSnakeAttachVertex (r + 1) (fun t ↦ m t.castSucc)
        (if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1) (fun t ↦ hm t.castSucc) (by omega))

@[simp] theorem variableSnakeLastCut_succ (r : ℕ) (m : Fin (r + 2) → ℕ)
    (d : Fin (r + 2 - 2) → ℕ) (hm : ∀ t, 3 ≤ m t) (hk2 : 2 ≤ r + 2) :
    variableSnakeLastCut (r + 2) m d hm hk2 =
      Sum.inl (variableSnakeAttachVertex (r + 1) (fun t ↦ m t.castSucc)
        (if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1) (fun t ↦ hm t.castSucc) (by omega)) := by
  rfl

private lemma nontrivial_variableSnakeCarrier (k : ℕ) (m : Fin k → ℕ) (d : Fin (k - 2) → ℕ)
    (hm : ∀ t, 3 ≤ m t) (hk : 1 ≤ k) : Nontrivial (VariableSnakeCarrier k m) := by
  have hm0 : 3 ≤ m ⟨0, hk⟩ := hm ⟨0, hk⟩
  exact ⟨⟨variableSnakeBaseEmb k m d hm hk ⟨0, by omega⟩,
    variableSnakeBaseEmb k m d hm hk ⟨1, by omega⟩,
    (variableSnakeBaseEmb k m d hm hk).injective.ne
      (fun h ↦ absurd (congrArg Fin.val h) (by simp))⟩⟩

private lemma exists_witness_variableCyclicSnake :
    ∀ (k : ℕ) (hk : 1 ≤ k) (m : Fin k → ℕ) (d : Fin (k - 2) → ℕ)
      (hm : ∀ t, 3 ≤ m t)
      (_ : ∀ i : Fin (k - 2), 1 ≤ d i ∧ d i ≤ m ⟨i.val + 1, by omega⟩ / 2),
      (variableCyclicSnake k m d).Connected ∧
        (∀ B, (variableCyclicSnake k m d).IsBlock B →
          ∃ n ≥ 3, Nonempty ((variableCyclicSnake k m d).induce B ≃g cycleGraph n)) ∧
        ∃ φ : pathGraph (2 * k - 1) ≃g (variableCyclicSnake k m d).blockCutGraph,
          (∃ B, φ ⟨2 * k - 2, by omega⟩ = .inl B ∧
            (B : Set _) = variableSnakeLastBlock k m d hm hk) ∧
          (∀ hk2 : 2 ≤ k, ∃ c, φ ⟨2 * k - 3, by omega⟩ = .inr c ∧
            (c : VariableSnakeCarrier k m) = variableSnakeLastCut k m d hm hk2) ∧
          (∀ (t : Fin k) (B : (variableCyclicSnake k m d).BlockVertex),
            φ ⟨2 * t.val, by omega⟩ = .inl B →
              Nonempty ((variableCyclicSnake k m d).induce (B : Set _) ≃g cycleGraph (m t))) ∧
          ∀ (i : Fin (k - 2)) (c₁ c₂ : (variableCyclicSnake k m d).CutVertex),
            φ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
              φ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ →
                (variableCyclicSnake k m d).dist c₁.1 c₂.1 = d i
  | 0, hk, _, _, _, _ => absurd hk (by omega)
  | 1, _, m, _, hm, _ => by
    have hm0 : 3 ≤ m ⟨0, Nat.zero_lt_one⟩ := hm ⟨0, Nat.zero_lt_one⟩
    have hconn : (cycleGraph (m ⟨0, Nat.zero_lt_one⟩)).Connected :=
      (isUniformCactus_cycleGraph hm0).2.1
    have huniv_iso : Nonempty ((cycleGraph (m ⟨0, Nat.zero_lt_one⟩)).induce Set.univ ≃g
        cycleGraph (m ⟨0, Nat.zero_lt_one⟩)) := ⟨(cycleGraph _).induceUnivIso⟩
    have hbij : Function.Bijective
        (fun _ : Fin 1 ↦ (.inl ⟨Set.univ, (isBlock_cycleGraph_iff hm0).mpr rfl⟩ :
          (cycleGraph (m ⟨0, Nat.zero_lt_one⟩)).BlockCutVertex)) := by
      refine ⟨fun i j _ ↦ Subsingleton.elim i j, ?_⟩
      rintro (B | c)
      · exact ⟨0, congrArg Sum.inl (Subtype.ext ((isBlock_cycleGraph_iff hm0).mp B.2).symm)⟩
      · exact False.elim (not_isCutVertex_cycleGraph hm0 c.1 c.2)
    let φ : pathGraph 1 ≃g (cycleGraph (m ⟨0, Nat.zero_lt_one⟩)).blockCutGraph :=
      ⟨Equiv.ofBijective _ hbij, fun {i j} ↦ by
        have hij : i = j := Subsingleton.elim i j; subst hij
        exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd rfl h.ne⟩⟩
    refine ⟨hconn, fun B hB ↦ ⟨_, hm0, ?_⟩, φ, ⟨_, rfl, rfl⟩,
      fun hk2 ↦ absurd hk2 (by omega), ?_, fun i ↦ Fin.elim0 i⟩
    · rw [(isBlock_cycleGraph_iff hm0).mp hB]; exact huniv_iso
    · intro t B _; have ht : t = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst ht; rw [(isBlock_cycleGraph_iff hm0).mp B.2]; exact huniv_iso
  | r + 2, hk, m, d, hm, hd => by
    let m' : Fin (r + 1) → ℕ := fun t ↦ m t.castSucc
    let d' : Fin (r + 1 - 2) → ℕ := fun i ↦ d ⟨i.val, by omega⟩
    let dNext : ℕ := if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1
    have hm' : ∀ t, 3 ≤ m' t := fun t ↦ hm t.castSucc
    have hd' : ∀ i : Fin (r + 1 - 2), 1 ≤ d' i ∧ d' i ≤ m' ⟨i.val + 1, by omega⟩ / 2 :=
      fun i ↦ hd ⟨i.val, by omega⟩
    obtain ⟨hconn0, hB0, φ₀, ⟨B_last0, hlast0, hlastSet0⟩, hcut0, hφB0, hφd0⟩ :=
      exists_witness_variableCyclicSnake (r + 1) (by omega) m' d' hm' hd'
    let G₀ := variableCyclicSnake (r + 1) m' d'
    let u₀ := variableSnakeAttachVertex (r + 1) m' dNext hm' (by omega)
    have hnt0 : Nontrivial (VariableSnakeCarrier (r + 1) m') :=
      nontrivial_variableSnakeCarrier (r + 1) m' d' hm' (by omega)
    have huB0 : u₀ ∈ (B_last0 : Set (VariableSnakeCarrier (r + 1) m')) := by
      rw [hlastSet0]; cases r with | zero => trivial | succ _ => exact mem_attachRightSet_inr _ _
    have hncut0 : ¬G₀.IsCutVertex u₀ := by
      cases r with
      | zero => exact not_isCutVertex_cycleGraph (hm' ⟨0, Nat.zero_lt_one⟩) u₀
      | succ r' =>
        let eSucc := variableCyclicSnakeSuccIso r' m' d' (fun t ↦ hm' t.castSucc)
        rw [← eSucc.isCutVertex_iff]
        have := nontrivial_variableSnakeCarrier (r' + 1) (fun t ↦ m' t.castSucc)
          (fun i ↦ d' ⟨i.val, by omega⟩) (fun t ↦ hm' t.castSucc) (by omega)
        have hcp := (exists_witness_variableCyclicSnake (r' + 1) (by omega)
          (fun t ↦ m' t.castSucc) (fun i ↦ d' ⟨i.val, by omega⟩) (fun t ↦ hm' t.castSucc)
          (fun i ↦ hd' ⟨i.val, by omega⟩)).1
        rw [isCutVertex_attachCycle_iff_of_connected hcp _ (hm' (Fin.last (r' + 1)))]
        rintro ⟨_, hx, -⟩; exact nomatch hx
    have hdist_last : ∀ (hr : 1 ≤ r) (c_prev : G₀.CutVertex),
        φ₀ ⟨2 * (r - 1) + 1, by omega⟩ = .inr c_prev → G₀.dist c_prev.1 u₀ = d ⟨r - 1, by omega⟩ :=
      by
        cases r with
        | zero => intro hr; exact absurd hr (by omega)
        | succ r' =>
          intro _ c_prev hc_prev
          obtain ⟨cL, hcut_eq0, hcL_val⟩ := hcut0 (by omega)
          have hc_val : c_prev.1 = variableSnakeLastCut (r' + 2) m' d' hm' (by omega) :=
            (congrArg Subtype.val (Sum.inr.inj (hc_prev.symm.trans hcut_eq0))).trans hcL_val
          have hdN : dNext = d ⟨r', by omega⟩ := by simp [dNext]
          let eSucc := variableCyclicSnakeSuccIso r' m' d' (fun t ↦ hm' t.castSucc)
          rw [hc_val, ← eSucc.dist_eq, variableCyclicSnakeSuccIso_apply,
            variableCyclicSnakeSuccIso_apply, variableSnakeLastCut_succ,
            show u₀ = Sum.inr ⟨min (max dNext 1) (m' (Fin.last (r' + 1)) - 1) - 1,
              by have := hm' (Fin.last (r' + 1)); omega⟩ from rfl,
            dist_attachCycle_inl_inr _ _ (hm' (Fin.last (r' + 1)))]
          have hdr := hd ⟨r', by omega⟩
          have hidx : (⟨(⟨r', by omega⟩ : Fin (r' + 3 - 2)).val + 1, by omega⟩ : Fin (r' + 3)) =
              (Fin.last (r' + 1)).castSucc := by ext; simp
          rw [hidx] at hdr
          have hMr := hm' (Fin.last (r' + 1))
          dsimp [m'] at hMr ⊢; rw [hdN] at *; omega
    let M := m (Fin.last (r + 1)); have hM : 3 ≤ M := hm (Fin.last (r + 1))
    have hN : 1 ≤ 2 * (r + 1) - 1 := by omega
    have hN_eq : 2 * (r + 2) - 1 = (2 * (r + 1) - 1) + 2 := by omega
    let φ_ext := attachCycleBlockCutExtend hconn0 hncut0 B_last0 huB0 hM hN φ₀
      ((congrArg (φ₀ ·) (Fin.ext (by change 2 * (r + 1) - 1 - 1 = 2 * (r + 1) - 2; omega))).trans
        hlast0)
    let φ₁ : pathGraph (2 * (r + 2) - 1) ≃g (attachCycle G₀ u₀ M).blockCutGraph :=
      (pathGraphCongr hN_eq).trans φ_ext
    have hφ₁_lt : ∀ j : Fin (2 * (r + 1) - 1),
        φ₁ ⟨j.val, by omega⟩ = liftAttachBlockCut hconn0 u₀ hM (φ₀ j) := fun j ↦ by
      have hc : pathGraphCongr hN_eq ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
        ext; rw [pathGraphCongr_apply]; simp
      change φ_ext (pathGraphCongr hN_eq ⟨j.val, by omega⟩) = _; rw [hc]
      exact attachCycleBlockCutExtend_apply_lt hconn0 hncut0 B_last0 huB0 hM hN φ₀ _ j
    have hφ₁_cut : φ₁ ⟨2 * r + 1, by omega⟩ = .inr (attachCycleNewCut hconn0 u₀ hM) := by
      have hc : pathGraphCongr hN_eq ⟨2 * r + 1, by omega⟩ = ⟨2 * (r + 1) - 1, by omega⟩ := by
        ext; rw [pathGraphCongr_apply]; dsimp; omega
      change φ_ext (pathGraphCongr hN_eq ⟨2 * r + 1, by omega⟩) = _; rw [hc]
      exact attachCycleBlockCutExtend_apply_cut hconn0 hncut0 B_last0 huB0 hM hN φ₀ _
    have hφ₁_blk : φ₁ ⟨2 * (r + 1), by omega⟩ = .inl (attachCycleNewBlock hconn0 u₀ hM) := by
      have hc : pathGraphCongr hN_eq ⟨2 * (r + 1), by omega⟩ =
          ⟨(2 * (r + 1) - 1) + 1, by omega⟩ := by
        ext; rw [pathGraphCongr_apply]; dsimp; omega
      change φ_ext (pathGraphCongr hN_eq ⟨2 * (r + 1), by omega⟩) = _; rw [hc]
      exact attachCycleBlockCutExtend_apply_blk hconn0 hncut0 B_last0 huB0 hM hN φ₀ _
    let eS := variableCyclicSnakeSuccIso r m d hm'
    refine ⟨eS.symm.connected_iff.mp (connected_attachCycle hconn0 u₀ hM), fun B hBb ↦ ?_,
      φ₁.trans eS.symm.blockCutGraphIso, ?_, fun hk2 ↦ ?_, ?_, ?_⟩
    · rcases (isBlock_attachCycle_iff hconn0 u₀ hM).mp ((eS.isBlock_image_iff (B :=
      B)).mpr hBb) with
        hR | ⟨D, hD, hBD⟩
      · exact ⟨M, hM, ⟨(eS.induce eS.injective.injOn.bijOn_image).trans
          (hR ▸ attachCycleIso G₀ u₀ hM)⟩⟩
      · obtain ⟨n, hn, ⟨ψ⟩⟩ := hB0 D hD
        exact ⟨n, hn, ⟨(eS.induce eS.injective.injOn.bijOn_image).trans
          ((hBD ▸ (attachCycleInlInduceIso G₀ u₀ M D).symm).trans ψ)⟩⟩
    · refine ⟨⟨eS.symm '' (attachCycleNewBlock hconn0 u₀ hM : Set _),
          (eS.symm.isBlock_image_iff).mpr (attachCycleNewBlock hconn0 u₀ hM).2⟩, ?_, ?_⟩
      · simp only [RelIso.trans_apply, show (⟨2 * (r + 2) - 2, by omega⟩ :
            Fin (2 * (r + 2) - 1)) = ⟨2 * (r + 1), by omega⟩ from Fin.ext (by dsimp; omega),
          hφ₁_blk, Iso.blockCutGraphIso_apply_inl]
      · dsimp only; rw [attachCycleNewBlock_coe, variableSnakeLastBlock_succ]
        ext x; rw [Set.mem_image]
        exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · refine ⟨⟨eS.symm (attachCycleNewCut hconn0 u₀ hM : _),
          (eS.symm.isCutVertex_iff).mpr (attachCycleNewCut hconn0 u₀ hM).2⟩, ?_, ?_⟩
      · simp only [RelIso.trans_apply, show (⟨2 * (r + 2) - 3, by omega⟩ :
            Fin (2 * (r + 2) - 1)) = ⟨2 * r + 1, by omega⟩ from Fin.ext (by dsimp; omega),
          hφ₁_cut, Iso.blockCutGraphIso_apply_inr]
      · dsimp only; rw [attachCycleNewCut_coe, variableSnakeLastCut_succ]; rfl
    · intro t B hBt
      have hBt' : φ₁ ⟨2 * t.val, by omega⟩ =
          .inl ⟨eS '' (B : Set _), (eS.isBlock_image_iff).mpr B.2⟩ := by
        have h2 := congrArg eS.blockCutGraphIso hBt
        simpa [RelIso.trans_apply, Iso.blockCutGraphIso_symm, RelIso.apply_symm_apply] using h2
      rcases Fin.eq_castSucc_or_eq_last t with ⟨s, rfl⟩ | rfl
      · have hfin0 := isBlock_finite_of_iso_cycleGraph hB0
        have hs := hφ₁_lt ⟨2 * s.val, by omega⟩
        dsimp at hs; rw [blockAlongPath_spec φ₀ hfin0 s, liftAttachBlockCut_inl] at hs
        have hC_eq : eS '' (B : Set _) = Sum.inl '' (blockAlongPath φ₀ hfin0 s : Set _) := by
          simp only [Fin.val_castSucc] at hBt'
          simpa using congrArg Subtype.val (Sum.inl.inj (hBt'.symm.trans hs))
        obtain ⟨ψ⟩ := hφB0 s _ (blockAlongPath_spec φ₀ hfin0 s)
        exact ⟨(eS.induce eS.injective.injOn.bijOn_image).trans
          ((hC_eq ▸ (attachCycleInlInduceIso G₀ u₀ M _).symm).trans ψ)⟩
      · have hC_eq : eS '' (B : Set _) = attachRightSet u₀ (Fin (M - 1)) := by
          simpa using congrArg Subtype.val (Sum.inl.inj (hBt'.symm.trans hφ₁_blk))
        exact ⟨(eS.induce eS.injective.injOn.bijOn_image).trans
          (hC_eq ▸ attachCycleIso G₀ u₀ hM)⟩
    · intro i c₁ c₂ hc₁ hc₂
      have hc₁' : φ₁ ⟨2 * i.val + 1, by omega⟩ = .inr ⟨eS c₁.1, (eS.isCutVertex_iff).mpr c₁.2⟩ :=
        by have h2 := congrArg eS.blockCutGraphIso hc₁
           simpa [RelIso.trans_apply, Iso.blockCutGraphIso_symm, RelIso.apply_symm_apply] using h2
      have hc₂' : φ₁ ⟨2 * (i.val + 1) + 1, by omega⟩ =
          .inr ⟨eS c₂.1, (eS.isCutVertex_iff).mpr c₂.2⟩ := by
        have h2 := congrArg eS.blockCutGraphIso hc₂
        simpa [RelIso.trans_apply, Iso.blockCutGraphIso_symm, RelIso.apply_symm_apply] using h2
      rw [← eS.dist_eq]
      have hr1 : 1 ≤ r := by have := i.isLt; omega
      have hfin0 := isBlock_finite_of_iso_cycleGraph hB0
      have hc₁_eq : eS c₁.1 = Sum.inl (cutAlongPath φ₀ hfin0 ⟨i.val, by omega⟩).1 := by
        have h1 := hφ₁_lt ⟨2 * i.val + 1, by omega⟩
        dsimp at h1; rw [cutAlongPath_spec φ₀ hfin0 ⟨i.val, by omega⟩, liftAttachBlockCut_inr] at h1
        exact Subtype.ext_iff.mp (Sum.inr.inj (hc₁'.symm.trans h1))
      by_cases hilt : i.val + 1 < r
      · have hc₂_eq : eS c₂.1 = Sum.inl (cutAlongPath φ₀ hfin0 ⟨i.val + 1, by omega⟩).1 := by
          have h2 := hφ₁_lt ⟨2 * (i.val + 1) + 1, by omega⟩
          dsimp at h2
          rw [cutAlongPath_spec φ₀ hfin0 ⟨i.val + 1, by omega⟩, liftAttachBlockCut_inr] at h2
          exact Subtype.ext_iff.mp (Sum.inr.inj (hc₂'.symm.trans h2))
        rw [hc₁_eq, hc₂_eq, dist_attachCycle_inl_inl hconn0 u₀ hM]
        exact hφd0 ⟨i.val, by omega⟩ _ _ (cutAlongPath_spec φ₀ hfin0 ⟨i.val, by omega⟩)
          (cutAlongPath_spec φ₀ hfin0 ⟨i.val + 1, by omega⟩)
      · have hc₂_eq : eS c₂.1 = Sum.inl u₀ := by
          have hidx : (⟨2 * (i.val + 1) + 1, by omega⟩ : Fin (2 * (r + 2) - 1)) =
              ⟨2 * r + 1, by omega⟩ := by ext; dsimp; omega
          rw [hidx] at hc₂'
          exact (Subtype.ext_iff.mp (Sum.inr.inj (hc₂'.symm.trans hφ₁_cut))).trans
            (attachCycleNewCut_coe hconn0 u₀ hM)
        rw [hc₁_eq, hc₂_eq, dist_attachCycle_inl_inl hconn0 u₀ hM]
        have hprev := hdist_last hr1 (cutAlongPath φ₀ hfin0 ⟨i.val, by omega⟩) (by
          have hidx : (⟨2 * (r - 1) + 1, by omega⟩ : Fin (2 * (r + 1) - 1)) =
              ⟨2 * i.val + 1, by omega⟩ := by ext; dsimp; omega
          rw [hidx]; exact cutAlongPath_spec φ₀ hfin0 ⟨i.val, by omega⟩)
        exact hprev.trans (by congr 1; ext; dsimp; omega)

/-- Existence theorem for canonical variable cyclic snakes: when `1 ≤ k`, `∀ t, 3 ≤ m t`, and
`∀ i, 1 ≤ d i ≤ m (i + 1) / 2`, `variableCyclicSnake k m d` satisfies
`IsVariableCyclicSnakeWithString k m d`. -/
theorem isVariableCyclicSnakeWithString_variableCyclicSnake {k : ℕ} (hk : 1 ≤ k)
    {m : Fin k → ℕ} (hm : ∀ t, 3 ≤ m t) {d : Fin (k - 2) → ℕ}
    (hd : ∀ i : Fin (k - 2), 1 ≤ d i ∧ d i ≤ m ⟨i.val + 1, by omega⟩ / 2) :
    (variableCyclicSnake k m d).IsVariableCyclicSnakeWithString k m d := by
  obtain ⟨hconn, hB, φ, -, -, hφB, hφd⟩ := exists_witness_variableCyclicSnake k hk m d hm hd
  exact isVariableCyclicSnakeWithString_iff.mpr ⟨hconn, hk, hm, hB, φ, hφB, hφd⟩

/-- When `1 ≤ k` and `∀ t, 3 ≤ m t`, `variableCyclicSnake k m (fun _ ↦ 1)` is a variable cyclic
snake with cycle sizes `m`. -/
theorem isVariableCyclicSnake_variableCyclicSnake {k : ℕ} (hk : 1 ≤ k)
    {m : Fin k → ℕ} (hm : ∀ t, 3 ≤ m t) :
    (variableCyclicSnake k m (fun _ ↦ 1)).IsVariableCyclicSnake k m :=
  (isVariableCyclicSnakeWithString_variableCyclicSnake hk hm
    fun i ↦ ⟨le_rfl, by have := hm ⟨i.val + 1, by omega⟩; omega⟩).isVariableCyclicSnake

/-- Existence theorem for canonical uniform cyclic snakes: when `1 ≤ k`, `3 ≤ n`, and
`∀ i, 1 ≤ d i ≤ n / 2`, `cyclicSnake k n d` satisfies `IsCyclicSnakeWithString k n d`. -/
theorem isCyclicSnakeWithString_cyclicSnake {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {d : Fin (k - 2) → ℕ} (hd : ∀ i : Fin (k - 2), 1 ≤ d i ∧ d i ≤ n / 2) :
    (cyclicSnake k n d).IsCyclicSnakeWithString k n d := by
  rw [isCyclicSnakeWithString_iff_variable]
  exact ((cyclicSnakeIsoVariable k n d).isVariableCyclicSnakeWithString_iff).mp
    (isVariableCyclicSnakeWithString_variableCyclicSnake hk (fun _ ↦ hn) hd)

/-- When `1 ≤ k`, `3 ≤ n`, and `∀ i, 1 ≤ d i ≤ n / 2`, `cyclicSnake k n d` is a `(k, n)`-cyclic
snake. -/
theorem isCyclicSnake_cyclicSnake {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    {d : Fin (k - 2) → ℕ} (hd : ∀ i : Fin (k - 2), 1 ≤ d i ∧ d i ≤ n / 2) :
    (cyclicSnake k n d).IsCyclicSnake k n :=
  (isCyclicSnakeWithString_cyclicSnake hk hn hd).isCyclicSnake

end CanonicalModel

end SimpleGraph
