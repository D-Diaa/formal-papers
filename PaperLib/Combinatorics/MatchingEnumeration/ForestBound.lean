/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.MatchingEnergy
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Matching Enumeration on Paths, Cycles, and Forests

Isolated-vertex and pendant-edge deletion recurrences for `SimpleGraph.edgeMatchingCount`,
exact recurrences and closed-form binomial formulas for path graphs `SimpleGraph.pathGraph` and
cycle graphs `SimpleGraph.cycleGraph`, injective homomorphism monotonicity and strictness
characterizations for `SimpleGraph.MatchingLe` and `SimpleGraph.MatchingLt`, Gutman's theorem
bounding every finite forest (acyclic simple graph) coefficientwise by the path graph on the
same number of vertices (with immediate corollaries for `SimpleGraph.matchingEnergy` and
`SimpleGraph.hosoyaIndex`), and concrete witnesses on the claw `K_{1,3}` and `SimpleGraph.pawGraph`.

## Main declarations

* **Isolated-vertex and pendant-edge recurrences**:
  `SimpleGraph.edgeMatchingCount_induce_erase_of_degree_eq_zero`,
  `SimpleGraph.edgeMatchingCount_eq_induce_erase_add_of_degree_eq_one`.
* **Path and cycle matching enumeration**:
  `SimpleGraph.edgeMatchingCount_pathGraph_zero_verts`,
  `SimpleGraph.edgeMatchingCount_pathGraph_one_vert`,
  `SimpleGraph.edgeMatchingCount_pathGraph_two_verts`,
  `SimpleGraph.edgeMatchingCount_pathGraph_rec`,
  `SimpleGraph.edgeMatchingCount_pathGraph`,
  `SimpleGraph.edgeMatchingCount_cycleGraph_eq_pathGraph`,
  `SimpleGraph.edgeMatchingCount_cycleGraph_rec`,
  `SimpleGraph.edgeMatchingCount_cycleGraph`.
* **Path and cycle matching quasi-order monotonicity**:
  `SimpleGraph.pathGraph_matchingLe_of_le`, `SimpleGraph.pathGraph_matchingLt_of_lt`,
  `SimpleGraph.pathGraph_sum_matchingLe`, `SimpleGraph.pathGraph_matchingLt_cycleGraph`.
* **Injective homomorphism monotonicity and strictness characterization**:
  `SimpleGraph.edgeMatchingCount_le_of_injective_hom`,
  `SimpleGraph.matchingLe_of_injective_hom`,
  `SimpleGraph.matchingLt_of_injective_hom_of_card_edgeFinset_lt`,
  `SimpleGraph.edgeMatchingCount_lt_iff_exists_not_isEdgeMatching`.
* **Gutman's forest-by-path extremality theorem**:
  `SimpleGraph.IsAcyclic.exists_degree_eq_one_of_adj`,
  `SimpleGraph.IsAcyclic.edgeMatchingCount_le_pathGraph`,
  `SimpleGraph.IsAcyclic.matchingLe_pathGraph`,
  `SimpleGraph.IsAcyclic.matchingEnergy_le_pathGraph`,
  `SimpleGraph.IsAcyclic.hosoyaIndex_le_pathGraph`.
* **Concrete witnesses**:
  `SimpleGraph.edgeMatchingCount_pathGraph_four_two`,
  `SimpleGraph.matchingLt_completeBipartiteGraph_one_three_pathGraph_four`,
  `SimpleGraph.pathGraph_four_lt_pawGraph`, `SimpleGraph.pawGraph_connected`,
  `SimpleGraph.not_isAcyclic_pawGraph`, `SimpleGraph.edgeMatchingCount_pawGraph_two`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Isolated-Vertex and Pendant-Edge Deletion Recurrences -/

section DeletionRecurrences

variable {V : Type*}

private def induceSetCongrIso (G : SimpleGraph V) {s t : Set V} (hst : s = t) :
    G.induce s ≃g G.induce t where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.1, hst ▸ w.2⟩
      invFun := fun w ↦ ⟨w.1, hst.symm ▸ w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma card_subtype_ne [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun _ ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_subtype_ne_pair [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v) (fun _ ↦ by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

/-- Deleting an isolated vertex `v` (`G.degree v = 0`) leaves every `k`-edge matching count
unchanged: `m_k(G) = m_k(G - v)`. -/
theorem edgeMatchingCount_induce_erase_of_degree_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.degree v = 0) (k : ℕ) :
    G.edgeMatchingCount k = (G.induce {w : V | w ≠ v}).edgeMatchingCount k := by
  cases k with
  | zero => simp
  | succ t =>
    have hne : G.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by rw [G.card_neighborFinset_eq_degree, hv])
    have hrec := G.edgeMatchingCount_eq_induce_add_sum_neighbors v t
    rw [hne, Finset.sum_empty, add_zero] at hrec
    exact hrec

/-- Deleting a pendant vertex `v` (`G.degree v = 1`) with unique neighbor `u` decomposes `m_k(G)`
for `1 ≤ k` as `m_k(G - v) + m_{k - 1}(G - u - v)`. -/
theorem edgeMatchingCount_eq_induce_erase_add_of_degree_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hv : G.degree v = 1) (huv : G.Adj u v)
    {k : ℕ} (hk : 1 ≤ k) :
    G.edgeMatchingCount k =
      (G.induce {w : V | w ≠ v}).edgeMatchingCount k +
        (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeMatchingCount (k - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hv])
  have hux : u = x := Finset.mem_singleton.mp (hx ▸ (G.mem_neighborFinset v u).mpr huv.symm)
  have hnv : G.neighborFinset v = {u} := hx.trans (by rw [hux])
  have hrec := G.edgeMatchingCount_eq_induce_add_sum_neighbors v t
  rw [hnv, Finset.sum_singleton] at hrec
  have hset : ({w : V | w ≠ v ∧ w ≠ u} : Set V) = {w : V | w ≠ u ∧ w ≠ v} := by
    ext w; simp [and_comm]
  rw [hrec, Nat.add_sub_cancel, (induceSetCongrIso G hset).edgeMatchingCount_eq t]

end DeletionRecurrences

/-! ### 2. Path and Cycle Matching Recurrences and Closed Forms -/

section PathAndCycleCounts

/-- Base value: the empty path `pathGraph 0` has `1` matching of size `0` and `0` for `k ≥ 1`. -/
@[simp]
theorem edgeMatchingCount_pathGraph_zero_verts (k : ℕ) :
    (pathGraph 0).edgeMatchingCount k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ t => simp [edgeMatchingCount_eq_zero_of_gt]

/-- Base value: the 1-vertex path `pathGraph 1` has `1` matching of size `0` and `0` for `k ≥ 1`. -/
@[simp]
theorem edgeMatchingCount_pathGraph_one_vert (k : ℕ) :
    (pathGraph 1).edgeMatchingCount k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ t =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact edgeMatchingCount_eq_zero_of_gt _ (by simp; omega)

/-- Base value: the 2-vertex path `pathGraph 2` has `m_0 = m_1 = 1` and `m_k = 0` for `k ≥ 2`. -/
theorem edgeMatchingCount_pathGraph_two_verts (k : ℕ) :
    (pathGraph 2).edgeMatchingCount k = if k ≤ 1 then 1 else 0 := by
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · obtain rfl : k = 0 := by omega
    simp
  · subst hk1
    rw [edgeMatchingCount_one]
    decide
  · simp only [show ¬ k ≤ 1 by omega, ↓reduceIte]
    exact edgeMatchingCount_eq_zero_of_gt _ (by simp; omega)

private def pathGraphInduceEraseZeroIso {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).induce {w : Fin n | w ≠ ⟨0, hn⟩} ≃g pathGraph (n - 1) where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.1.val - 1, by
        have := Fin.val_ne_of_ne w.2; dsimp at *; omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩, by simp [Fin.ext_iff]⟩
      left_inv := fun w ↦ by
        have := Fin.val_ne_of_ne w.2; ext; dsimp at *; omega
      right_inv := fun _ ↦ by ext; dsimp }
  map_rel_iff' := fun {a b} ↦ by
    change (pathGraph (n - 1)).Adj _ _ ↔ (pathGraph n).Adj a.1 b.1
    have := Fin.val_ne_of_ne a.2
    have := Fin.val_ne_of_ne b.2
    simp only [pathGraph_adj] at *; dsimp at *; omega

private def pathGraphInduceDropTwoIso {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).induce {w : Fin n | w ≠ ⟨1, by omega⟩ ∧ w ≠ ⟨0, by omega⟩} ≃g
      pathGraph (n - 2) where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.1.val - 2, by
        have := Fin.val_ne_of_ne w.2.1; have := Fin.val_ne_of_ne w.2.2; dsimp at *; omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 2, by omega⟩, ⟨by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩⟩
      left_inv := fun w ↦ by
        have := Fin.val_ne_of_ne w.2.1; have := Fin.val_ne_of_ne w.2.2; ext; dsimp at *; omega
      right_inv := fun _ ↦ by ext; dsimp; omega }
  map_rel_iff' := fun {a b} ↦ by
    change (pathGraph (n - 2)).Adj _ _ ↔ (pathGraph n).Adj a.1 b.1
    have := Fin.val_ne_of_ne a.2.1; have := Fin.val_ne_of_ne a.2.2
    have := Fin.val_ne_of_ne b.2.1; have := Fin.val_ne_of_ne b.2.2
    simp only [pathGraph_adj] at *; dsimp at *; omega

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnf : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    dsimp; omega
  rw [hnf, Finset.card_singleton]

/-- Path matching recurrence: for `2 ≤ n` and `1 ≤ k`,
`m_k(P_n) = m_k(P_{n - 1}) + m_{k - 1}(P_{n - 2})`. -/
theorem edgeMatchingCount_pathGraph_rec {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (pathGraph n).edgeMatchingCount k =
      (pathGraph (n - 1)).edgeMatchingCount k +
        (pathGraph (n - 2)).edgeMatchingCount (k - 1) := by
  have hadj : (pathGraph n).Adj ⟨1, by omega⟩ ⟨0, by omega⟩ := pathGraph_adj.mpr (Or.inr rfl)
  rw [edgeMatchingCount_eq_induce_erase_add_of_degree_eq_one (degree_pathGraph_zero hn) hadj hk,
    (pathGraphInduceEraseZeroIso (by omega : 1 ≤ n)).edgeMatchingCount_eq k,
    (pathGraphInduceDropTwoIso hn).edgeMatchingCount_eq (k - 1)]

/-- Closed form for `k`-edge matchings in `pathGraph n`:
`m_k(P_n) = (n - k).choose k` when `k ≤ n`, and `0` otherwise. -/
theorem edgeMatchingCount_pathGraph (n k : ℕ) :
    (pathGraph n).edgeMatchingCount k = if k ≤ n then (n - k).choose k else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · cases k <;> simp
    · cases k with
      | zero => simp
      | succ t =>
        rw [edgeMatchingCount_pathGraph_one_vert]
        by_cases ht : t + 1 ≤ 1
        · obtain rfl : t = 0 := by omega
          simp
        · simp [ht]
    · cases k with
      | zero => simp
      | succ t =>
        rw [edgeMatchingCount_pathGraph_rec hn2 (Nat.succ_pos t),
          Nat.succ_sub_one, ih (n - 1) (by omega) (t + 1), ih (n - 2) (by omega) t]
        by_cases hkn : t + 1 ≤ n
        · rcases eq_or_lt_of_le hkn with rfl | hlt
          · simp only [le_refl, ↓reduceIte, Nat.add_sub_cancel_right, show ¬ t + 1 ≤ t by omega,
              show ¬ t ≤ t + 1 - 2 by omega, Nat.sub_self, zero_add]
            exact (Nat.choose_eq_zero_of_lt (by omega : 0 < t + 1)).symm
          · simp only [hkn, ↓reduceIte, show t + 1 ≤ n - 1 by omega, show t ≤ n - 2 by omega]
            set r := n - (t + 1) - 1
            have hr1 : n - 1 - (t + 1) = r := by omega
            have hr2 : n - 2 - t = r := by omega
            have hr3 : n - (t + 1) = r + 1 := by omega
            rw [hr1, hr2, hr3, Nat.choose_succ_succ, add_comm]
        · simp [hkn, show ¬ t + 1 ≤ n - 1 by omega, show ¬ t ≤ n - 2 by omega]

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin n,
      (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
    intro a b; have := a.isLt; have := b.isLt
    rcases le_or_gt b a with hba | hab
    · rw [Fin.sub_val_of_le hba]; omega
    · rw [Fin.coe_sub_iff_lt.mpr hab]; omega
  rw [hsub u v, hsub v u]; tauto

private def cycleGraphDeleteEdgeIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).deleteEdges {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} ≃g pathGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.refl_apply, deleteEdges_adj, Set.mem_singleton_iff, pathGraph_adj,
      cycleGraph_adj_iff_val hn, Sym2.eq_iff, Fin.ext_iff]
    have := a.isLt; have := b.isLt; omega

private def cycleGraphInduceDropEdgeIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).induce {w : Fin n | w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨n - 1, by omega⟩} ≃g
      pathGraph (n - 2) where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.1.val - 1, by
        have := Fin.val_ne_of_ne w.2.1; have := Fin.val_ne_of_ne w.2.2; dsimp at *; omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩,
        ⟨by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega⟩⟩
      left_inv := fun w ↦ by have := Fin.val_ne_of_ne w.2.1; ext; dsimp at *; omega
      right_inv := fun _ ↦ by ext; dsimp }
  map_rel_iff' := fun {a b} ↦ by
    change (pathGraph (n - 2)).Adj _ _ ↔ (cycleGraph n).Adj a.1 b.1
    rw [pathGraph_adj, cycleGraph_adj_iff_val hn]
    have := Fin.val_ne_of_ne a.2.1; have := Fin.val_ne_of_ne a.2.2
    have := Fin.val_ne_of_ne b.2.1; have := Fin.val_ne_of_ne b.2.2
    dsimp at *; omega

/-- Cycle-to-path decomposition: for `3 ≤ n` and `1 ≤ k`,
`m_k(C_n) = m_k(P_n) + m_{k - 1}(P_{n - 2})`. -/
theorem edgeMatchingCount_cycleGraph_eq_pathGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (cycleGraph n).edgeMatchingCount k =
      (pathGraph n).edgeMatchingCount k + (pathGraph (n - 2)).edgeMatchingCount (k - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    (cycleGraph_adj_iff_val hn _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  classical
  rw [(cycleGraph n).edgeMatchingCount_eq_deleteEdges_add_induce hadj t,
    (cycleGraphDeleteEdgeIso hn).edgeMatchingCount_eq (t + 1),
    (cycleGraphInduceDropEdgeIso hn).edgeMatchingCount_eq t, Nat.add_sub_cancel]

/-- Cycle matching recurrence: for `5 ≤ n` and `1 ≤ k`,
`m_k(C_n) = m_k(C_{n - 1}) + m_{k - 1}(C_{n - 2})`. -/
theorem edgeMatchingCount_cycleGraph_rec {n k : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k) :
    (cycleGraph n).edgeMatchingCount k =
      (cycleGraph (n - 1)).edgeMatchingCount k +
        (cycleGraph (n - 2)).edgeMatchingCount (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [edgeMatchingCount_cycleGraph_eq_pathGraph (by omega) le_rfl,
      edgeMatchingCount_cycleGraph_eq_pathGraph (by omega) le_rfl,
      Nat.sub_self, edgeMatchingCount_zero, edgeMatchingCount_zero, edgeMatchingCount_zero,
      edgeMatchingCount_pathGraph n 1, edgeMatchingCount_pathGraph (n - 1) 1]
    simp only [show 1 ≤ n by omega, show 1 ≤ n - 1 by omega, ↓reduceIte,
      Nat.choose_one_right]
    omega
  · rw [edgeMatchingCount_cycleGraph_eq_pathGraph (by omega) hk,
      edgeMatchingCount_cycleGraph_eq_pathGraph (by omega) hk,
      edgeMatchingCount_cycleGraph_eq_pathGraph (by omega) (by omega : 1 ≤ k - 1),
      edgeMatchingCount_pathGraph_rec (n := n) (by omega) hk,
      edgeMatchingCount_pathGraph_rec (n := n - 2) (by omega) (by omega : 1 ≤ k - 1),
      show n - 2 - 1 = n - 1 - 2 by omega]
    omega

/-- Closed form for `k`-edge matchings in `cycleGraph n` for `3 ≤ n` and `1 ≤ k`:
`m_k(C_n) = (n - k).choose k + (n - 1 - k).choose (k - 1)` when `k ≤ n`, and `0` otherwise. -/
theorem edgeMatchingCount_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (cycleGraph n).edgeMatchingCount k =
      if k ≤ n then (n - k).choose k + (n - 1 - k).choose (k - 1) else 0 := by
  rw [edgeMatchingCount_cycleGraph_eq_pathGraph hn hk,
    edgeMatchingCount_pathGraph n k, edgeMatchingCount_pathGraph (n - 2) (k - 1)]
  by_cases hkn : k ≤ n
  · rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp only [le_refl, ↓reduceIte, show ¬ k - 1 ≤ k - 2 by omega, add_zero, Nat.sub_self,
        show k - 1 - k = 0 by omega]
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k - 1), add_zero]
    · simp only [hkn, ↓reduceIte, show k - 1 ≤ n - 2 by omega]
      rw [show n - 2 - (k - 1) = n - 1 - k by omega]
  · simp [hkn, show ¬ k - 1 ≤ n - 2 by omega]

end PathAndCycleCounts

/-! ### 3. Injective Graph Homomorphism Monotonicity and Path/Cycle Quasi-Order -/

section HomomorphismAndQuasiOrder

variable {V W : Type*}

private lemma disjoint_toFinset_sym2Map_iff [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (e₁ e₂ : Sym2 V) :
    Disjoint (f.sym2Map e₁).toFinset (f.sym2Map e₂).toFinset ↔
      Disjoint e₁.toFinset e₂.toFinset := by
  refine ⟨fun hd ↦ Finset.disjoint_left.mpr fun u h₁ h₂ ↦ Finset.disjoint_left.mp hd
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp h₁, rfl⟩))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp h₂, rfl⟩)),
    fun hd ↦ Finset.disjoint_left.mpr fun w h₁ h₂ ↦ ?_⟩
  obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₁)
  obtain ⟨u₂, hu₂, hu_eq⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₂)
  exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hu₁)
    (Sym2.mem_toFinset.mpr (f.injective hu_eq ▸ hu₂))

private lemma isEdgeMatching_map_hom {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {k : ℕ} {M : Finset (Sym2 V)}
    (hM : H.IsEdgeMatching k M) :
    G.IsEdgeMatching k (M.map (⟨f, hf⟩ : V ↪ W).sym2Map) := by
  classical
  let emb : V ↪ W := ⟨f, hf⟩
  rw [isEdgeMatching_iff_card] at hM ⊢
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, by rw [Finset.card_map, hM.2.2]⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    have hadj := hM.1 a ha
    induction a using Sym2.ind with | _ x y => exact f.map_adj hadj
  · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp h₂
    exact (disjoint_toFinset_sym2Map_iff emb a₁ a₂).mpr
      (hM.2.1 ha₁ ha₂ fun h ↦ hne (congrArg _ h))

/-- Injective graph homomorphisms preserve `k`-edge matching bounds:
if `f : H →g G` is injective, then `m_k(H) ≤ m_k(G)`. -/
theorem edgeMatchingCount_le_of_injective_hom [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) (k : ℕ) :
    H.edgeMatchingCount k ≤ G.edgeMatchingCount k := by
  classical
  let emb : V ↪ W := ⟨f, hf⟩
  rw [edgeMatchingCount_eq_card_edgeMatchings, edgeMatchingCount_eq_card_edgeMatchings]
  refine Finset.card_le_card_of_injOn (fun M ↦ M.map emb.sym2Map)
    (fun M hM ↦ mem_edgeMatchings_iff.mpr (isEdgeMatching_map_hom f hf
      (mem_edgeMatchings_iff.mp hM)))
    (fun _ _ _ _ heq ↦ Finset.map_injective emb.sym2Map heq)

/-- An injective graph homomorphism `f : H →g G` induces `H.MatchingLe G`. -/
theorem matchingLe_of_injective_hom [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) :
    H.MatchingLe G :=
  fun k ↦ edgeMatchingCount_le_of_injective_hom f hf k

/-- An injective graph homomorphism `f : H →g G` from a graph with strictly fewer edges induces
the strict matching quasi-order `H.MatchingLt G`. -/
theorem matchingLt_of_injective_hom_of_card_edgeFinset_lt [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H →g G) (hf : Function.Injective f) (hlt : #H.edgeFinset < #G.edgeFinset) :
    H.MatchingLt G :=
  matchingLt_iff.mpr ⟨matchingLe_of_injective_hom f hf, 1,
    by simpa only [edgeMatchingCount_one] using hlt⟩

/-- For a spanning subgraph `H ≤ G`, strict inequality `m_k(H) < m_k(G)` holds if and only if
`G` admits a `k`-edge matching that is not a `k`-edge matching of `H`. -/
theorem edgeMatchingCount_lt_iff_exists_not_isEdgeMatching [Fintype V]
    {H G : SimpleGraph V} (hHG : H ≤ G) (k : ℕ) :
    H.edgeMatchingCount k < G.edgeMatchingCount k ↔
      ∃ M, G.IsEdgeMatching k M ∧ ¬ H.IsEdgeMatching k M := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings, edgeMatchingCount_eq_card_edgeMatchings]
  have hsub : H.edgeMatchings k ⊆ G.edgeMatchings k := fun _ hM ↦
    mem_edgeMatchings_iff.mpr ((mem_edgeMatchings_iff.mp hM).of_le hHG)
  constructor
  · intro hlt
    have hss : H.edgeMatchings k ⊂ G.edgeMatchings k :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨M, hMG, hMH⟩ := Finset.exists_of_ssubset hss
    exact ⟨M, mem_edgeMatchings_iff.mp hMG, fun h ↦ hMH (mem_edgeMatchings_iff.mpr h)⟩
  · rintro ⟨M, hMG, hMH⟩
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ hMH (mem_edgeMatchings_iff.mp (heq ▸ mem_edgeMatchings_iff.mpr hMG))⟩)

/-- Path matching quasi-order monotonicity:
if `m ≤ n`, then `(pathGraph m).MatchingLe (pathGraph n)`. -/
theorem pathGraph_matchingLe_of_le {m n : ℕ} (hmn : m ≤ n) :
    (pathGraph m).MatchingLe (pathGraph n) := by
  let f : pathGraph m →g pathGraph n :=
    { toFun := Fin.castLE hmn
      map_rel' := by intro a b hab; simp only [pathGraph_adj] at hab ⊢; exact hab }
  exact matchingLe_of_injective_hom f (Fin.castLE_injective hmn)

/-- Strict path matching quasi-order monotonicity: if `m < n` and `2 ≤ n`, then
`(pathGraph m).MatchingLt (pathGraph n)`. -/
theorem pathGraph_matchingLt_of_lt {m n : ℕ} (hmn : m < n) (hn : 2 ≤ n) :
    (pathGraph m).MatchingLt (pathGraph n) := by
  refine matchingLt_iff.mpr ⟨pathGraph_matchingLe_of_le hmn.le, 1, ?_⟩
  rw [edgeMatchingCount_pathGraph, edgeMatchingCount_pathGraph]
  simp only [show 1 ≤ n by omega, ↓reduceIte, Nat.choose_one_right]
  by_cases hm : 1 ≤ m
  · simp [hm, show m - 1 < n - 1 by omega]
  · simp [hm, show 0 < n - 1 by omega]

/-- Disjoint union of two paths is bounded in the matching quasi-order by the concatenated path:
`(pathGraph a ⊕g pathGraph b).MatchingLe (pathGraph (a + b))`. -/
theorem pathGraph_sum_matchingLe (a b : ℕ) :
    (pathGraph a ⊕g pathGraph b).MatchingLe (pathGraph (a + b)) := by
  let f : pathGraph a ⊕g pathGraph b →g pathGraph (a + b) :=
    { toFun := fun
        | .inl i => ⟨i.val, by omega⟩
        | .inr j => ⟨a + j.val, by omega⟩
      map_rel' := by
        rintro (i₁ | j₁) (i₂ | j₂) hadj
        · rw [sum_adj_inl] at hadj
          simp only [pathGraph_adj] at hadj ⊢
          exact hadj
        · simp at hadj
        · simp at hadj
        · rw [sum_adj_inr] at hadj
          simp only [pathGraph_adj] at hadj ⊢
          omega }
  refine matchingLe_of_injective_hom f ?_
  rintro (i₁ | j₁) (i₂ | j₂) h
  · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj h))
  · exfalso; have := Fin.mk.inj h; omega
  · exfalso; have := Fin.mk.inj h; omega
  · exact congrArg Sum.inr (Fin.ext (by have := Fin.mk.inj h; omega))

/-- For `3 ≤ n`, the path `pathGraph n` lies strictly below `cycleGraph n` in the matching
quasi-order. -/
theorem pathGraph_matchingLt_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).MatchingLt (cycleGraph n) := by
  refine matchingLt_of_lt (lt_of_le_of_ne pathGraph_le_cycleGraph fun heq ↦ ?_)
  have hc : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    (cycleGraph_adj_iff_val hn _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hp : (pathGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := heq ▸ hc
  simp only [pathGraph_adj] at hp
  omega

end HomomorphismAndQuasiOrder

/-! ### 4. Gutman's Forest-by-Path Matching Upper Bound -/

section ForestBound

/-- Every finite acyclic graph (`G.IsAcyclic`) containing at least one edge `G.Adj a b` has a
vertex of degree `1` (a leaf). -/
theorem IsAcyclic.exists_degree_eq_one_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {a b : V} (hab : G.Adj a b) :
    ∃ v : V, G.degree v = 1 := by
  classical
  let c : G.ConnectedComponent := G.connectedComponentMk a
  have ha : a ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
  have hb : b ∈ c.supp := (c.mem_supp_congr_adj hab).mp ha
  have hnt : Nontrivial c.supp := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab.ne (congrArg Subtype.val h)⟩⟩
  have htree : c.toSimpleGraph.IsTree := hG.isTree_connectedComponent c
  obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
  refine ⟨v.1, ?_⟩
  rw [← G.card_neighborFinset_eq_degree, ← hv, ← c.toSimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ ⟨w, (c.mem_supp_congr_adj (by
      exact (G.mem_neighborFinset v.1 w).mp (by assumption))).mp v.2⟩) ?_ ?_ ?_
  · intro w hw
    exact ((c.toSimpleGraph).mem_neighborFinset v _).mpr
      ((c.toSimpleGraph_adj v.2 _).mpr ((G.mem_neighborFinset v.1 w).mp hw))
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro w hw
    exact ⟨w.1, (G.mem_neighborFinset v.1 w.1).mpr
      ((c.toSimpleGraph_adj v.2 w.2).mp (((c.toSimpleGraph).mem_neighborFinset v w).mp hw)),
      Subtype.ext rfl⟩

private lemma isAcyclic_edgeMatchingCount_le_pathGraph_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsAcyclic → ∀ k : ℕ,
        G.edgeMatchingCount k ≤ (pathGraph n).edgeMatchingCount k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hn hG k
    cases k with
    | zero => simp
    | succ t =>
      classical
      by_cases hadj : ∃ a b : V, G.Adj a b
      · obtain ⟨a, b, hab⟩ := hadj
        have hn2 : 2 ≤ n := hn ▸ Fintype.one_lt_card_iff.mpr ⟨a, b, hab.ne⟩
        obtain ⟨v, hv⟩ := hG.exists_degree_eq_one_of_adj hab
        obtain ⟨u, hu⟩ := Finset.card_pos.mp
          (by rw [G.card_neighborFinset_eq_degree, hv]; exact zero_lt_one :
            0 < #(G.neighborFinset v))
        have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
        have hrec := G.edgeMatchingCount_eq_induce_erase_add_of_degree_eq_one hv huv
          (Nat.succ_pos t)
        have hc1 : Fintype.card {w : V | w ≠ v} = n - 1 := by
          rw [card_subtype_ne, hn]
        have hc2 : Fintype.card {w : V | w ≠ u ∧ w ≠ v} = n - 2 := by
          rw [card_subtype_ne_pair huv.ne, hn]
        have hle1 := ih (n - 1) (by omega) (G.induce {w : V | w ≠ v}) hc1 (hG.induce _) (t + 1)
        have hle2 := ih (n - 2) (by omega) (G.induce {w : V | w ≠ u ∧ w ≠ v}) hc2 (hG.induce _) t
        rw [hrec, Nat.succ_eq_add_one, Nat.add_sub_cancel]
        calc (G.induce {w : V | w ≠ v}).edgeMatchingCount (t + 1) +
              (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeMatchingCount t
            ≤ (pathGraph (n - 1)).edgeMatchingCount (t + 1) +
                (pathGraph (n - 2)).edgeMatchingCount t := add_le_add hle1 hle2
          _ = (pathGraph n).edgeMatchingCount t.succ := by
              rw [edgeMatchingCount_pathGraph_rec hn2 (Nat.succ_pos t), Nat.succ_sub_one]
      · push Not at hadj
        have hbot : G = ⊥ := by
          ext x y; simp only [bot_adj, iff_false]; exact hadj x y
        subst hbot
        have h0 : (⊥ : SimpleGraph V).edgeMatchingCount (t + 1) = 0 := by
          rw [edgeMatchingCount_eq_card_edgeMatchings, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro M hM
          have hM' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hM)
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hM'.2.2]; exact Nat.succ_pos t)
          simpa using hM'.1 e he
        rw [h0]
        exact Nat.zero_le _

/-- **Gutman's Forest-by-Path Matching Inequality**: every finite acyclic graph (forest) `G` on `n`
vertices has at most as many `k`-edge matchings as the path graph `pathGraph n` for every `k`. -/
theorem IsAcyclic.edgeMatchingCount_le_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (k : ℕ) :
    G.edgeMatchingCount k ≤ (pathGraph (Fintype.card V)).edgeMatchingCount k :=
  isAcyclic_edgeMatchingCount_le_pathGraph_aux (Fintype.card V) G rfl hG k

/-- **Gutman's Forest-by-Path Quasi-Order Bound**: every finite acyclic graph `G` satisfies
`G.MatchingLe (pathGraph (Fintype.card V))`. -/
theorem IsAcyclic.matchingLe_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.MatchingLe (pathGraph (Fintype.card V)) :=
  fun k ↦ hG.edgeMatchingCount_le_pathGraph k

/-- **Gutman's Forest-by-Path Matching Energy Bound**: among all forests on `n` vertices, the path
`pathGraph n` maximizes matching energy:
`G.matchingEnergy ≤ (pathGraph (Fintype.card V)).matchingEnergy`. -/
theorem IsAcyclic.matchingEnergy_le_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.matchingEnergy ≤ (pathGraph (Fintype.card V)).matchingEnergy :=
  hG.matchingLe_pathGraph.matchingEnergy_le

/-- **Gutman's Forest-by-Path Hosoya Index Bound**: among all forests on `n` vertices, the path
`pathGraph n` maximizes the total matching count:
`G.hosoyaIndex ≤ (pathGraph (Fintype.card V)).hosoyaIndex`. -/
theorem IsAcyclic.hosoyaIndex_le_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.hosoyaIndex ≤ (pathGraph (Fintype.card V)).hosoyaIndex :=
  hG.matchingLe_pathGraph.hosoyaIndex_le

end ForestBound

/-! ### 5. Concrete Nontrivial Witnesses and Sharpness -/

section Witnesses

private def clawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h2 h1)⟩

private theorem clawGraph_adj_iff (u v : Fin 4) :
    clawGraph.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

private local instance instDecidableRelClawGraphAdj : DecidableRel clawGraph.Adj := fun u v ↦
  decidable_of_iff ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)) (clawGraph_adj_iff u v).symm

private def clawGraphIsoCompleteBipartite :
    clawGraph ≃g completeBipartiteGraph (Fin 1) (Fin 3) where
  toEquiv :=
    { toFun := fun
        | 0 => .inl 0
        | 1 => .inr 0
        | 2 => .inr 1
        | 3 => .inr 2
      invFun := fun
        | .inl _ => 0
        | .inr j => ⟨j.val + 1, by omega⟩
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i; rfl
        · fin_cases j <;> rfl }
  map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> simp [clawGraph_adj_iff]

private theorem isTree_clawGraph : clawGraph.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ x : Fin 4, clawGraph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact ((clawGraph_adj_iff 0 1).mpr (by decide)).reachable
      · exact ((clawGraph_adj_iff 0 2).mpr (by decide)).reachable
      · exact ((clawGraph_adj_iff 0 3).mpr (by decide)).reachable
    exact (h0 u).symm.trans (h0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
    decide

private theorem edgeMatchingCount_clawGraph_two : clawGraph.edgeMatchingCount 2 = 0 := by
  rw [clawGraphIsoCompleteBipartite.edgeMatchingCount_eq, edgeMatchingCount_completeBipartiteGraph]
  decide

/-- The `4`-vertex path `pathGraph 4` has `1` matching of size `2`. -/
theorem edgeMatchingCount_pathGraph_four_two : (pathGraph 4).edgeMatchingCount 2 = 1 := by
  rw [edgeMatchingCount_pathGraph]; decide

private theorem matchingLt_clawGraph_pathGraph_four : clawGraph.MatchingLt (pathGraph 4) := by
  refine matchingLt_iff.mpr ⟨isTree_clawGraph.isAcyclic.matchingLe_pathGraph, 2, ?_⟩
  rw [edgeMatchingCount_clawGraph_two, edgeMatchingCount_pathGraph_four_two]
  exact zero_lt_one

/-- Strict inequality witness for Gutman's bound: `K_{1,3} = completeBipartiteGraph (Fin 1) (Fin 3)`
is a `4`-vertex tree satisfying `K_{1,3} ≺ P_4`. -/
theorem matchingLt_completeBipartiteGraph_one_three_pathGraph_four :
    (completeBipartiteGraph (Fin 1) (Fin 3)).MatchingLt (pathGraph 4) :=
  clawGraphIsoCompleteBipartite.symm.matchingLe.trans_matchingLt matchingLt_clawGraph_pathGraph_four

/-- Proper spanning subgraph inclusion `pathGraph 4 < pawGraph`. -/
theorem pathGraph_four_lt_pawGraph : pathGraph 4 < pawGraph := by
  refine lt_of_le_of_ne (fun u v h ↦ ?_) fun heq ↦ ?_
  · fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj, pawGraph_adj]
  · have h02 : pawGraph.Adj 0 2 := (pawGraph_adj 0 2).mpr (by decide)
    have hp : (pathGraph 4).Adj 0 2 := heq ▸ h02
    simp [pathGraph_adj] at hp

/-- `pawGraph` is connected. -/
theorem pawGraph_connected : pawGraph.Connected :=
  (connected_pathGraph_add_one 3).mono pathGraph_four_lt_pawGraph.le

/-- `pawGraph` is not acyclic (it contains the `3`-cycle `0 - 1 - 2 - 0`). -/
theorem not_isAcyclic_pawGraph : ¬ pawGraph.IsAcyclic := by
  intro h
  have hle := h.ncard_edgeSet_add_one_le_card
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hc : #pawGraph.edgeFinset = 4 := by decide
  omega

/-- Non-strictness witness at fixed `k = 2`: although `pathGraph 4 < pawGraph` is a proper
spanning connected subgraph inclusion, both graphs have `m_2 = 1`. -/
theorem edgeMatchingCount_pawGraph_two : pawGraph.edgeMatchingCount 2 = 1 := by
  have h2 := pawGraph.edgeMatchingCount_two
  have he : #pawGraph.edgeFinset = 4 := by decide
  have hdeg : ∑ v : Fin 4, (pawGraph.degree v).choose 2 = 5 := by decide
  have hch : (4 : ℕ).choose 2 = 6 := by decide
  rw [he, hdeg, hch] at h2
  omega

end Witnesses

end SimpleGraph
