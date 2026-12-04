/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Subdivided Complete Bipartite Graphs and Equitable Subdivision Quotient Matrices

Develops the family of edge-subdivided complete bipartite graphs $S_r(K_{a,b})$ and the
symmetrized equitable quotient matrices governing odd subdivisions $S_{2k-1}(K_{2,b})$ under
standard Lean axioms:

1. **Subdivided complete bipartite graphs** $S_r(K_{a,b})$ (`SimpleGraph.subdivCompleteBipartite`):
   obtained from $K_{a,b}$ by replacing one edge with an internal path of $r$ vertices, with
   decidable adjacency, part-swap symmetry `SimpleGraph.subdivCompleteBipartiteCommIso`, vertex
   degrees and edge count $ab + r$, connectivity, absence of isolated vertices, cycle isomorphisms
   $S_1(K_{2,2}) \cong C_5$ and $S_3(K_{2,2}) \cong C_7$, exclusion of all odd cycles of length
   strictly below $r + 4$ (`SimpleGraph.free_cycleGraph_odd_subdivCompleteBipartite`), and
   non-bipartiteness for odd $r$ and $a, b \ge 2$.
2. **Symmetrized quotient matrix for odd subdivisions** (`SimpleGraph.subdivSymMatrix`,
   `SimpleGraph.subdivTargetSpectralRadius`): the $(2k + 3) \times (2k + 3)$ real symmetric matrix
   encoding the equitable quotient of $S_{2k-1}(K_{2, (m - 2k + 1)/2})$ and its spectral radius.

## Main declarations

- **Subdivided complete bipartite graphs**: `SimpleGraph.subdivCompleteBipartite`,
  `SimpleGraph.instDecidableRelSubdivCompleteBipartiteAdj`,
  `SimpleGraph.subdivCompleteBipartite_def`, `SimpleGraph.subdivCompleteBipartiteCommIso`,
  `SimpleGraph.degree_subdivCompleteBipartite_inl`,
  `SimpleGraph.degree_subdivCompleteBipartite_inr_inl`,
  `SimpleGraph.degree_subdivCompleteBipartite_inr_inr`,
  `SimpleGraph.card_edgeFinset_subdivCompleteBipartite`,
  `SimpleGraph.connected_subdivCompleteBipartite`,
  `SimpleGraph.hasNoIsolatedVertices_subdivCompleteBipartite`,
  `SimpleGraph.subdivCompleteBipartiteOneTwoTwoIso`,
  `SimpleGraph.subdivCompleteBipartiteThreeTwoTwoIso`,
  `SimpleGraph.free_cycleGraph_odd_subdivCompleteBipartite`,
  `SimpleGraph.free_cycleGraph_three_subdivCompleteBipartite`,
  `SimpleGraph.cliqueFree_three_subdivCompleteBipartite`,
  `SimpleGraph.free_cycleGraph_five_subdivCompleteBipartite`,
  `SimpleGraph.isC3C5Free_subdivCompleteBipartite`,
  `SimpleGraph.not_isBipartite_subdivCompleteBipartite`.
- **Symmetrized quotient matrix**: `SimpleGraph.subdivSymMatrix`,
  `SimpleGraph.subdivSymMatrix_def`, `SimpleGraph.isSymm_subdivSymMatrix`,
  `SimpleGraph.isHermitian_subdivSymMatrix`, `SimpleGraph.subdivTargetSpectralRadius`,
  `SimpleGraph.subdivTargetSpectralRadius_def`, `SimpleGraph.subdivTargetSpectralRadius_nonneg`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Subdivided Complete Bipartite Graphs $S_r(K_{a,b})$ -/

section SubdivCompleteBipartite

/-- The subdivided complete bipartite graph $S_r(K_{a,b})$ on `Fin a ⊕ Fin b ⊕ Fin r`.
When $r = 0$, every `Sum.inl i` is adjacent to every `Sum.inr (Sum.inl j)` with no other edges;
when $0 < r$, the edge between `Sum.inl 0` and `Sum.inr (Sum.inl 0)` is replaced by an internal
path of $r$ vertices `Sum.inr (Sum.inr 0), ..., Sum.inr (Sum.inr (r - 1))`. -/
@[expose]
def subdivCompleteBipartite (r a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b ⊕ Fin r) where
  Adj u v :=
    match u, v with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
    | Sum.inl i, Sum.inr (Sum.inl j) => r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0)
    | Sum.inr (Sum.inl j), Sum.inl i => r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0)
    | Sum.inl i, Sum.inr (Sum.inr k) => i.1 = 0 ∧ k.1 = 0
    | Sum.inr (Sum.inr k), Sum.inl i => i.1 = 0 ∧ k.1 = 0
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => j.1 = 0 ∧ k.1 + 1 = r
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => j.1 = 0 ∧ k.1 + 1 = r
    | Sum.inr (Sum.inr k₁), Sum.inr (Sum.inr k₂) => k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1
  symm := ⟨by rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (i | j | k) h
    · exact h
    · exact h
    · omega⟩

/-- Definitional expansion of `SimpleGraph.subdivCompleteBipartite`. -/
theorem subdivCompleteBipartite_def (r a b : ℕ) :
    subdivCompleteBipartite r a b =
      { Adj := fun u v ↦
          match u, v with
          | Sum.inl _, Sum.inl _ => False
          | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
          | Sum.inl i, Sum.inr (Sum.inl j) => r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0)
          | Sum.inr (Sum.inl j), Sum.inl i => r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0)
          | Sum.inl i, Sum.inr (Sum.inr k) => i.1 = 0 ∧ k.1 = 0
          | Sum.inr (Sum.inr k), Sum.inl i => i.1 = 0 ∧ k.1 = 0
          | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => j.1 = 0 ∧ k.1 + 1 = r
          | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => j.1 = 0 ∧ k.1 + 1 = r
          | Sum.inr (Sum.inr k₁), Sum.inr (Sum.inr k₂) => k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1
        symm := ⟨by rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) h <;> first | exact h | exact h.symm⟩
        loopless := ⟨by
          rintro (i | j | k) h
          · exact h
          · exact h
          · omega⟩ } := by rfl

/-- Decidable adjacency instance for `SimpleGraph.subdivCompleteBipartite`. -/
instance instDecidableRelSubdivCompleteBipartiteAdj (r a b : ℕ) :
    DecidableRel (subdivCompleteBipartite r a b).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => isFalse id
  | Sum.inl i, Sum.inr (Sum.inl j) => inferInstanceAs (Decidable (r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0)))
  | Sum.inr (Sum.inl j), Sum.inl i => inferInstanceAs (Decidable (r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0)))
  | Sum.inl i, Sum.inr (Sum.inr k) => inferInstanceAs (Decidable (i.1 = 0 ∧ k.1 = 0))
  | Sum.inr (Sum.inr k), Sum.inl i => inferInstanceAs (Decidable (i.1 = 0 ∧ k.1 = 0))
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => inferInstanceAs (Decidable (j.1 = 0 ∧ k.1 + 1 = r))
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => inferInstanceAs (Decidable (j.1 = 0 ∧ k.1 + 1 = r))
  | Sum.inr (Sum.inr k₁), Sum.inr (Sum.inr k₂) =>
    inferInstanceAs (Decidable (k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1))

@[simp, grind .] theorem subdivCompleteBipartite_adj_inl_inl (r a b : ℕ) (i₁ i₂ : Fin a) :
    ¬ (subdivCompleteBipartite r a b).Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp, grind .] theorem subdivCompleteBipartite_adj_inr_inl_inr_inl (r a b : ℕ) (j₁ j₂ : Fin b) :
    ¬ (subdivCompleteBipartite r a b).Adj (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inl j₂)) := id

@[simp, grind =] theorem subdivCompleteBipartite_adj_inl_inr_inl (r a b : ℕ) (i : Fin a)
    (j : Fin b) :
    (subdivCompleteBipartite r a b).Adj (Sum.inl i) (Sum.inr (Sum.inl j)) ↔
      r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0) := Iff.rfl

@[simp, grind =] theorem subdivCompleteBipartite_adj_inr_inl_inl (r a b : ℕ) (j : Fin b)
    (i : Fin a) :
    (subdivCompleteBipartite r a b).Adj (Sum.inr (Sum.inl j)) (Sum.inl i) ↔
      r = 0 ∨ ¬ (i.1 = 0 ∧ j.1 = 0) := Iff.rfl

@[simp, grind =] theorem subdivCompleteBipartite_adj_inl_inr_inr (r a b : ℕ) (i : Fin a)
    (k : Fin r) :
    (subdivCompleteBipartite r a b).Adj (Sum.inl i) (Sum.inr (Sum.inr k)) ↔
      i.1 = 0 ∧ k.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdivCompleteBipartite_adj_inr_inr_inl (r a b : ℕ) (k : Fin r)
    (i : Fin a) :
    (subdivCompleteBipartite r a b).Adj (Sum.inr (Sum.inr k)) (Sum.inl i) ↔
      i.1 = 0 ∧ k.1 = 0 := Iff.rfl

@[simp, grind =] theorem subdivCompleteBipartite_adj_inr_inl_inr_inr (r a b : ℕ) (j : Fin b)
    (k : Fin r) :
    (subdivCompleteBipartite r a b).Adj (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) ↔
      j.1 = 0 ∧ k.1 + 1 = r := Iff.rfl

@[simp, grind =] theorem subdivCompleteBipartite_adj_inr_inr_inr_inl (r a b : ℕ) (k : Fin r)
    (j : Fin b) :
    (subdivCompleteBipartite r a b).Adj (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl j)) ↔
      j.1 = 0 ∧ k.1 + 1 = r := Iff.rfl

@[simp, grind =] theorem subdivCompleteBipartite_adj_inr_inr_inr_inr (r a b : ℕ) (k₁ k₂ : Fin r) :
    (subdivCompleteBipartite r a b).Adj (Sum.inr (Sum.inr k₁)) (Sum.inr (Sum.inr k₂)) ↔
      k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1 := Iff.rfl

/-- Part-swapping isomorphism $S_r(K_{a,b}) \cong S_r(K_{b,a})$ exchanging `Fin a` with `Fin b`
and reversing the internal path `Fin r` via `Fin.rev`. -/
def subdivCompleteBipartiteCommIso (r a b : ℕ) :
    subdivCompleteBipartite r a b ≃g subdivCompleteBipartite r b a where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl j) => Sum.inl j
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k.rev)
  invFun
    | Sum.inl j => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k.rev)
  left_inv := by
    rintro (i | j | k)
    · rfl
    · rfl
    · simp
  right_inv := by
    rintro (j | i | k)
    · rfl
    · rfl
    · simp
  map_rel_iff' := by
    rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂)
    · simp
    · dsimp only [Equiv.coe_fn_mk]
      simp only [subdivCompleteBipartite_adj_inl_inr_inl, subdivCompleteBipartite_adj_inr_inl_inl]
      tauto
    · dsimp only [Equiv.coe_fn_mk]
      simp only [subdivCompleteBipartite_adj_inl_inr_inr,
        subdivCompleteBipartite_adj_inr_inl_inr_inr, Fin.val_rev]
      have := k₂.isLt; omega
    · dsimp only [Equiv.coe_fn_mk]
      simp only [subdivCompleteBipartite_adj_inl_inr_inl, subdivCompleteBipartite_adj_inr_inl_inl]
      tauto
    · simp
    · dsimp only [Equiv.coe_fn_mk]
      simp only [subdivCompleteBipartite_adj_inl_inr_inr,
        subdivCompleteBipartite_adj_inr_inl_inr_inr, Fin.val_rev]
      have := k₂.isLt; omega
    · dsimp only [Equiv.coe_fn_mk]
      simp only [subdivCompleteBipartite_adj_inr_inr_inl,
        subdivCompleteBipartite_adj_inr_inr_inr_inl, Fin.val_rev]
      have := k₁.isLt; omega
    · dsimp only [Equiv.coe_fn_mk]
      simp only [subdivCompleteBipartite_adj_inr_inr_inl,
        subdivCompleteBipartite_adj_inr_inr_inr_inl, Fin.val_rev]
      have := k₁.isLt; omega
    · dsimp only [Equiv.coe_fn_mk]
      simp only [subdivCompleteBipartite_adj_inr_inr_inr_inr, Fin.val_rev]
      have := k₁.isLt; have := k₂.isLt; omega

@[simp] theorem subdivCompleteBipartiteCommIso_apply_inl (r a b : ℕ) (i : Fin a) :
    subdivCompleteBipartiteCommIso r a b (Sum.inl i) = Sum.inr (Sum.inl i) := by rfl

@[simp] theorem subdivCompleteBipartiteCommIso_apply_inr_inl (r a b : ℕ) (j : Fin b) :
    subdivCompleteBipartiteCommIso r a b (Sum.inr (Sum.inl j)) = Sum.inl j := by rfl

@[simp] theorem subdivCompleteBipartiteCommIso_apply_inr_inr (r a b : ℕ) (k : Fin r) :
    subdivCompleteBipartiteCommIso r a b (Sum.inr (Sum.inr k)) = Sum.inr (Sum.inr k.rev) := by rfl

@[simp] theorem subdivCompleteBipartiteCommIso_symm (r a b : ℕ) :
    (subdivCompleteBipartiteCommIso r a b).symm = subdivCompleteBipartiteCommIso r b a := by
  ext (j | i | k) <;> rfl

/-- When $b \ge 1$, every left-part vertex `Sum.inl i` of $S_r(K_{a,b})$ has degree $b$. -/
theorem degree_subdivCompleteBipartite_inl {r a b : ℕ} (hb : 1 ≤ b) (i : Fin a) :
    (subdivCompleteBipartite r a b).degree (Sum.inl i) = b := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hr : r = 0
  · subst hr
    have heq : (subdivCompleteBipartite 0 a b).neighborFinset (Sum.inl i) =
        univ.image (fun j : Fin b ↦ (Sum.inr (Sum.inl j) : Fin a ⊕ Fin b ⊕ Fin 0)) := by
      ext (i' | j' | k')
      · simp
      · simp
      · exact Fin.elim0 k'
    rw [heq, card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)), card_fin]
  · by_cases hi : i.1 = 0
    · let b₀ : Fin b := ⟨0, hb⟩
      let k₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      have heq : (subdivCompleteBipartite r a b).neighborFinset (Sum.inl i) =
          insert (Sum.inr (Sum.inr k₀))
            ((univ.erase b₀).image (fun j : Fin b ↦
              (Sum.inr (Sum.inl j) : Fin a ⊕ Fin b ⊕ Fin r))) := by
        ext (i' | j' | k')
        · simp
        · simp only [mem_neighborFinset, subdivCompleteBipartite_adj_inl_inr_inl, hr, hi, true_and,
            false_or, mem_insert, reduceCtorEq, mem_image, mem_erase, mem_univ, and_true,
            Sum.inr.injEq, Sum.inl.injEq, exists_eq_right]
          simp [b₀, Fin.ext_iff]
        · simp [k₀, hi, Fin.ext_iff]
      have hnotMem : (Sum.inr (Sum.inr k₀) : Fin a ⊕ Fin b ⊕ Fin r) ∉
          (univ.erase b₀).image (fun j : Fin b ↦ Sum.inr (Sum.inl j)) := by simp
      rw [heq, card_insert_of_notMem hnotMem,
        card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
        card_erase_of_mem (mem_univ b₀), card_fin]
      omega
    · have heq : (subdivCompleteBipartite r a b).neighborFinset (Sum.inl i) =
          univ.image (fun j : Fin b ↦ (Sum.inr (Sum.inl j) : Fin a ⊕ Fin b ⊕ Fin r)) := by
        ext (i' | j' | k') <;> simp [hi]
      rw [heq, card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)), card_fin]

/-- When $a \ge 1$, every right-part vertex `Sum.inr (Sum.inl j)` of $S_r(K_{a,b})$ has
degree $a$. -/
theorem degree_subdivCompleteBipartite_inr_inl {r a b : ℕ} (ha : 1 ≤ a) (j : Fin b) :
    (subdivCompleteBipartite r a b).degree (Sum.inr (Sum.inl j)) = a :=
  ((subdivCompleteBipartiteCommIso r a b).degree_eq (Sum.inr (Sum.inl j))).symm.trans
    (degree_subdivCompleteBipartite_inl ha j)

/-- When $a, b \ge 1$, every internal path vertex `Sum.inr (Sum.inr k)` of $S_r(K_{a,b})$ has
degree $2$. -/
theorem degree_subdivCompleteBipartite_inr_inr {r a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (k : Fin r) :
    (subdivCompleteBipartite r a b).degree (Sum.inr (Sum.inr k)) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  let a₀ : Fin a ⊕ Fin b ⊕ Fin r := Sum.inl ⟨0, ha⟩
  let b₀ : Fin a ⊕ Fin b ⊕ Fin r := Sum.inr (Sum.inl ⟨0, hb⟩)
  by_cases hr1 : r = 1
  · subst hr1
    have heq : (subdivCompleteBipartite 1 a b).neighborFinset (Sum.inr (Sum.inr k)) = {a₀, b₀} := by
      ext (i' | j' | k') <;> simp [a₀, b₀, Fin.ext_iff]
    rw [heq, card_pair (by simp [a₀, b₀])]
  · have hr2 : 2 ≤ r := by have := k.isLt; omega
    by_cases hk0 : k.1 = 0
    · let p₁ : Fin a ⊕ Fin b ⊕ Fin r := Sum.inr (Sum.inr ⟨1, hr2⟩)
      have heq : (subdivCompleteBipartite r a b).neighborFinset (Sum.inr (Sum.inr k)) =
          {a₀, p₁} := by
        ext (i' | j' | k')
        · simp [a₀, p₁, hk0, Fin.ext_iff]
        · simp [a₀, p₁]; omega
        · simp [a₀, p₁, Fin.ext_iff]; omega
      rw [heq, card_pair (by simp [a₀, p₁])]
    · by_cases hkr : k.1 + 1 = r
      · let pPrev : Fin a ⊕ Fin b ⊕ Fin r := Sum.inr (Sum.inr ⟨k.1 - 1, by omega⟩)
        have heq : (subdivCompleteBipartite r a b).neighborFinset (Sum.inr (Sum.inr k)) =
            {b₀, pPrev} := by
          ext (i' | j' | k')
          · simp [b₀, pPrev, hk0]
          · simp [b₀, pPrev, hkr, Fin.ext_iff]
          · simp [b₀, pPrev, Fin.ext_iff]; omega
        rw [heq, card_pair (by simp [b₀, pPrev])]
      · let pPrev : Fin a ⊕ Fin b ⊕ Fin r := Sum.inr (Sum.inr ⟨k.1 - 1, by omega⟩)
        let pNext : Fin a ⊕ Fin b ⊕ Fin r := Sum.inr (Sum.inr ⟨k.1 + 1, by have := k.isLt; omega⟩)
        have heq : (subdivCompleteBipartite r a b).neighborFinset (Sum.inr (Sum.inr k)) =
            {pPrev, pNext} := by
          ext (i' | j' | k')
          · simp [pPrev, pNext, hk0]
          · simp [pPrev, pNext, hkr]
          · simp [pPrev, pNext, Fin.ext_iff]; omega
        rw [heq, card_pair (by simp [pPrev, pNext, Fin.ext_iff])]

/-- For $a, b \ge 1$, the subdivided complete bipartite graph $S_r(K_{a,b})$ has $ab + r$ edges. -/
theorem card_edgeFinset_subdivCompleteBipartite {r a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    #(subdivCompleteBipartite r a b).edgeFinset = a * b + r := by
  rw [← mul_right_inj' two_ne_zero, ← sum_degrees_eq_twice_card_edges]
  simp only [Fintype.sum_sum_type, degree_subdivCompleteBipartite_inl hb,
    degree_subdivCompleteBipartite_inr_inl ha, degree_subdivCompleteBipartite_inr_inr ha hb,
    sum_const, card_fin, smul_eq_mul]
  ring

/-- For $a, b \ge 1$, the subdivided complete bipartite graph $S_r(K_{a,b})$ is connected. -/
theorem connected_subdivCompleteBipartite {r a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (subdivCompleteBipartite r a b).Connected := by
  let u₀ : Fin a ⊕ Fin b ⊕ Fin r := Sum.inl ⟨0, ha⟩
  let v₀ : Fin a ⊕ Fin b ⊕ Fin r := Sum.inr (Sum.inl ⟨0, hb⟩)
  have hpath : ∀ (t : ℕ) (ht : t < r),
      (subdivCompleteBipartite r a b).Reachable u₀ (Sum.inr (Sum.inr ⟨t, ht⟩)) := by
    intro t; induction t with
    | zero => intro ht; exact Adj.reachable (by simp [u₀])
    | succ t ih => intro ht; exact (ih (Nat.lt_of_succ_lt ht)).trans (Adj.reachable (by simp))
  have huv : (subdivCompleteBipartite r a b).Reachable u₀ v₀ := by
    by_cases hr : r = 0
    · exact Adj.reachable (by simp [u₀, v₀, hr])
    · exact (hpath (r - 1) (by omega)).trans (Adj.reachable (by simp [v₀]; omega))
  have hreach : ∀ w, (subdivCompleteBipartite r a b).Reachable u₀ w := by
    rintro (i | j | k)
    · by_cases hi : i.1 = 0
      · have hi' : i = ⟨0, ha⟩ := Fin.ext hi
        subst hi'; exact Reachable.refl u₀
      · exact huv.trans (Adj.reachable (by simp [v₀, hi]))
    · by_cases hj : j.1 = 0
      · have hj' : j = ⟨0, hb⟩ := Fin.ext hj
        subst hj'; exact huv
      · exact Adj.reachable (by simp [u₀, hj])
    · exact hpath k.1 k.isLt
  have : Nonempty (Fin a ⊕ Fin b ⊕ Fin r) := ⟨u₀⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For $a, b \ge 1$, $S_r(K_{a,b})$ has no isolated vertices. -/
theorem hasNoIsolatedVertices_subdivCompleteBipartite {r a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (subdivCompleteBipartite r a b).HasNoIsolatedVertices := by
  intro v
  have hpos : 0 < (subdivCompleteBipartite r a b).degree v := by
    rcases v with i | j | k
    · rw [degree_subdivCompleteBipartite_inl hb]; omega
    · rw [degree_subdivCompleteBipartite_inr_inl ha]; omega
    · rw [degree_subdivCompleteBipartite_inr_inr ha hb]; omega
  rw [← card_neighborFinset_eq_degree, card_pos] at hpos
  obtain ⟨w, hw⟩ := hpos
  exact ⟨w, (mem_neighborFinset _ _ _).mp hw⟩

/-- Graph isomorphism $S_1(K_{2,2}) \cong C_5$. -/
def subdivCompleteBipartiteOneTwoTwoIso : subdivCompleteBipartite 1 2 2 ≃g cycleGraph 5 where
  toFun
    | Sum.inl ⟨0, _⟩ => 0 | Sum.inr (Sum.inr ⟨0, _⟩) => 1 | Sum.inr (Sum.inl ⟨0, _⟩) => 2
    | Sum.inl ⟨1, _⟩ => 3 | Sum.inr (Sum.inl ⟨1, _⟩) => 4
  invFun
    | 0 => Sum.inl 0 | 1 => Sum.inr (Sum.inr 0) | 2 => Sum.inr (Sum.inl 0)
    | 3 => Sum.inl 1 | 4 => Sum.inr (Sum.inl 1)
  left_inv := by
    rintro (i | j | k)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases k; rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) <;>
      (try fin_cases i₁) <;> (try fin_cases j₁) <;> (try fin_cases k₁) <;>
      (try fin_cases i₂) <;> (try fin_cases j₂) <;> (try fin_cases k₂) <;> decide

/-- Graph isomorphism $S_3(K_{2,2}) \cong C_7$. -/
def subdivCompleteBipartiteThreeTwoTwoIso : subdivCompleteBipartite 3 2 2 ≃g cycleGraph 7 where
  toFun
    | Sum.inl ⟨0, _⟩ => 0 | Sum.inr (Sum.inr ⟨0, _⟩) => 1 | Sum.inr (Sum.inr ⟨1, _⟩) => 2
    | Sum.inr (Sum.inr ⟨2, _⟩) => 3 | Sum.inr (Sum.inl ⟨0, _⟩) => 4 | Sum.inl ⟨1, _⟩ => 5
    | Sum.inr (Sum.inl ⟨1, _⟩) => 6
  invFun
    | 0 => Sum.inl 0 | 1 => Sum.inr (Sum.inr 0) | 2 => Sum.inr (Sum.inr 1)
    | 3 => Sum.inr (Sum.inr 2) | 4 => Sum.inr (Sum.inl 0) | 5 => Sum.inl 1
    | 6 => Sum.inr (Sum.inl 1)
  left_inv := by
    rintro (i | j | k)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases k <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    rintro (i₁ | j₁ | k₁) (i₂ | j₂ | k₂) <;>
      (try fin_cases i₁) <;> (try fin_cases j₁) <;> (try fin_cases k₁) <;>
      (try fin_cases i₂) <;> (try fin_cases j₂) <;> (try fin_cases k₂) <;> decide

private def subdivParity (r a b : ℕ) : Fin a ⊕ Fin b ⊕ Fin r → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr k) => (k.1 + 1) % 2

private lemma subdivParity_lt_two (r a b : ℕ) (u : Fin a ⊕ Fin b ⊕ Fin r) :
    subdivParity r a b u < 2 := by
  rcases u with _ | _ | k <;> simp [subdivParity]; omega

private lemma subdivParity_eq_implies_terminal {r a b : ℕ} {u v : Fin a ⊕ Fin b ⊕ Fin r}
    (hadj : (subdivCompleteBipartite r a b).Adj u v)
    (heq : subdivParity r a b u = subdivParity r a b v) :
    (∃ (j : Fin b) (k : Fin r), j.1 = 0 ∧ k.1 + 1 = r ∧
      u = Sum.inr (Sum.inl j) ∧ v = Sum.inr (Sum.inr k)) ∨
    (∃ (j : Fin b) (k : Fin r), j.1 = 0 ∧ k.1 + 1 = r ∧
      v = Sum.inr (Sum.inl j) ∧ u = Sum.inr (Sum.inr k)) := by
  rcases u with i₁ | j₁ | k₁ <;> rcases v with i₂ | j₂ | k₂
  · exact False.elim hadj
  · simp [subdivParity] at heq
  · simp only [subdivCompleteBipartite_adj_inl_inr_inr] at hadj
    simp [subdivParity, hadj.2] at heq
  · simp [subdivParity] at heq
  · exact False.elim hadj
  · simp only [subdivCompleteBipartite_adj_inr_inl_inr_inr] at hadj
    exact Or.inl ⟨j₁, k₂, hadj.1, hadj.2, rfl, rfl⟩
  · simp only [subdivCompleteBipartite_adj_inr_inr_inl] at hadj
    simp [subdivParity, hadj.2] at heq
  · simp only [subdivCompleteBipartite_adj_inr_inr_inr_inl] at hadj
    exact Or.inr ⟨j₂, k₁, hadj.1, hadj.2, rfl, rfl⟩
  · simp only [subdivCompleteBipartite_adj_inr_inr_inr_inr] at hadj
    simp only [subdivParity] at heq; omega

private lemma exists_same_parity_step_odd {m : ℕ} (p : Fin (2 * m + 3) → ℕ)
    (hp : ∀ x, p x < 2) : ∃ x : Fin (2 * m + 3), p x = p (x + 1) := by
  by_contra h
  push Not at h
  have hstep : ∀ (t : ℕ) (ht : t < 2 * m + 3),
      p ⟨t, ht⟩ = (p 0 + t) % 2 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 := hp 0
      have hmk : (⟨0, ht⟩ : Fin (2 * m + 3)) = 0 := rfl
      rw [hmk]; omega
    | succ t ih =>
      intro ht
      have ht' : t < 2 * m + 3 := Nat.lt_of_succ_lt ht
      have hadd : (⟨t, ht'⟩ : Fin (2 * m + 3)) + 1 = ⟨t + 1, ht⟩ := by
        ext
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt ht]
      have hne := h ⟨t, ht'⟩
      rw [hadd] at hne
      have hpt := ih ht'
      have hlt1 := hp ⟨t, ht'⟩
      have hlt2 := hp ⟨t + 1, ht⟩
      omega
  have hlast := hstep (2 * m + 2) (by omega)
  have hwrap : (⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3)) + 1 = 0 := by
    ext
    rw [Fin.val_add, Fin.val_one, Fin.val_zero]
    simp
  have hne := h ⟨2 * m + 2, by omega⟩
  rw [hwrap] at hne
  have h0 := hp 0
  omega

private lemma no_short_cycle_walk_from_terminal {r a b s : ℕ} (hs3 : 3 ≤ s) (hs_lt : s < r + 4)
    (w : ℕ → Fin a ⊕ Fin b ⊕ Fin r)
    (hinj : ∀ ⦃x y : ℕ⦄, x < s → y < s → w x = w y → x = y)
    (hadj : ∀ t : ℕ, t + 1 < s → (subdivCompleteBipartite r a b).Adj (w t) (w (t + 1)))
    {j₀ : Fin b} {k₀ : Fin r} (hj₀ : j₀.1 = 0) (hk₀ : k₀.1 + 1 = r)
    (hw0 : w 0 = Sum.inr (Sum.inr k₀)) (hws : w (s - 1) = Sum.inr (Sum.inl j₀)) : False := by
  have hr1 : 1 ≤ r := by omega
  have hpath : ∀ t : ℕ, t < r → t < s →
      w t = Sum.inr (Sum.inr ⟨r - 1 - t, by omega⟩) := by
    intro t
    refine Nat.strongRecOn t fun n ih ↦ ?_
    rcases n with _ | t
    · intro _ _
      rw [hw0]
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by change k₀.1 = r - 1 - 0; omega))
    · intro htr hts
      have hprev := ih t (Nat.lt_succ_self t) (Nat.lt_of_succ_lt htr) (Nat.lt_of_succ_lt hts)
      have hedg := hadj t hts
      rw [hprev] at hedg
      by_cases ht0 : t = 0
      · subst ht0
        rcases hw1 : w 1 with i' | j' | k'
        · rw [hw1] at hedg
          simp only [subdivCompleteBipartite_adj_inr_inr_inl] at hedg; omega
        · rw [hw1] at hedg
          simp only [subdivCompleteBipartite_adj_inr_inr_inr_inl] at hedg
          have heq_ws : w 1 = w (s - 1) := by
            rw [hw1, hws]
            exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
          have h1s := hinj (by omega) (by omega) heq_ws
          omega
        · rw [hw1] at hedg
          simp only [subdivCompleteBipartite_adj_inr_inr_inr_inr] at hedg
          have := k'.isLt
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by change k'.1 = r - 1 - 1; omega))
      · rcases hwt1 : w (t + 1) with i' | j' | k'
        · rw [hwt1] at hedg
          simp only [subdivCompleteBipartite_adj_inr_inr_inl] at hedg; omega
        · rw [hwt1] at hedg
          simp only [subdivCompleteBipartite_adj_inr_inr_inr_inl] at hedg; omega
        · rw [hwt1] at hedg
          simp only [subdivCompleteBipartite_adj_inr_inr_inr_inr] at hedg
          rcases hedg with hup | hdown
          · have hprev2 := ih (t - 1) (by omega) (by omega : t - 1 < r) (by omega : t - 1 < s)
            have heq2 : w (t + 1) = w (t - 1) := by
              rw [hwt1, hprev2]
              exact congrArg (Sum.inr ∘ Sum.inr)
                (Fin.ext (by change k'.1 = r - 1 - (t - 1); omega))
            have hidx := hinj hts (by omega) heq2
            omega
          · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by change k'.1 = r - 1 - (t + 1); omega))
  have hr_lt_s : r < s := by
    by_contra hge
    have hs1_lt_r : s - 1 < r := by omega
    have hbad := hpath (s - 1) hs1_lt_r (by omega)
    rw [hws] at hbad
    exact Sum.inl_ne_inr (Sum.inr.inj hbad)
  have hwr1 := hpath (r - 1) (by omega) (by omega)
  have hedg_r := hadj (r - 1) (by omega)
  have hr_add : r - 1 + 1 = r := by omega
  rw [hwr1, hr_add] at hedg_r
  have hwr_inl : ∃ i₀ : Fin a, i₀.1 = 0 ∧ w r = Sum.inl i₀ := by
    by_cases hr_eq1 : r = 1
    · rcases hw_r : w r with i' | j' | k'
      · rw [hw_r] at hedg_r
        simp only [subdivCompleteBipartite_adj_inr_inr_inl] at hedg_r
        exact ⟨i', hedg_r.1, rfl⟩
      · rw [hw_r] at hedg_r
        simp only [subdivCompleteBipartite_adj_inr_inr_inr_inl] at hedg_r
        have heq_ws : w r = w (s - 1) := by
          rw [hw_r, hws]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
        have h1s := hinj hr_lt_s (by omega) heq_ws
        omega
      · rw [hw_r] at hedg_r
        simp only [subdivCompleteBipartite_adj_inr_inr_inr_inr] at hedg_r
        have := k'.isLt
        omega
    · have hr2 : 2 ≤ r := by omega
      rcases hw_r : w r with i' | j' | k'
      · rw [hw_r] at hedg_r
        simp only [subdivCompleteBipartite_adj_inr_inr_inl] at hedg_r
        exact ⟨i', hedg_r.1, rfl⟩
      · rw [hw_r] at hedg_r
        simp only [subdivCompleteBipartite_adj_inr_inr_inr_inl] at hedg_r
        omega
      · rw [hw_r] at hedg_r
        simp only [subdivCompleteBipartite_adj_inr_inr_inr_inr] at hedg_r
        have hk1 : k'.1 = 1 := by omega
        have hp_prev := hpath (r - 2) (by omega) (by omega)
        have heq_prev : w r = w (r - 2) := by
          rw [hw_r, hp_prev]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by change k'.1 = r - 1 - (r - 2); omega))
        have hidx := hinj hr_lt_s (by omega) heq_prev
        omega
  obtain ⟨i₀, hi₀, hwr⟩ := hwr_inl
  have hr_lt_s1 : r < s - 1 := by
    by_contra hge
    have hrs : r = s - 1 := by omega
    have hws' : w r = Sum.inr (Sum.inl j₀) := (congrArg w hrs).trans hws
    rw [hwr] at hws'
    exact Sum.inl_ne_inr hws'
  by_cases hs_r2 : s = r + 2
  · have hedg_end := hadj r (by omega)
    have hr1_eq : r + 1 = s - 1 := by omega
    have hws1 : w (r + 1) = Sum.inr (Sum.inl j₀) := (congrArg w hr1_eq).trans hws
    rw [hwr, hws1] at hedg_end
    simp only [subdivCompleteBipartite_adj_inl_inr_inl, hi₀, hj₀, and_self, not_true_eq_false,
      or_false] at hedg_end
    omega
  · have hs_r3 : s = r + 3 := by omega
    have hedg1 := hadj r (by omega)
    have hedg2 := hadj (r + 1) (by omega)
    have hr2_eq : r + 2 = s - 1 := by omega
    have hws2 : w (r + 1 + 1) = Sum.inr (Sum.inl j₀) :=
      (congrArg w (by omega : r + 1 + 1 = s - 1)).trans hws
    rw [hwr] at hedg1
    rw [hws2] at hedg2
    rcases hwr1' : w (r + 1) with i' | j' | k'
    · rw [hwr1'] at hedg1; exact hedg1
    · rw [hwr1'] at hedg2; exact hedg2
    · rw [hwr1'] at hedg1 hedg2
      simp only [subdivCompleteBipartite_adj_inl_inr_inr] at hedg1
      simp only [subdivCompleteBipartite_adj_inr_inr_inr_inl] at hedg2
      have heq0 : w (r + 1) = w 0 := by
        rw [hwr1', hw0]
        exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
      have hidx := hinj (by omega) (by omega) heq0
      omega

/-- **Odd-cycle exclusion for subdivided complete bipartite graphs**: for every
$r, a, b, m \in \mathbb{N}$ with $2m + 3 < r + 4$, the graph $S_r(K_{a,b})$ contains no copy of
the odd cycle $C_{2m+3}$. -/
theorem free_cycleGraph_odd_subdivCompleteBipartite {r a b m : ℕ} (hodd : 2 * m + 3 < r + 4) :
    (cycleGraph (2 * m + 3)).Free (subdivCompleteBipartite r a b) := by
  rintro ⟨f⟩
  set s := 2 * m + 3
  have hs3 : 3 ≤ s := by omega
  have : NeZero s := ⟨by omega⟩
  have hadj_cyc : ∀ x : Fin s, (cycleGraph s).Adj x (x + 1) := fun x ↦ by
    change (cycleGraph (2 * m + 3)).Adj x (x + 1)
    rw [cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left x 1)
  obtain ⟨x₀, hx₀⟩ := exists_same_parity_step_odd
    (fun x : Fin s ↦ subdivParity r a b (f x)) (fun x ↦ subdivParity_lt_two r a b (f x))
  have hadj₀ : (subdivCompleteBipartite r a b).Adj (f x₀) (f (x₀ + 1)) :=
    f.toHom.map_adj (hadj_cyc x₀)
  rcases subdivParity_eq_implies_terminal hadj₀ hx₀ with
    ⟨j₀, k₀, hj₀, hk₀, hfx0, hfx1⟩ | ⟨j₀, k₀, hj₀, hk₀, hfx1, hfx0⟩
  · let idx : ℕ → Fin s := fun t ↦ x₀ + 1 + ⟨t % s, Nat.mod_lt t (by omega)⟩
    have hidx_inj : ∀ ⦃x y : ℕ⦄, x < s → y < s → f (idx x) = f (idx y) → x = y := by
      intro x y hx hy hfeq
      have heq := add_left_cancel (f.injective hfeq)
      have hval := congrArg Fin.val heq
      change x % s = y % s at hval
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
    have hidx_adj : ∀ t : ℕ, t + 1 < s →
        (subdivCompleteBipartite r a b).Adj (f (idx t)) (f (idx (t + 1))) := fun t ht ↦ by
      have hstep : idx (t + 1) = idx t + 1 := by
        dsimp only [idx]
        have h1 : (⟨(t + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
            ⟨t % s, Nat.mod_lt t (by omega)⟩ + 1 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one]
          change (t + 1) % s = (t % s + 1) % s
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < s)]
        rw [h1, ← add_assoc]
      rw [hstep]
      exact f.toHom.map_adj (hadj_cyc (idx t))
    have hw0 : f (idx 0) = Sum.inr (Sum.inr k₀) := by
      have h0 : idx 0 = x₀ + 1 := by
        dsimp only [idx]
        have hz : (⟨0 % s, Nat.mod_lt 0 (by omega)⟩ : Fin s) = 0 := by apply Fin.ext; simp
        rw [hz, add_zero]
      rw [h0, hfx1]
    have hws : f (idx (s - 1)) = Sum.inr (Sum.inl j₀) := by
      have hs1 : idx (s - 1) = x₀ := by
        dsimp only [idx]
        rw [add_assoc]
        have h1 : (1 : Fin s) + ⟨(s - 1) % s, Nat.mod_lt _ (by omega)⟩ = 0 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one, Fin.val_zero]
          change (1 + (s - 1) % s) % s = 0
          rw [Nat.mod_eq_of_lt (by omega : s - 1 < s)]
          have : 1 + (s - 1) = s := by omega
          rw [this, Nat.mod_self]
        rw [h1, add_zero]
      rw [hs1, hfx0]
    exact no_short_cycle_walk_from_terminal hs3 hodd (fun t ↦ f (idx t)) hidx_inj hidx_adj
      hj₀ hk₀ hw0 hws
  · let idx : ℕ → Fin s := fun t ↦ x₀ - ⟨t % s, Nat.mod_lt t (by omega)⟩
    have hidx_inj : ∀ ⦃x y : ℕ⦄, x < s → y < s → f (idx x) = f (idx y) → x = y := by
      intro x y hx hy hfeq
      have hval : x % s = y % s := by simpa [idx, sub_eq_add_neg] using f.injective hfeq
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
    have hidx_adj : ∀ t : ℕ, t + 1 < s →
        (subdivCompleteBipartite r a b).Adj (f (idx t)) (f (idx (t + 1))) := fun t ht ↦ by
      have hstep : idx t = idx (t + 1) + 1 := by
        dsimp only [idx]
        have h1 : (⟨(t + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
            ⟨t % s, Nat.mod_lt t (by omega)⟩ + 1 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one]
          change (t + 1) % s = (t % s + 1) % s
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < s)]
        rw [h1]
        abel
      rw [hstep]
      exact (f.toHom.map_adj (hadj_cyc (idx (t + 1)))).symm
    have hw0 : f (idx 0) = Sum.inr (Sum.inr k₀) := by
      have h0 : idx 0 = x₀ := by
        dsimp only [idx]
        have hz : (⟨0 % s, Nat.mod_lt 0 (by omega)⟩ : Fin s) = 0 := by apply Fin.ext; simp
        rw [hz, sub_zero]
      rw [h0, hfx0]
    have hws : f (idx (s - 1)) = Sum.inr (Sum.inl j₀) := by
      have hs1 : idx (s - 1) = x₀ + 1 := by
        dsimp only [idx]
        have h1 : (⟨(s - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = -1 := by
          have hneg : (-1 : Fin s) + 1 = 0 := neg_add_cancel 1
          have hmk : (⟨(s - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) + 1 = 0 := by
            apply Fin.ext
            rw [Fin.val_add, Fin.val_one, Fin.val_zero]
            change ((s - 1) % s + 1) % s = 0
            rw [Nat.mod_eq_of_lt (by omega : s - 1 < s)]
            have : s - 1 + 1 = s := by omega
            rw [this, Nat.mod_self]
          exact add_right_cancel (hmk.trans hneg.symm)
        rw [h1, sub_neg_eq_add]
      rw [hs1, hfx1]
    exact no_short_cycle_walk_from_terminal hs3 hodd (fun t ↦ f (idx t)) hidx_inj hidx_adj
      hj₀ hk₀ hw0 hws

/-- No subdivided complete bipartite graph $S_r(K_{a,b})$ contains a copy of $C_3$. -/
theorem free_cycleGraph_three_subdivCompleteBipartite (r a b : ℕ) :
    (cycleGraph 3).Free (subdivCompleteBipartite r a b) :=
  free_cycleGraph_odd_subdivCompleteBipartite (m := 0) (by omega)

/-- Every subdivided complete bipartite graph $S_r(K_{a,b})$ is triangle-free. -/
theorem cliqueFree_three_subdivCompleteBipartite (r a b : ℕ) :
    (subdivCompleteBipartite r a b).CliqueFree 3 := by
  rw [cliqueFree_three_iff_not_hasInducedCycle_three]
  exact fun ⟨e⟩ ↦ free_cycleGraph_three_subdivCompleteBipartite r a b ⟨e.toCopy⟩

/-- For $r \ge 2$, $S_r(K_{a,b})$ contains no copy of $C_5$. -/
theorem free_cycleGraph_five_subdivCompleteBipartite {r a b : ℕ} (hr : 2 ≤ r) :
    (cycleGraph 5).Free (subdivCompleteBipartite r a b) :=
  free_cycleGraph_odd_subdivCompleteBipartite (m := 1) (by omega)

/-- For $r \ge 2$, $S_r(K_{a,b})$ is $\{C_3, C_5\}$-free. -/
theorem isC3C5Free_subdivCompleteBipartite {r a b : ℕ} (hr : 2 ≤ r) :
    (subdivCompleteBipartite r a b).IsC3C5Free :=
  ⟨fun ⟨e⟩ ↦ free_cycleGraph_three_subdivCompleteBipartite r a b ⟨e.toCopy⟩,
    fun ⟨e⟩ ↦ free_cycleGraph_five_subdivCompleteBipartite hr ⟨e.toCopy⟩⟩

/-- When $r$ is odd and $a, b \ge 2$, $S_r(K_{a,b})$ contains an odd cycle of length $r + 4$ and is
therefore not bipartite. -/
theorem not_isBipartite_subdivCompleteBipartite {r a b : ℕ} (hr : Odd r) (ha : 2 ≤ a)
    (hb : 2 ≤ b) : ¬ (subdivCompleteBipartite r a b).IsBipartite := by
  rintro ⟨c⟩
  obtain ⟨m, rfl⟩ := hr
  let a₀ : Fin a ⊕ Fin b ⊕ Fin (2 * m + 1) := Sum.inl ⟨0, by omega⟩
  let a₁ : Fin a ⊕ Fin b ⊕ Fin (2 * m + 1) := Sum.inl ⟨1, ha⟩
  let b₀ : Fin a ⊕ Fin b ⊕ Fin (2 * m + 1) := Sum.inr (Sum.inl ⟨0, by omega⟩)
  let b₁ : Fin a ⊕ Fin b ⊕ Fin (2 * m + 1) := Sum.inr (Sum.inl ⟨1, hb⟩)
  have hstep : ∀ {u v : Fin a ⊕ Fin b ⊕ Fin (2 * m + 1)},
      (subdivCompleteBipartite (2 * m + 1) a b).Adj u v → (c u).val ≠ (c v).val :=
    fun huv heq ↦ c.valid huv (Fin.ext heq)
  have hpath : ∀ (t : ℕ) (ht : t < 2 * m + 1),
      (c (Sum.inr (Sum.inr ⟨t, ht⟩))).val =
        if t % 2 = 0 then 1 - (c a₀).val else (c a₀).val := by
    intro t; induction t with
    | zero =>
      intro ht
      have h0 := hstep (by simp [a₀] :
        (subdivCompleteBipartite (2 * m + 1) a b).Adj a₀ (Sum.inr (Sum.inr ⟨0, ht⟩)))
      have := (c a₀).isLt; have := (c (Sum.inr (Sum.inr ⟨0, ht⟩))).isLt
      simp only [Nat.zero_mod, ↓reduceIte]; omega
    | succ t ih =>
      intro ht
      have ht' : t < 2 * m + 1 := Nat.lt_of_succ_lt ht
      have hne := hstep (by simp :
        (subdivCompleteBipartite (2 * m + 1) a b).Adj
          (Sum.inr (Sum.inr ⟨t, ht'⟩)) (Sum.inr (Sum.inr ⟨t + 1, ht⟩)))
      have iht := ih ht'
      have := (c a₀).isLt; have := (c (Sum.inr (Sum.inr ⟨t + 1, ht⟩))).isLt
      split_ifs at iht ⊢ <;> omega
  have hlast := hpath (2 * m) (by omega)
  simp only [Nat.mul_mod_right, ↓reduceIte] at hlast
  have hb₀ := hstep (by simp [b₀] :
    (subdivCompleteBipartite (2 * m + 1) a b).Adj (Sum.inr (Sum.inr ⟨2 * m, by omega⟩)) b₀)
  have ha₁ := hstep (by simp [b₀, a₁] : (subdivCompleteBipartite (2 * m + 1) a b).Adj b₀ a₁)
  have hb₁ := hstep (by simp [a₁, b₁] : (subdivCompleteBipartite (2 * m + 1) a b).Adj a₁ b₁)
  have ha₀ := hstep (by simp [b₁, a₀] : (subdivCompleteBipartite (2 * m + 1) a b).Adj b₁ a₀)
  have := (c a₀).isLt; have := (c b₀).isLt; have := (c a₁).isLt; have := (c b₁).isLt
  omega

end SubdivCompleteBipartite

/-! ### 2. Symmetrized Quotient Matrix for Odd Subdivisions -/

section SubdivSymMatrix

/-- The $(2k + 3) \times (2k + 3)$ real symmetrized equitable quotient matrix for the
odd-subdivided complete bipartite graph $S_{2k-1}(K_{2, (m - 2k + 1)/2})$. For $k = 0$ all entries
are $0$; for $k \ge 1$, letting $s = \sqrt{(m - 2k - 1)/2}$, vertices `0` and `1` have weight $s$
to `2`, `0` has weight $1$ to `3`, and the path `1 - 4 - 5 - ... - (2 * k + 2) - 3` has unit
weights on consecutive pairs. -/
noncomputable def subdivSymMatrix (k m : ℕ) : Matrix (Fin (2 * k + 3)) (Fin (2 * k + 3)) ℝ :=
  Matrix.of fun i j ↦
    if k = 0 then 0
    else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨
        (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then
      Real.sqrt (((m : ℝ) - 2 * (k : ℝ) - 1) / 2)
    else if (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 0) ∨
        (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) ∨
        (i.1 = 3 ∧ j.1 = 2 * k + 2) ∨ (i.1 = 2 * k + 2 ∧ j.1 = 3) ∨
        (4 ≤ i.1 ∧ 4 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) then 1
    else 0

/-- Definitional expansion of `SimpleGraph.subdivSymMatrix`. -/
theorem subdivSymMatrix_def (k m : ℕ) :
    subdivSymMatrix k m =
      Matrix.of fun i j ↦
        if k = 0 then 0
        else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨
            (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then
          Real.sqrt (((m : ℝ) - 2 * (k : ℝ) - 1) / 2)
        else if (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 0) ∨
            (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) ∨
            (i.1 = 3 ∧ j.1 = 2 * k + 2) ∨ (i.1 = 2 * k + 2 ∧ j.1 = 3) ∨
            (4 ≤ i.1 ∧ 4 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) then 1
        else 0 := by rfl

@[simp, grind =] theorem subdivSymMatrix_apply (k m : ℕ) (i j : Fin (2 * k + 3)) :
    subdivSymMatrix k m i j =
      if k = 0 then 0
      else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨
          (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then
        Real.sqrt (((m : ℝ) - 2 * (k : ℝ) - 1) / 2)
      else if (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 0) ∨
          (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) ∨
          (i.1 = 3 ∧ j.1 = 2 * k + 2) ∨ (i.1 = 2 * k + 2 ∧ j.1 = 3) ∨
          (4 ≤ i.1 ∧ 4 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) then 1
      else 0 := by rfl

/-- Symmetry of `SimpleGraph.subdivSymMatrix`. -/
theorem isSymm_subdivSymMatrix (k m : ℕ) : (subdivSymMatrix k m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, subdivSymMatrix_apply]
  have h1 : ((j.1 = 0 ∧ i.1 = 2) ∨ (j.1 = 2 ∧ i.1 = 0) ∨
      (j.1 = 1 ∧ i.1 = 2) ∨ (j.1 = 2 ∧ i.1 = 1)) ↔
      ((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1)) := by omega
  have h2 : ((j.1 = 0 ∧ i.1 = 3) ∨ (j.1 = 3 ∧ i.1 = 0) ∨
      (j.1 = 1 ∧ i.1 = 4) ∨ (j.1 = 4 ∧ i.1 = 1) ∨
      (j.1 = 3 ∧ i.1 = 2 * k + 2) ∨ (j.1 = 2 * k + 2 ∧ i.1 = 3) ∨
      (4 ≤ j.1 ∧ 4 ≤ i.1 ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1))) ↔
      ((i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) ∨
      (i.1 = 3 ∧ j.1 = 2 * k + 2) ∨ (i.1 = 2 * k + 2 ∧ j.1 = 3) ∨
      (4 ≤ i.1 ∧ 4 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))) := by omega
  simp only [h1, h2]

/-- Hermiticity of `SimpleGraph.subdivSymMatrix`. -/
theorem isHermitian_subdivSymMatrix (k m : ℕ) : (subdivSymMatrix k m).IsHermitian := by
  simpa [Matrix.conjTranspose] using isSymm_subdivSymMatrix k m

/-- Target spectral radius for $S_{2k-1}(K_{2, (m - 2k + 1)/2})$, defined as the real spectral
radius of `SimpleGraph.subdivSymMatrix k m`. -/
noncomputable def subdivTargetSpectralRadius (k m : ℕ) : ℝ :=
  (subdivSymMatrix k m).realSpectralRadius

/-- Definitional expansion of `SimpleGraph.subdivTargetSpectralRadius`. -/
theorem subdivTargetSpectralRadius_def (k m : ℕ) :
    subdivTargetSpectralRadius k m = (subdivSymMatrix k m).realSpectralRadius := by rfl

/-- Nonnegativity of `SimpleGraph.subdivTargetSpectralRadius`. -/
theorem subdivTargetSpectralRadius_nonneg (k m : ℕ) : 0 ≤ subdivTargetSpectralRadius k m := by
  rw [subdivTargetSpectralRadius_def,
    (isSymm_subdivSymMatrix k m).realSpectralRadius_eq_max_abs_eigenvalues]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i : Fin (2 * k + 3) ↦
      |(Matrix.isHermitian_iff_isSymm.mpr (isSymm_subdivSymMatrix k m)).eigenvalues i|)
      (Finset.mem_univ 0))

end SubdivSymMatrix

end SimpleGraph
