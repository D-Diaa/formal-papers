module

public import PaperLib.Algebra.ClusterAlgebra.TreeCollapseMoves

import Mathlib.Tactic.FinCases

/-!
# Four- and Five-Cycle Leaf Collapses and Minimal Cycle-Plus-Tail Obstructions

Provides the two remaining local cycle-plus-tail tree-collapse moves together with explicit
finite-step matrix mutation witnesses ruling out the two minimal cycle-plus-tail obstructions in
the Fomin--Zelevinsky reduction of mutation-`1`-bounded skew-symmetric exchange matrices to trees:

* `PaperLib.ClusterAlgebra.exists_tree_of_four_cycle_two_leaves_tail`: Move (3), collapsing a
  single `4`-cycle with two single leaves and a path tail to a tree.
* `PaperLib.ClusterAlgebra.exists_tree_of_five_cycle_leaf`: Move (4), collapsing a single
  `5`-cycle with two degree-`2` vertices and a single leaf tail to a tree.
* `PaperLib.ClusterAlgebra.not_isMutationOneBounded_fiveCycle_E8`: a cyclically oriented `5`-cycle
  with a length-`2` tail at vertex `1` and leaves at vertices `3` and `4` (the `5`-cycle extension
  of `E₈`) is not mutation-`1`-bounded.
* `PaperLib.ClusterAlgebra.not_isMutationOneBounded_C6_two_leaves`: a cyclically oriented `6`-cycle
  with two leaves at distance `2` (vertices `0` and `2`) is not mutation-`1`-bounded.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Section 9. DOI: `10.1007/s00222-003-0302-y`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

private lemma skew_symm_obst {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j; simpa using h

private lemma skew_diag_obst {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i : K) :
    B i i = 0 := by
  have := skew_symm_obst hSkew i i; omega

private lemma edgeCard_congr_obst {K : Type*} [Fintype K] {G₁ G₂ : SimpleGraph K}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; congr 1; ext e; simp

/-- **Move (4) — `5`-Cycle with a Leaf Tail**: A connected skew-symmetric mutation-`1`-bounded
matrix with `|E| = |K|` containing a directed `5`-cycle `c₀ -> c₁ -> c₂ -> c₃ -> c₄ -> c₀` with
`deg(c₀) = deg(c₂) = 2` and a single leaf `l₁` at `c₁` is mutation-equivalent to a tree. -/
theorem exists_tree_of_five_cycle_leaf {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K)
    (c₀ c₁ c₂ c₃ c₄ l₁ : K)
    (hinj : Function.Injective ![c₀, c₁, c₂, c₃, c₄, l₁])
    (h01 : B c₀ c₁ = 1) (h12 : B c₁ c₂ = 1) (h23 : B c₂ c₃ = 1)
    (h34 : B c₃ c₄ = 1) (h40 : B c₄ c₀ = 1)
    (hc₀_adj : ∀ x : K, B c₀ x ≠ 0 ↔ x = c₁ ∨ x = c₄)
    (hc₁_adj : ∀ x : K, B c₁ x ≠ 0 ↔ x = c₀ ∨ x = c₂ ∨ x = l₁)
    (hc₂_adj : ∀ x : K, B c₂ x ≠ 0 ↔ x = c₁ ∨ x = c₃)
    (hl₁_adj : ∀ x : K, B l₁ x ≠ 0 ↔ x = c₁) :
    ∃ word : List K, (TauCeti.diagramGraph (matMutWord B word)).IsTree := by
  let emb : Fin 6 ↪ K := ⟨![c₀, c₁, c₂, c₃, c₄, l₁], hinj⟩
  have h51 : l₁ ≠ c₁ := emb.injective.ne (show (5 : Fin 6) ≠ 1 by decide)
  obtain ⟨w₁, hw₁_dir, hw₁_other, hG1⟩ :=
    exists_orient_leaf hSkew (h1b []) l₁ c₁ h51 hl₁_adj 1 (Or.inl rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁
  have hConn₁ := diagramGraph_matMutWord_connected hSkew hConn w₁
  have hcard₁ : (TauCeti.diagramGraph B₁).edgeFinset.card = Fintype.card K :=
    (edgeCard_congr_obst hG1).trans hcard
  have hclosed : ∀ m ∈ ([0, 1, 2, 5, 0] : List (Fin 6)),
      ∀ x ∉ Set.range emb, B₁ (emb m) x = 0 := by
    intro m hm x hx; by_contra hne'
    have hadj : B (emb m) x ≠ 0 := (diagramGraph_adj_iff_ne_zero hSkew).mp
      (hG1 ▸ (diagramGraph_adj_iff_ne_zero hSk₁).mpr hne')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · rcases (hc₀_adj x).mp hadj with rfl | rfl
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨4, rfl⟩
    · rcases (hc₁_adj x).mp hadj with rfl | rfl | rfl
      · exact hx ⟨0, rfl⟩
      · exact hx ⟨2, rfl⟩
      · exact hx ⟨5, rfl⟩
    · rcases (hc₂_adj x).mp hadj with rfl | rfl
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨3, rfl⟩
    · rcases (hl₁_adj x).mp hadj with rfl; exact hx ⟨1, rfl⟩
    · rcases (hc₀_adj x).mp hadj with rfl | rfl
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨4, rfl⟩
  let E6 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 1)]
  let M6 : Matrix (Fin 6) (Fin 6) ℤ := mkFinMat E6
  have hB₁_eq : ∀ i j : Fin 6, ¬((i = 5 ∧ j = 1) ∨ (i = 1 ∧ j = 5)) →
      B₁ (emb i) (emb j) = B (emb i) (emb j) := fun i j hij ↦
    hw₁_other _ _ fun h ↦ by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (Or.inl ⟨emb.injective h1, emb.injective h2⟩)
      · exact hij (Or.inr ⟨emb.injective h1, emb.injective h2⟩)
  have hzero6 : ∀ (i j : Fin 6), (i, j) ∉ E6 → (j, i) ∉ E6 → B (emb i) (emb j) = 0 := by
    have hne_i : ∀ (i j : Fin 6), i ≠ 3 → i ≠ 4 → (i, j) ∉ E6 → (j, i) ∉ E6 →
        B (emb i) (emb j) = 0 := by
      intro i j hi3 hi4 hij hji; by_contra hne
      fin_cases i
      · rcases (hc₀_adj _).mp hne with h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 4 := emb.injective h; subst hj; exact hji (by decide)
      · rcases (hc₁_adj _).mp hne with h | h | h
        · have hj : j = 0 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 2 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 5 := emb.injective h; subst hj; exact hji (by decide)
      · rcases (hc₂_adj _).mp hne with h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 3 := emb.injective h; subst hj; exact hij (by decide)
      · exact absurd rfl hi3
      · exact absurd rfl hi4
      · have hj : j = 1 := emb.injective ((hl₁_adj _).mp hne); subst hj; exact hij (by decide)
    intro i j hij hji
    by_cases hi : i ≠ 3 ∧ i ≠ 4
    · exact hne_i i j hi.1 hi.2 hij hji
    · by_cases hj : j ≠ 3 ∧ j ≠ 4
      · rw [skew_symm_obst hSkew]; exact neg_eq_zero.mpr (hne_i j i hj.1 hj.2 hji hij)
      · rcases (by omega : i = 3 ∨ i = 4) with rfl | rfl <;>
          rcases (by omega : j = 3 ∨ j = 4) with rfl | rfl
        · exact skew_diag_obst hSkew _
        · exact absurd (by decide) hij
        · exact absurd (by decide) hji
        · exact skew_diag_obst hSkew _
  have hC : B₁.submatrix emb emb = M6 :=
    submatrix_eq_mkFinMat_of_arrows emb hSk₁ E6
      (by rintro ⟨i, j⟩ hp; simp only [E6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h <;> cases h
          · exact (hB₁_eq 0 1 (by decide)).trans h01
          · exact (hB₁_eq 1 2 (by decide)).trans h12
          · exact (hB₁_eq 2 3 (by decide)).trans h23
          · exact (hB₁_eq 3 4 (by decide)).trans h34
          · exact (hB₁_eq 4 0 (by decide)).trans h40
          · exact hw₁_dir)
      (fun i j hij hji ↦ (hB₁_eq i j (by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hij (by decide)
        · exact hji (by decide))).trans (hzero6 i j hij hji))
  have hEC := edgeCard_matMutWord_core_upper emb hSk₁ [0, 1, 2, 5, 0] hclosed
  rw [hC] at hEC
  have hdiff : nonzeroUpperCard M6 = 6 ∧
      nonzeroUpperCard (mutStepsFin M6 [0, 1, 2, 5, 0]) = 5 := by decide
  refine ⟨w₁ ++ ([0, 1, 2, 5, 0] : List (Fin 6)).map emb, ?_⟩
  rw [matMutWord_append]
  exact isTree_of_connected_and_edgeCard
    (diagramGraph_matMutWord_connected hSk₁ hConn₁ _)
    (by rw [hdiff.1, hdiff.2, hcard₁] at hEC; omega)

/-- **Obstruction 1 (`5`-cycle extension of `E₈`)**: A `9`-vertex skew-symmetric matrix whose
diagram consists of a cyclically oriented `5`-cycle `0 -> 1 -> 2 -> 3 -> 4 -> 0` together with a
length-`2` tail `6 - 5 - 1`, a leaf `7 - 3`, and a leaf `8 - 4` is not mutation-`1`-bounded
(witness word `[4, 3, 0, 7, 8]` after orienting tails). -/
theorem not_isMutationOneBounded_fiveCycle_E8
    {B : Matrix (Fin 9) (Fin 9) ℤ} (hSkew : Bᵀ = -B)
    (hcyc : B 0 1 = 1 ∧ B 1 2 = 1 ∧ B 2 3 = 1 ∧ B 3 4 = 1 ∧ B 4 0 = 1)
    (hG : ∀ i j : Fin 9, B i j ≠ 0 ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 1), (6, 5), (3, 7), (4, 8)] :
        List (Fin 9 × Fin 9)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 1), (6, 5), (3, 7), (4, 8)] :
        List (Fin 9 × Fin 9))) :
    ¬ IsMutationOneBounded B := by
  intro h1b
  let E9 : List (Fin 9 × Fin 9) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 1), (6, 5), (3, 7), (4, 8)]
  let M9 : Matrix (Fin 9) (Fin 9) ℤ := mkFinMat E9
  have hadj_iff : ∀ a b : Fin 9, B a b ≠ 0 ↔ M9 a b ≠ 0 := fun a b ↦ by
    rw [hG]; fin_cases a <;> fin_cases b <;> decide
  let t1 : Fin 3 → Fin 9 := ![6, 5, 1]
  obtain ⟨w₁, _, hw₁_dir, hw₁_other, hG1⟩ := exists_orient_path_tail 2 hSkew (h1b []) t1
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [t1])
    (by intro i x; rw [hadj_iff]; fin_cases i <;> fin_cases x <;> decide)
    (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁
  have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hadj₁ : ∀ a b : Fin 9, B₁ a b ≠ 0 ↔ M9 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hG1, diagramGraph_adj_iff_ne_zero hSkew]
    exact hadj_iff a b
  obtain ⟨w₂, hw₂_dir, hw₂_other, hG2⟩ :=
    exists_orient_leaf hSk₁ (h1b₁ []) 7 3 (by decide)
      (by intro x; rw [hadj₁]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₂ := matMutWord B₁ w₂
  have hSk₂ := matMutWord_skew hSk₁ w₂
  have h1b₂ := isMutationOneBounded_matMutWord h1b₁ w₂
  have hadj₂ : ∀ a b : Fin 9, B₂ a b ≠ 0 ↔ M9 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₂, hG2, diagramGraph_adj_iff_ne_zero hSk₁]
    exact hadj₁ a b
  obtain ⟨w₃, hw₃_dir, hw₃_other, hG3⟩ :=
    exists_orient_leaf hSk₂ (h1b₂ []) 8 4 (by decide)
      (by intro x; rw [hadj₂]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₃ := matMutWord B₂ w₃
  have hSk₃ := matMutWord_skew hSk₂ w₃
  have h1b₃ := isMutationOneBounded_matMutWord h1b₂ w₃
  have hadj₃ : ∀ a b : Fin 9, B₃ a b ≠ 0 ↔ M9 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₃, hG3, diagramGraph_adj_iff_ne_zero hSk₂]
    exact hadj₂ a b
  have hkeep : ∀ a b : Fin 9, a.val < 5 → b.val < 5 → B₃ a b = B a b := fun a b ha hb ↦ by
    rw [show B₃ a b = B₂ a b from hw₃_other a b (by omega),
      show B₂ a b = B₁ a b from hw₂_other a b (by omega),
      show B₁ a b = B a b from hw₁_other a b (fun m ↦ by fin_cases m <;> simp [t1] <;> omega)]
  have hB₃_eq : B₃ = M9 := by
    have hsub := submatrix_eq_mkFinMat_of_arrows (Function.Embedding.refl (Fin 9)) hSk₃ E9
      (by rintro ⟨a, b⟩ hp
          simp only [E9, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h | h | h <;> cases h
          · exact (hkeep 0 1 (by decide) (by decide)).trans hcyc.1
          · exact (hkeep 1 2 (by decide) (by decide)).trans hcyc.2.1
          · exact (hkeep 2 3 (by decide) (by decide)).trans hcyc.2.2.1
          · exact (hkeep 3 4 (by decide) (by decide)).trans hcyc.2.2.2.1
          · exact (hkeep 4 0 (by decide) (by decide)).trans hcyc.2.2.2.2
          · change B₃ 5 1 = 1
            rw [show B₃ 5 1 = B₂ 5 1 from hw₃_other 5 1 (by decide),
              show B₂ 5 1 = B₁ 5 1 from hw₂_other 5 1 (by decide)]
            simpa [B₁, t1] using hw₁_dir 1
          · change B₃ 6 5 = 1
            rw [show B₃ 6 5 = B₂ 6 5 from hw₃_other 6 5 (by decide),
              show B₂ 6 5 = B₁ 6 5 from hw₂_other 6 5 (by decide)]
            simpa [B₁, t1] using hw₁_dir 0
          · change B₃ 3 7 = 1
            have hsym : B₃ 3 7 = -B₃ 7 3 := skew_symm_obst hSk₃ 7 3
            rw [hsym, show B₃ 7 3 = B₂ 7 3 from hw₃_other 7 3 (by decide),
              show B₂ 7 3 = -1 from hw₂_dir]; decide
          · change B₃ 4 8 = 1
            have hsym : B₃ 4 8 = -B₃ 8 4 := skew_symm_obst hSk₃ 8 4
            rw [hsym, show B₃ 8 4 = -1 from hw₃_dir]; decide)
      (fun i j hij hji ↦ by
        by_contra hne; have hM := (hadj₃ i j).mp hne
        simp only [M9, mkFinMat_apply, hij, hji, ↓reduceIte] at hM; exact hM rfl)
    ext i j; exact congrFun (congrFun hsub i) j
  have hbad : |matMutWord B₃ [4, 3, 0, 7, 8] 2 3| ≤ 1 := h1b₃ [4, 3, 0, 7, 8] 2 3
  rw [hB₃_eq, matMutWord_eq_mutStepsFin] at hbad
  have hval : |(mutStepsFin M9 [4, 3, 0, 7, 8]) 2 3| = 2 := by decide
  omega

/-- **Obstruction 2 (`C₆` with two leaves at distance `2`)**: An `8`-vertex skew-symmetric matrix
whose diagram consists of a cyclically oriented `6`-cycle `0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 0`
together with leaves `6 - 0` and `7 - 2` is not mutation-`1`-bounded (witness word
`[0, 1, 2, 5, 6, 7]` after orienting leaves). -/
theorem not_isMutationOneBounded_C6_two_leaves
    {B : Matrix (Fin 8) (Fin 8) ℤ} (hSkew : Bᵀ = -B)
    (hcyc : B 0 1 = 1 ∧ B 1 2 = 1 ∧ B 2 3 = 1 ∧ B 3 4 = 1 ∧ B 4 5 = 1 ∧ B 5 0 = 1)
    (hG : ∀ i j : Fin 8, B i j ≠ 0 ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 0), (7, 2)] :
        List (Fin 8 × Fin 8)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 0), (7, 2)] :
        List (Fin 8 × Fin 8))) :
    ¬ IsMutationOneBounded B := by
  intro h1b
  let E8 : List (Fin 8 × Fin 8) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 0), (7, 2)]
  let M8 : Matrix (Fin 8) (Fin 8) ℤ := mkFinMat E8
  have hadj_iff : ∀ a b : Fin 8, B a b ≠ 0 ↔ M8 a b ≠ 0 := fun a b ↦ by
    rw [hG]; fin_cases a <;> fin_cases b <;> decide
  obtain ⟨w₁, hw₁_dir, hw₁_other, hG1⟩ :=
    exists_orient_leaf hSkew (h1b []) 6 0 (by decide)
      (by intro x; rw [hadj_iff]; fin_cases x <;> decide) 1 (Or.inl rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁
  have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hadj₁ : ∀ a b : Fin 8, B₁ a b ≠ 0 ↔ M8 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hG1, diagramGraph_adj_iff_ne_zero hSkew]
    exact hadj_iff a b
  obtain ⟨w₂, hw₂_dir, hw₂_other, hG2⟩ :=
    exists_orient_leaf hSk₁ (h1b₁ []) 7 2 (by decide)
      (by intro x; rw [hadj₁]; fin_cases x <;> decide) 1 (Or.inl rfl)
  let B₂ := matMutWord B₁ w₂
  have hSk₂ := matMutWord_skew hSk₁ w₂
  have h1b₂ := isMutationOneBounded_matMutWord h1b₁ w₂
  have hadj₂ : ∀ a b : Fin 8, B₂ a b ≠ 0 ↔ M8 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₂, hG2, diagramGraph_adj_iff_ne_zero hSk₁]
    exact hadj₁ a b
  have hkeep : ∀ a b : Fin 8, a.val < 6 → b.val < 6 → B₂ a b = B a b := fun a b ha hb ↦ by
    rw [show B₂ a b = B₁ a b from hw₂_other a b (by omega),
      show B₁ a b = B a b from hw₁_other a b (by omega)]
  have hB₂_eq : B₂ = M8 := by
    have hsub := submatrix_eq_mkFinMat_of_arrows (Function.Embedding.refl (Fin 8)) hSk₂ E8
      (by rintro ⟨a, b⟩ hp
          simp only [E8, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h | h <;> cases h
          · exact (hkeep 0 1 (by decide) (by decide)).trans hcyc.1
          · exact (hkeep 1 2 (by decide) (by decide)).trans hcyc.2.1
          · exact (hkeep 2 3 (by decide) (by decide)).trans hcyc.2.2.1
          · exact (hkeep 3 4 (by decide) (by decide)).trans hcyc.2.2.2.1
          · exact (hkeep 4 5 (by decide) (by decide)).trans hcyc.2.2.2.2.1
          · exact (hkeep 5 0 (by decide) (by decide)).trans hcyc.2.2.2.2.2
          · exact (hw₂_other 6 0 (by decide)).trans hw₁_dir
          · exact hw₂_dir)
      (fun i j hij hji ↦ by
        by_contra hne; have hM := (hadj₂ i j).mp hne
        simp only [M8, mkFinMat_apply, hij, hji, ↓reduceIte] at hM; exact hM rfl)
    ext i j; exact congrFun (congrFun hsub i) j
  have hbad : |matMutWord B₂ [0, 1, 2, 5, 6, 7] 2 3| ≤ 1 := h1b₂ [0, 1, 2, 5, 6, 7] 2 3
  rw [hB₂_eq, matMutWord_eq_mutStepsFin] at hbad
  have hval : |(mutStepsFin M8 [0, 1, 2, 5, 6, 7]) 2 3| = 2 := by decide
  omega

private lemma fin_cons_inj_obst {K : Type*} {n : ℕ} {x : K} {f : Fin n → K}
    (hx : ∀ i, x ≠ f i) (hf : Function.Injective f) :
    Function.Injective (Matrix.vecCons x f) := by
  intro a b
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro h
  · rfl
  · exact absurd h (hx j)
  · exact absurd h.symm (hx i)
  · exact congrArg Fin.succ (hf h)

private def E7_core : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (5, 1), (6, 2)]

private def E8_core : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (5, 1), (6, 2), (6, 7)]

private theorem M7_core_diff :
    nonzeroUpperCard (mkFinMat E7_core) = 7 ∧
      nonzeroUpperCard (mutStepsFin (mkFinMat E7_core) [0, 1, 4, 5, 2, 6]) = 6 := by decide

private theorem M8_core_diff :
    nonzeroUpperCard (mkFinMat E8_core) = 8 ∧
      nonzeroUpperCard (mutStepsFin (mkFinMat E8_core) [0, 1, 4, 5, 2, 6]) = 8 := by decide

private theorem M8_core_row7 :
    (∀ j : Fin 8, mutStepsFin (mkFinMat E8_core) [0, 1, 4, 5, 2, 6] 7 j ≠ 0 ↔
        j = 6 ∨ j = 2) ∧
      mutStepsFin (mkFinMat E8_core) [0, 1, 4, 5, 2, 6] 7 6 = 1 ∧
      mutStepsFin (mkFinMat E8_core) [0, 1, 4, 5, 2, 6] 6 2 = 1 ∧
      mutStepsFin (mkFinMat E8_core) [0, 1, 4, 5, 2, 6] 2 7 = 1 := by decide

private lemma four_cycle_two_leaves_zero {K : Type*} [Fintype K] [DecidableEq K]
    {B B₃ : Matrix K K ℤ} (hSkew : Bᵀ = -B) (hSk₃ : B₃ᵀ = -B₃)
    (hConn₃ : (TauCeti.diagramGraph B₃).Connected)
    (hG3 : TauCeti.diagramGraph B₃ = TauCeti.diagramGraph B)
    (hcard₃ : (TauCeti.diagramGraph B₃).edgeFinset.card = Fintype.card K)
    (c₀ c₁ c₂ c₃ l₀ l₁ t0 : K)
    (hinj : Function.Injective ![c₀, c₁, c₂, c₃, l₀, l₁, t0])
    (hB₃_01 : B₃ c₀ c₁ = 1) (hB₃_12 : B₃ c₁ c₂ = 1) (hB₃_23 : B₃ c₂ c₃ = 1)
    (hB₃_30 : B₃ c₃ c₀ = 1) (hl0c0 : B₃ l₀ c₀ = 1) (hl1c1 : B₃ l₁ c₁ = 1)
    (ht0c2 : B₃ t0 c₂ = 1)
    (hB₃_zero : ∀ a b : K, B a b = 0 → B₃ a b = 0)
    (hc₀_adj : ∀ x : K, B c₀ x ≠ 0 ↔ x = c₁ ∨ x = c₃ ∨ x = l₀)
    (hc₁_adj : ∀ x : K, B c₁ x ≠ 0 ↔ x = c₀ ∨ x = c₂ ∨ x = l₁)
    (hc₂_adj : ∀ x : K, B c₂ x ≠ 0 ↔ x = c₁ ∨ x = c₃ ∨ x = t0)
    (hl₀_adj : ∀ x : K, B l₀ x ≠ 0 ↔ x = c₀)
    (hl₁_adj : ∀ x : K, B l₁ x ≠ 0 ↔ x = c₁)
    (ht0_adj : ∀ x : K, B t0 x ≠ 0 ↔ x = c₂) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B₃ w)).IsTree := by
  let emb : Fin 7 ↪ K := ⟨![c₀, c₁, c₂, c₃, l₀, l₁, t0], hinj⟩
  have hmem7 : ∀ x : K,
      (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃ ∨ x = l₀ ∨ x = l₁ ∨ x = t0) →
        x ∈ Set.range emb := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
            | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
  have hclosed : ∀ m ∈ ([0, 1, 4, 5, 2, 6] : List (Fin 7)),
      ∀ x ∉ Set.range emb, B₃ (emb m) x = 0 := by
    intro m hm x hx; by_contra hne
    have hadj : B (emb m) x ≠ 0 := (diagramGraph_adj_iff_ne_zero hSkew).mp
      (hG3 ▸ (diagramGraph_adj_iff_ne_zero hSk₃).mpr hne)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hc₀_adj x).mp hadj with rfl | rfl | rfl <;> exact hx (hmem7 _ (by tauto))
    · rcases (hc₁_adj x).mp hadj with rfl | rfl | rfl <;> exact hx (hmem7 _ (by tauto))
    · rcases (hl₀_adj x).mp hadj with rfl; exact hx (hmem7 _ (by tauto))
    · rcases (hl₁_adj x).mp hadj with rfl; exact hx (hmem7 _ (by tauto))
    · rcases (hc₂_adj x).mp hadj with rfl | rfl | rfl <;> exact hx (hmem7 _ (by tauto))
    · rcases (ht0_adj x).mp hadj with rfl; exact hx ⟨2, rfl⟩
  have hzero7 : ∀ (i j : Fin 7), (i, j) ∉ E7_core → (j, i) ∉ E7_core →
      B (emb i) (emb j) = 0 := by
    have hne_i : ∀ (i j : Fin 7), i ≠ 3 → (i, j) ∉ E7_core → (j, i) ∉ E7_core →
        B (emb i) (emb j) = 0 := by
      intro i j hi3 hij hji; by_contra hne
      fin_cases i
      · rcases (hc₀_adj _).mp hne with h | h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 3 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 4 := emb.injective h; subst hj; exact hji (by decide)
      · rcases (hc₁_adj _).mp hne with h | h | h
        · have hj : j = 0 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 2 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 5 := emb.injective h; subst hj; exact hji (by decide)
      · rcases (hc₂_adj _).mp hne with h | h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 3 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 6 := emb.injective h; subst hj; exact hji (by decide)
      · exact absurd rfl hi3
      · have hj : j = 0 := emb.injective ((hl₀_adj _).mp hne); subst hj; exact hij (by decide)
      · have hj : j = 1 := emb.injective ((hl₁_adj _).mp hne); subst hj; exact hij (by decide)
      · have hj : j = 2 := emb.injective ((ht0_adj _).mp hne); subst hj; exact hij (by decide)
    intro i j hij hji
    by_cases hi3 : i = 3
    · by_cases hj3 : j = 3
      · subst hi3; subst hj3; exact skew_diag_obst hSkew _
      · rw [skew_symm_obst hSkew]; exact neg_eq_zero.mpr (hne_i j i hj3 hji hij)
    · exact hne_i i j hi3 hij hji
  have hC : B₃.submatrix emb emb = mkFinMat E7_core :=
    submatrix_eq_mkFinMat_of_arrows emb hSk₃ E7_core
      (by rintro ⟨i, j⟩ hp
          simp only [E7_core, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h <;> cases h
          · exact hB₃_01
          · exact hB₃_12
          · exact hB₃_23
          · exact hB₃_30
          · exact hl0c0
          · exact hl1c1
          · exact ht0c2)
      (fun i j hij hji ↦ hB₃_zero _ _ (hzero7 i j hij hji))
  have hEC := edgeCard_matMutWord_core_upper emb hSk₃ [0, 1, 4, 5, 2, 6] hclosed
  rw [hC] at hEC
  refine ⟨([0, 1, 4, 5, 2, 6] : List (Fin 7)).map emb, ?_⟩
  exact isTree_of_connected_and_edgeCard
    (diagramGraph_matMutWord_connected hSk₃ hConn₃ _)
    (by rw [M7_core_diff.1, M7_core_diff.2, hcard₃] at hEC; omega)

private lemma four_cycle_two_leaves_succ {K : Type*} [Fintype K] [DecidableEq K]
    {B B₃ : Matrix K K ℤ} (hSkew : Bᵀ = -B) (hSk₃ : B₃ᵀ = -B₃)
    (h1b₃ : IsMutationOneBounded B₃)
    (hConn₃ : (TauCeti.diagramGraph B₃).Connected)
    (hG3 : TauCeti.diagramGraph B₃ = TauCeti.diagramGraph B)
    (hcard₃ : (TauCeti.diagramGraph B₃).edgeFinset.card = Fintype.card K)
    {k' : ℕ} (c₀ c₁ c₃ l₀ l₁ : K) (t : Fin (k' + 3) → K)
    (ht_inj : Function.Injective t)
    (hc₀ : c₀ ∉ Set.range t) (hc₁ : c₁ ∉ Set.range t) (hc₃ : c₃ ∉ Set.range t)
    (hl₀ : l₀ ∉ Set.range t) (hl₁ : l₁ ∉ Set.range t)
    (hinj : Function.Injective
      ![c₀, c₁, t ⟨k' + 2, by omega⟩, c₃, l₀, l₁,
        t ⟨k' + 1, by omega⟩, t ⟨k', by omega⟩])
    (hB₃_01 : B₃ c₀ c₁ = 1) (hB₃_12 : B₃ c₁ (t ⟨k' + 2, by omega⟩) = 1)
    (hB₃_23 : B₃ (t ⟨k' + 2, by omega⟩) c₃ = 1) (hB₃_30 : B₃ c₃ c₀ = 1)
    (hl0c0 : B₃ l₀ c₀ = 1) (hl1c1 : B₃ l₁ c₁ = 1)
    (htkc2 : B₃ (t ⟨k' + 1, by omega⟩) (t ⟨k' + 2, by omega⟩) = 1)
    (hhi_lo : B₃ (t ⟨k' + 1, by omega⟩) (t ⟨k', by omega⟩) = 1)
    (hB₃_zero : ∀ a b : K, B a b = 0 → B₃ a b = 0)
    (hc₀_adj : ∀ x : K, B c₀ x ≠ 0 ↔ x = c₁ ∨ x = c₃ ∨ x = l₀)
    (hc₁_adj : ∀ x : K, B c₁ x ≠ 0 ↔ x = c₀ ∨ x = t ⟨k' + 2, by omega⟩ ∨ x = l₁)
    (hc₂_adj : ∀ x : K, B (t ⟨k' + 2, by omega⟩) x ≠ 0 ↔
      x = c₁ ∨ x = c₃ ∨ x = t ⟨k' + 1, by omega⟩)
    (hl₀_adj : ∀ x : K, B l₀ x ≠ 0 ↔ x = c₀)
    (hl₁_adj : ∀ x : K, B l₁ x ≠ 0 ↔ x = c₁)
    (ht_adj : ∀ (i : Fin (k' + 2)) (x : K),
      B (t i.castSucc) x ≠ 0 ↔
        x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B₃ w)).IsTree := by
  let c₂ := t ⟨k' + 2, by omega⟩
  let t_hi := t ⟨k' + 1, by omega⟩
  let t_lo := t ⟨k', by omega⟩
  have hc2_hi : c₂ ≠ t_hi := fun h ↦ by have := congrArg Fin.val (ht_inj h); simp at this
  let emb : Fin 8 ↪ K := ⟨![c₀, c₁, c₂, c₃, l₀, l₁, t_hi, t_lo], hinj⟩
  have hmem8 : ∀ x : K,
      (x = c₀ ∨ x = c₁ ∨ x = c₂ ∨ x = c₃ ∨ x = l₀ ∨ x = l₁ ∨ x = t_hi) →
        x ∈ Set.range emb := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
            | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
  have hclosed : ∀ m ∈ ([0, 1, 4, 5, 2, 6] : List (Fin 8)),
      ∀ x ∉ Set.range emb, B₃ (emb m) x = 0 := by
    intro m hm x hx; by_contra hne
    have hadj : B (emb m) x ≠ 0 := (diagramGraph_adj_iff_ne_zero hSkew).mp
      (hG3 ▸ (diagramGraph_adj_iff_ne_zero hSk₃).mpr hne)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hc₀_adj x).mp hadj with rfl | rfl | rfl <;> exact hx (hmem8 _ (by tauto))
    · rcases (hc₁_adj x).mp hadj with rfl | rfl | rfl <;> exact hx (hmem8 _ (by tauto))
    · rcases (hl₀_adj x).mp hadj with rfl; exact hx (hmem8 _ (by tauto))
    · rcases (hl₁_adj x).mp hadj with rfl; exact hx (hmem8 _ (by tauto))
    · rcases (hc₂_adj x).mp hadj with rfl | rfl | rfl <;> exact hx (hmem8 _ (by tauto))
    · rcases (ht_adj ⟨k' + 1, by omega⟩ x).mp hadj with rfl | ⟨_, rfl⟩
      · exact hx ⟨2, rfl⟩
      · exact hx ⟨7, rfl⟩
  have hzero8 : ∀ (i j : Fin 8), (i, j) ∉ E8_core → (j, i) ∉ E8_core →
      B (emb i) (emb j) = 0 := by
    have hne_i : ∀ (i j : Fin 8), i ≠ 3 → i ≠ 7 → (i, j) ∉ E8_core → (j, i) ∉ E8_core →
        B (emb i) (emb j) = 0 := by
      intro i j hi3 hi7 hij hji; by_contra hne
      fin_cases i
      · rcases (hc₀_adj _).mp hne with h | h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 3 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 4 := emb.injective h; subst hj; exact hji (by decide)
      · rcases (hc₁_adj _).mp hne with h | h | h
        · have hj : j = 0 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 2 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 5 := emb.injective h; subst hj; exact hji (by decide)
      · rcases (hc₂_adj _).mp hne with h | h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 3 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 6 := emb.injective h; subst hj; exact hji (by decide)
      · exact absurd rfl hi3
      · have hj : j = 0 := emb.injective ((hl₀_adj _).mp hne); subst hj; exact hij (by decide)
      · have hj : j = 1 := emb.injective ((hl₁_adj _).mp hne); subst hj; exact hij (by decide)
      · rcases (ht_adj ⟨k' + 1, by omega⟩ _).mp hne with h | ⟨_, h⟩
        · have hj : j = 2 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 7 := emb.injective h; subst hj; exact hij (by decide)
      · exact absurd rfl hi7
    have h37 : B c₃ t_lo = 0 := by
      by_contra hne; have hne' : B t_lo c₃ ≠ 0 := by rw [skew_symm_obst hSkew]; omega
      rcases (ht_adj ⟨k', by omega⟩ c₃).mp hne' with h | ⟨_, h⟩ <;> exact hc₃ ⟨_, h.symm⟩
    intro i j hij hji
    by_cases hi : i ≠ 3 ∧ i ≠ 7
    · exact hne_i i j hi.1 hi.2 hij hji
    · by_cases hj : j ≠ 3 ∧ j ≠ 7
      · rw [skew_symm_obst hSkew]; exact neg_eq_zero.mpr (hne_i j i hj.1 hj.2 hji hij)
      · rcases (by omega : i = 3 ∨ i = 7) with rfl | rfl <;>
          rcases (by omega : j = 3 ∨ j = 7) with rfl | rfl
        · exact skew_diag_obst hSkew _
        · exact h37
        · rw [skew_symm_obst hSkew]; exact neg_eq_zero.mpr h37
        · exact skew_diag_obst hSkew _
  have hC : B₃.submatrix emb emb = mkFinMat E8_core :=
    submatrix_eq_mkFinMat_of_arrows emb hSk₃ E8_core
      (by rintro ⟨i, j⟩ hp
          simp only [E8_core, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h | h <;> cases h
          · exact hB₃_01
          · exact hB₃_12
          · exact hB₃_23
          · exact hB₃_30
          · exact hl0c0
          · exact hl1c1
          · exact htkc2
          · exact hhi_lo)
      (fun i j hij hji ↦ hB₃_zero _ _ (hzero8 i j hij hji))
  let w_core : List (Fin 8) := [0, 1, 4, 5, 2, 6]
  let B₄ := matMutWord B₃ (w_core.map emb)
  have hEC := edgeCard_matMutWord_core_upper emb hSk₃ w_core hclosed
  rw [hC] at hEC
  have hcard₄ : (TauCeti.diagramGraph B₄).edgeFinset.card = Fintype.card K := by
    rw [M8_core_diff.1, M8_core_diff.2, hcard₃] at hEC
    exact Nat.add_right_cancel hEC
  have hSk₄ := matMutWord_skew hSk₃ (w_core.map emb)
  have h1b₄ := isMutationOneBounded_matMutWord h1b₃ (w_core.map emb)
  have hConn₄ := diagramGraph_matMutWord_connected hSk₃ hConn₃ (w_core.map emb)
  have hB₄_in : ∀ i j : Fin 8, B₄ (emb i) (emb j) = mutStepsFin (mkFinMat E8_core) w_core i j :=
    core_mut_apply emb hSk₃ w_core (mkFinMat E8_core) hclosed hC
  have hB₄_out : ∀ x y : K, (x ∉ Set.range emb ∨ y ∉ Set.range emb) →
      B₄ x y = B₃ x y := (matMutWord_submatrix_emb_core emb hSk₃ w_core hclosed).2
  let t' : Fin (k' + 1) → K := fun i ↦ t ⟨i.val, by omega⟩
  have ht'_inj : Function.Injective t' := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val (ht_inj h); simpa using this)
  have hhi_not : t_hi ∉ Set.range t' := fun ⟨i, hi⟩ ↦ by
    have := congrArg Fin.val (ht_inj hi); simp at this; omega
  have hc2_not : c₂ ∉ Set.range t' := fun ⟨i, hi⟩ ↦ by
    have := congrArg Fin.val (ht_inj hi); simp at this; omega
  have ht_lo_adj : ∀ x : K, B₄ (t' ⟨k', by omega⟩) x ≠ 0 ↔
      x = t_hi ∨ x = c₂ ∨ (∃ h : 0 < k', x = t' ⟨k' - 1, by omega⟩) := by
    intro x
    by_cases hx : x ∈ Set.range emb
    · rcases hx with ⟨j, rfl⟩
      change B₄ (emb 7) (emb j) ≠ 0 ↔ _
      rw [hB₄_in 7 j, M8_core_row7.1 j]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (h | h | ⟨hpos, h⟩)
        · exact Or.inl (emb.injective h)
        · exact Or.inr (emb.injective h)
        · exfalso
          fin_cases j
          · exact hc₀ ⟨_, h.symm⟩
          · exact hc₁ ⟨_, h.symm⟩
          · have := congrArg Fin.val (ht_inj h); simp at this; omega
          · exact hc₃ ⟨_, h.symm⟩
          · exact hl₀ ⟨_, h.symm⟩
          · exact hl₁ ⟨_, h.symm⟩
          · have := congrArg Fin.val (ht_inj h); simp at this; omega
          · have := congrArg Fin.val (ht_inj h); simp at this; omega
    · have hta := ht_adj ⟨k', by omega⟩ x
      rw [hB₄_out _ x (Or.inr hx), ← diagramGraph_adj_iff_ne_zero hSk₃, hG3,
        diagramGraph_adj_iff_ne_zero hSkew]
      change B (t (⟨k', by omega⟩ : Fin (k' + 2)).castSucc) x ≠ 0 ↔ _; rw [hta]
      exact ⟨by rintro (rfl | ⟨hpos, rfl⟩)
                · exact absurd ⟨6, rfl⟩ hx
                · exact Or.inr (Or.inr ⟨hpos, rfl⟩),
             by rintro (rfl | rfl | ⟨hpos, rfl⟩)
                · exact absurd ⟨6, rfl⟩ hx
                · exact absurd ⟨2, rfl⟩ hx
                · exact Or.inr ⟨hpos, rfl⟩⟩
  have ht'_adj : ∀ (i : Fin k') (x : K), B₄ (t' i.castSucc) x ≠ 0 ↔
      x = t' i.succ ∨ (∃ h : 0 < i.val, x = t' ⟨i.val - 1, by omega⟩) := by
    intro i x
    have hnot : t' i.castSucc ∉ Set.range emb := by
      rintro ⟨j, hj⟩; fin_cases j
      · exact hc₀ ⟨_, hj.symm⟩
      · exact hc₁ ⟨_, hj.symm⟩
      · have := congrArg Fin.val (ht_inj hj); simp at this; omega
      · exact hc₃ ⟨_, hj.symm⟩
      · exact hl₀ ⟨_, hj.symm⟩
      · exact hl₁ ⟨_, hj.symm⟩
      · have := congrArg Fin.val (ht_inj hj); simp at this; omega
      · have := congrArg Fin.val (ht_inj hj); simp at this; omega
    have hta := ht_adj ⟨i.val, by omega⟩ x
    rw [hB₄_out _ x (Or.inl hnot), ← diagramGraph_adj_iff_ne_zero hSk₃, hG3,
      diagramGraph_adj_iff_ne_zero hSkew]
    exact hta
  obtain ⟨w_tail, htree⟩ :=
    exists_tree_of_single_triangle_tail hSk₄ h1b₄ hConn₄ hcard₄ t_hi c₂ t' ht'_inj
      hhi_not hc2_not hc2_hi.symm
      (by change B₄ (emb 7) (emb 6) = 1; rw [hB₄_in 7 6]; exact M8_core_row7.2.1)
      (by change B₄ (emb 6) (emb 2) = 1; rw [hB₄_in 6 2]; exact M8_core_row7.2.2.1)
      (by change B₄ (emb 2) (emb 7) = 1; rw [hB₄_in 2 7]; exact M8_core_row7.2.2.2)
      ht_lo_adj ht'_adj
  exact ⟨w_core.map emb ++ w_tail, by rwa [matMutWord_append]⟩

/-- **Move (3) — `4`-Cycle with Two Leaves and a Path Tail**: A connected skew-symmetric
mutation-`1`-bounded matrix with `|E| = |K|` containing a directed `4`-cycle
`c₀ -> c₁ -> c₂ -> c₃ -> c₀` with single leaves at `c₀, c₁` and a nonempty path tail
`t 0 - ... - t (k + 1) = c₂` at `c₂` is mutation-equivalent to a tree. -/
theorem exists_tree_of_four_cycle_two_leaves_tail {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K)
    {k : ℕ} (c₀ c₁ c₃ l₀ l₁ : K) (t : Fin (k + 2) → K)
    (ht_inj : Function.Injective t)
    (hc₀ : c₀ ∉ Set.range t) (hc₁ : c₁ ∉ Set.range t) (hc₃ : c₃ ∉ Set.range t)
    (hl₀ : l₀ ∉ Set.range t) (hl₁ : l₁ ∉ Set.range t)
    (h01 : c₀ ≠ c₁) (h03 : c₀ ≠ c₃) (h0l0 : c₀ ≠ l₀) (h0l1 : c₀ ≠ l₁)
    (h13 : c₁ ≠ c₃) (h1l0 : c₁ ≠ l₀) (h1l1 : c₁ ≠ l₁)
    (h3l0 : c₃ ≠ l₀) (h3l1 : c₃ ≠ l₁) (hl01 : l₀ ≠ l₁)
    (hB01 : B c₀ c₁ = 1) (hB12 : B c₁ (t ⟨k + 1, by omega⟩) = 1)
    (hB23 : B (t ⟨k + 1, by omega⟩) c₃ = 1) (hB30 : B c₃ c₀ = 1)
    (hc₀_adj : ∀ x : K, B c₀ x ≠ 0 ↔ x = c₁ ∨ x = c₃ ∨ x = l₀)
    (hc₁_adj : ∀ x : K, B c₁ x ≠ 0 ↔ x = c₀ ∨ x = t ⟨k + 1, by omega⟩ ∨ x = l₁)
    (hc₂_adj : ∀ x : K, B (t ⟨k + 1, by omega⟩) x ≠ 0 ↔
      x = c₁ ∨ x = c₃ ∨ x = t ⟨k, by omega⟩)
    (hl₀_adj : ∀ x : K, B l₀ x ≠ 0 ↔ x = c₀)
    (hl₁_adj : ∀ x : K, B l₁ x ≠ 0 ↔ x = c₁)
    (ht_adj : ∀ (i : Fin (k + 1)) (x : K),
      B (t i.castSucc) x ≠ 0 ↔
        x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩)) :
    ∃ word : List K, (TauCeti.diagramGraph (matMutWord B word)).IsTree := by
  let c₂ := t ⟨k + 1, by omega⟩
  obtain ⟨w₁, hw₁_dir, hw₁_other, hG1⟩ :=
    exists_orient_leaf hSkew (h1b []) l₀ c₀ h0l0.symm hl₀_adj 1 (Or.inl rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁; have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hl₁_adj₁ : ∀ x : K, B₁ l₁ x ≠ 0 ↔ x = c₁ := fun x ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hG1, diagramGraph_adj_iff_ne_zero hSkew]
    exact hl₁_adj x
  obtain ⟨w₂, hw₂_dir, hw₂_other, hG2'⟩ :=
    exists_orient_leaf hSk₁ (h1b₁ []) l₁ c₁ h1l1.symm hl₁_adj₁ 1 (Or.inl rfl)
  let B₂ := matMutWord B₁ w₂
  have hSk₂ := matMutWord_skew hSk₁ w₂; have h1b₂ := isMutationOneBounded_matMutWord h1b₁ w₂
  have hG2 : TauCeti.diagramGraph B₂ = TauCeti.diagramGraph B := hG2'.trans hG1
  have ht_adj₂ : ∀ (i : Fin (k + 1)) (x : K), B₂ (t i.castSucc) x ≠ 0 ↔
      x = t i.succ ∨ (∃ h : 0 < i.val, x = t ⟨i.val - 1, by omega⟩) := fun i x ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₂, hG2, diagramGraph_adj_iff_ne_zero hSkew]
    exact ht_adj i x
  let ε : Fin (k + 1) → ℤ := fun i ↦ if i.val = k then 1 else -1
  obtain ⟨w₃, _, hw₃_dir, hw₃_other, hG3'⟩ :=
    exists_orient_path_tail (k + 1) hSk₂ (h1b₂ []) t ht_inj ht_adj₂
      ε (fun i ↦ by dsimp [ε]; split_ifs <;> simp)
  let w_pre := w₁ ++ w₂ ++ w₃
  let B₃ := matMutWord B w_pre
  have hB₃_def : B₃ = matMutWord B₂ w₃ := by simp [B₃, w_pre, B₂, B₁, matMutWord_append]
  have hSk₃ := matMutWord_skew hSkew w_pre
  have h1b₃ := isMutationOneBounded_matMutWord h1b w_pre
  have hConn₃ := diagramGraph_matMutWord_connected hSkew hConn w_pre
  have hG3 : TauCeti.diagramGraph B₃ = TauCeti.diagramGraph B := by
    rw [hB₃_def]; exact hG3'.trans hG2
  have hcard₃ : (TauCeti.diagramGraph B₃).edgeFinset.card = Fintype.card K :=
    (edgeCard_congr_obst hG3).trans hcard
  have hB₃_unchanged : ∀ a b : K,
      ¬((a = l₀ ∧ b = c₀) ∨ (a = c₀ ∧ b = l₀)) →
      ¬((a = l₁ ∧ b = c₁) ∨ (a = c₁ ∧ b = l₁)) →
      (a ∉ Set.range t ∨ b ∉ Set.range t) → B₃ a b = B a b := fun a b h1 h2 h3 ↦ by
    rw [hB₃_def, hw₃_other a b (fun i ↦ by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases h3 with h | h <;> exact h ⟨_, rfl⟩),
      hw₂_other a b h2, hw₁_other a b h1]
  have hl0c0 : B₃ l₀ c₀ = 1 := by
    rw [hB₃_def,
      hw₃_other l₀ c₀ (fun _ ↦ by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hl₀ ⟨_, h.symm⟩),
      hw₂_other l₀ c₀ (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hl01 h; exact h0l1 h])]
    exact hw₁_dir
  have hl1c1 : B₃ l₁ c₁ = 1 := by
    rw [hB₃_def,
      hw₃_other l₁ c₁ (fun _ ↦ by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hl₁ ⟨_, h.symm⟩)]
    exact hw₂_dir
  have htkc2 : B₃ (t ⟨k, by omega⟩) c₂ = 1 := by
    rw [hB₃_def]; simpa [ε] using hw₃_dir ⟨k, by omega⟩
  have hB₃_01 : B₃ c₀ c₁ = 1 :=
    (hB₃_unchanged c₀ c₁ (by tauto) (by tauto) (Or.inl hc₀)).trans hB01
  have hB₃_12 : B₃ c₁ c₂ = 1 :=
    (hB₃_unchanged c₁ c₂ (by tauto)
      (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact h1l1 h; exact hl₁ ⟨_, h⟩]) (Or.inl hc₁)).trans hB12
  have hB₃_23 : B₃ c₂ c₃ = 1 :=
    (hB₃_unchanged c₂ c₃
      (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hl₀ ⟨_, h⟩; exact hc₀ ⟨_, h⟩])
      (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hl₁ ⟨_, h⟩; exact hc₁ ⟨_, h⟩])
      (Or.inr hc₃)).trans hB23
  have hB₃_30 : B₃ c₃ c₀ = 1 :=
    (hB₃_unchanged c₃ c₀ (by tauto) (by tauto) (Or.inl hc₃)).trans hB30
  have hB₃_zero : ∀ a b : K, B a b = 0 → B₃ a b = 0 := fun a b h0 ↦ by
    by_contra hne
    exact ((diagramGraph_adj_iff_ne_zero hSkew).mp
      (hG3 ▸ (diagramGraph_adj_iff_ne_zero hSk₃).mpr hne)) h0
  have hne_t : ∀ i : Fin (k + 2),
      c₀ ≠ t i ∧ c₁ ≠ t i ∧ c₃ ≠ t i ∧ l₀ ≠ t i ∧ l₁ ≠ t i := fun i ↦
    ⟨fun h ↦ hc₀ ⟨i, h.symm⟩, fun h ↦ hc₁ ⟨i, h.symm⟩,
     fun h ↦ hc₃ ⟨i, h.symm⟩, fun h ↦ hl₀ ⟨i, h.symm⟩, fun h ↦ hl₁ ⟨i, h.symm⟩⟩
  have hinj6_of : ∀ {r : ℕ} (tail : Fin r → K),
      (∀ i, c₀ ≠ tail i ∧ c₁ ≠ tail i ∧ c₂ ≠ tail i ∧ c₃ ≠ tail i ∧
        l₀ ≠ tail i ∧ l₁ ≠ tail i) → Function.Injective tail →
      Function.Injective (Matrix.vecCons c₀ (Matrix.vecCons c₁ (Matrix.vecCons c₂
        (Matrix.vecCons c₃ (Matrix.vecCons l₀ (Matrix.vecCons l₁ tail)))))) :=
    fun tail ht htinj ↦
      fin_cons_inj_obst (fun i ↦ Fin.cases h01 (Fin.cases (hne_t _).1 (Fin.cases h03
        (Fin.cases h0l0 (Fin.cases h0l1 (fun j ↦ (ht j).1))))) i)
      (fin_cons_inj_obst (fun i ↦ Fin.cases (hne_t _).2.1 (Fin.cases h13 (Fin.cases h1l0
        (Fin.cases h1l1 (fun j ↦ (ht j).2.1)))) i)
      (fin_cons_inj_obst (fun i ↦ Fin.cases (hne_t _).2.2.1.symm
        (Fin.cases (hne_t _).2.2.2.1.symm
          (Fin.cases (hne_t _).2.2.2.2.symm (fun j ↦ (ht j).2.2.1))) i)
      (fin_cons_inj_obst (fun i ↦ Fin.cases h3l0 (Fin.cases h3l1 (fun j ↦ (ht j).2.2.2.1)) i)
      (fin_cons_inj_obst (fun i ↦ Fin.cases hl01 (fun j ↦ (ht j).2.2.2.2.1) i)
      (fin_cons_inj_obst (fun j ↦ (ht j).2.2.2.2.2) htinj)))))
  cases k with
  | zero =>
    obtain ⟨w, htree⟩ := four_cycle_two_leaves_zero hSkew hSk₃ hConn₃ hG3 hcard₃
      c₀ c₁ c₂ c₃ l₀ l₁ (t ⟨0, by omega⟩)
      (hinj6_of ![t ⟨0, by omega⟩] (fun i ↦ by
        fin_cases i; refine ⟨(hne_t _).1, (hne_t _).2.1, ?_, (hne_t _).2.2.1,
          (hne_t _).2.2.2.1, (hne_t _).2.2.2.2⟩
        intro h; have := congrArg Fin.val (ht_inj h); simp at this)
        (Function.injective_of_subsingleton _))
      hB₃_01 hB₃_12 hB₃_23 hB₃_30 hl0c0 hl1c1 htkc2 hB₃_zero
      hc₀_adj hc₁_adj hc₂_adj hl₀_adj hl₁_adj
      (fun x ↦ by
        have h := ht_adj ⟨0, by omega⟩ x
        exact h.trans ⟨by rintro (rfl | ⟨hpos, _⟩) <;> [rfl; omega], fun hx ↦ Or.inl hx⟩)
    exact ⟨w_pre ++ w, by rwa [matMutWord_append]⟩
  | succ k' =>
    have hc2_hi : c₂ ≠ t ⟨k' + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (ht_inj h); simp at this
    have hc2_lo : c₂ ≠ t ⟨k', by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (ht_inj h); simp at this; omega
    have hhi_lo_ne : t ⟨k' + 1, by omega⟩ ≠ t ⟨k', by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (ht_inj h); simp at this
    have hhi_lo : B₃ (t ⟨k' + 1, by omega⟩) (t ⟨k', by omega⟩) = 1 := by
      have hsym : B₃ (t ⟨k' + 1, by omega⟩) (t ⟨k', by omega⟩) =
          -B₃ (t ⟨k', by omega⟩) (t ⟨k' + 1, by omega⟩) := skew_symm_obst hSk₃ _ _
      rw [hsym, hB₃_def]
      have hd := hw₃_dir ⟨k', by omega⟩
      simp [ε] at hd
      simpa using congrArg Neg.neg hd
    obtain ⟨w, htree⟩ := four_cycle_two_leaves_succ hSkew hSk₃ h1b₃ hConn₃ hG3 hcard₃
      c₀ c₁ c₃ l₀ l₁ t ht_inj hc₀ hc₁ hc₃ hl₀ hl₁
      (hinj6_of ![t ⟨k' + 1, by omega⟩, t ⟨k', by omega⟩] (fun i ↦ by
        fin_cases i
        · exact ⟨(hne_t _).1, (hne_t _).2.1, hc2_hi, (hne_t _).2.2.1,
            (hne_t _).2.2.2.1, (hne_t _).2.2.2.2⟩
        · exact ⟨(hne_t _).1, (hne_t _).2.1, hc2_lo, (hne_t _).2.2.1,
            (hne_t _).2.2.2.1, (hne_t _).2.2.2.2⟩)
        (fin_cons_inj_obst (fun i ↦ by fin_cases i; exact hhi_lo_ne)
          (Function.injective_of_subsingleton _)))
      hB₃_01 hB₃_12 hB₃_23 hB₃_30 hl0c0 hl1c1 htkc2 hhi_lo hB₃_zero
      hc₀_adj hc₁_adj hc₂_adj hl₀_adj hl₁_adj ht_adj
    exact ⟨w_pre ++ w, by rwa [matMutWord_append]⟩

private lemma C6_leaf_core_diff :
    let E7 : List (Fin 7 × Fin 7) :=
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6)]
    let M7 : Matrix (Fin 7) (Fin 7) ℤ := mkFinMat E7
    nonzeroUpperCard M7 = 7 ∧
      nonzeroUpperCard (mutStepsFin M7 [0, 1, 2, 5, 6, 0, 1]) = 6 := by decide

/-- **Move (5) — `6`-Cycle with Opposite Leaf and Arbitrary Tree**: A connected skew-symmetric
mutation-`1`-bounded matrix with `|E| = |K|` containing a directed `6`-cycle
`c₀ -> c₁ -> c₂ -> c₃ -> c₄ -> c₅ -> c₀` with `deg(c₁) = deg(c₂) = deg(c₄) = deg(c₅) = 2`,
a single leaf `l₀` at `c₀`, and an arbitrary attached tree at `c₃` is mutation-equivalent to
a tree (word `[0, 1, 2, 5, 6, 0, 1]` after orienting `c₀ -> l₀`, leaving `c₃` untouched). -/
theorem exists_tree_of_six_cycle_leaf {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K)
    (c₀ c₁ c₂ c₃ c₄ c₅ l₀ : K)
    (hinj : Function.Injective ![c₀, c₁, c₂, c₃, c₄, c₅, l₀])
    (h01 : B c₀ c₁ = 1) (h12 : B c₁ c₂ = 1) (h23 : B c₂ c₃ = 1)
    (h34 : B c₃ c₄ = 1) (h45 : B c₄ c₅ = 1) (h50 : B c₅ c₀ = 1)
    (hc₀_adj : ∀ x : K, B c₀ x ≠ 0 ↔ x = c₁ ∨ x = c₅ ∨ x = l₀)
    (hc₁_adj : ∀ x : K, B c₁ x ≠ 0 ↔ x = c₀ ∨ x = c₂)
    (hc₂_adj : ∀ x : K, B c₂ x ≠ 0 ↔ x = c₁ ∨ x = c₃)
    (hc₄_adj : ∀ x : K, B c₄ x ≠ 0 ↔ x = c₃ ∨ x = c₅)
    (hc₅_adj : ∀ x : K, B c₅ x ≠ 0 ↔ x = c₄ ∨ x = c₀)
    (hl₀_adj : ∀ x : K, B l₀ x ≠ 0 ↔ x = c₀) :
    ∃ word : List K, (TauCeti.diagramGraph (matMutWord B word)).IsTree := by
  let emb : Fin 7 ↪ K := ⟨![c₀, c₁, c₂, c₃, c₄, c₅, l₀], hinj⟩
  have h60 : l₀ ≠ c₀ := emb.injective.ne (show (6 : Fin 7) ≠ 0 by decide)
  obtain ⟨w₁, hw₁_dir, hw₁_other, hG1⟩ :=
    exists_orient_leaf hSkew (h1b []) l₀ c₀ h60 hl₀_adj (-1) (Or.inr rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁
  have hConn₁ := diagramGraph_matMutWord_connected hSkew hConn w₁
  have hcard₁ : (TauCeti.diagramGraph B₁).edgeFinset.card = Fintype.card K :=
    (edgeCard_congr_obst hG1).trans hcard
  have hB₁_06 : B₁ c₀ l₀ = 1 := by
    change matMutWord B w₁ c₀ l₀ = 1
    rw [skew_symm_obst hSk₁ l₀ c₀, hw₁_dir]; rfl
  have hclosed : ∀ m ∈ ([0, 1, 2, 5, 6, 0, 1] : List (Fin 7)),
      ∀ x ∉ Set.range emb, B₁ (emb m) x = 0 := by
    intro m hm x hx; by_contra hne'
    have hadj : B (emb m) x ≠ 0 := (diagramGraph_adj_iff_ne_zero hSkew).mp
      (hG1 ▸ (diagramGraph_adj_iff_ne_zero hSk₁).mpr hne')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hc₀_adj x).mp hadj with rfl | rfl | rfl
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨5, rfl⟩
      · exact hx ⟨6, rfl⟩
    · rcases (hc₁_adj x).mp hadj with rfl | rfl
      · exact hx ⟨0, rfl⟩
      · exact hx ⟨2, rfl⟩
    · rcases (hc₂_adj x).mp hadj with rfl | rfl
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨3, rfl⟩
    · rcases (hc₅_adj x).mp hadj with rfl | rfl
      · exact hx ⟨4, rfl⟩
      · exact hx ⟨0, rfl⟩
    · rcases (hl₀_adj x).mp hadj with rfl; exact hx ⟨0, rfl⟩
    · rcases (hc₀_adj x).mp hadj with rfl | rfl | rfl
      · exact hx ⟨1, rfl⟩
      · exact hx ⟨5, rfl⟩
      · exact hx ⟨6, rfl⟩
    · rcases (hc₁_adj x).mp hadj with rfl | rfl
      · exact hx ⟨0, rfl⟩
      · exact hx ⟨2, rfl⟩
  let E7 : List (Fin 7 × Fin 7) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6)]
  let M7 : Matrix (Fin 7) (Fin 7) ℤ := mkFinMat E7
  have hB₁_eq : ∀ i j : Fin 7, ¬((i = 6 ∧ j = 0) ∨ (i = 0 ∧ j = 6)) →
      B₁ (emb i) (emb j) = B (emb i) (emb j) := fun i j hij ↦
    hw₁_other _ _ fun h ↦ by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (Or.inl ⟨emb.injective h1, emb.injective h2⟩)
      · exact hij (Or.inr ⟨emb.injective h1, emb.injective h2⟩)
  have hzero7 : ∀ (i j : Fin 7), (i, j) ∉ E7 → (j, i) ∉ E7 → B (emb i) (emb j) = 0 := by
    have hne_i : ∀ (i j : Fin 7), i ≠ 3 → (i, j) ∉ E7 → (j, i) ∉ E7 →
        B (emb i) (emb j) = 0 := by
      intro i j hi3 hij hji; by_contra hne
      fin_cases i
      · rcases (hc₀_adj _).mp hne with h | h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hij (by decide)
        · have hj : j = 5 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 6 := emb.injective h; subst hj; exact hij (by decide)
      · rcases (hc₁_adj _).mp hne with h | h
        · have hj : j = 0 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 2 := emb.injective h; subst hj; exact hij (by decide)
      · rcases (hc₂_adj _).mp hne with h | h
        · have hj : j = 1 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 3 := emb.injective h; subst hj; exact hij (by decide)
      · exact absurd rfl hi3
      · rcases (hc₄_adj _).mp hne with h | h
        · have hj : j = 3 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 5 := emb.injective h; subst hj; exact hij (by decide)
      · rcases (hc₅_adj _).mp hne with h | h
        · have hj : j = 4 := emb.injective h; subst hj; exact hji (by decide)
        · have hj : j = 0 := emb.injective h; subst hj; exact hij (by decide)
      · have hj : j = 0 := emb.injective ((hl₀_adj _).mp hne)
        subst hj; exact hji (by decide)
    intro i j hij hji
    by_cases hi : i ≠ 3
    · exact hne_i i j hi hij hji
    · by_cases hj : j ≠ 3
      · rw [skew_symm_obst hSkew]; exact neg_eq_zero.mpr (hne_i j i hj hji hij)
      · push Not at hi hj; subst hi; subst hj; exact skew_diag_obst hSkew _
  have hC : B₁.submatrix emb emb = M7 :=
    submatrix_eq_mkFinMat_of_arrows emb hSk₁ E7
      (by rintro ⟨i, j⟩ hp; simp only [E7, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h <;> cases h
          · exact (hB₁_eq 0 1 (by decide)).trans h01
          · exact (hB₁_eq 1 2 (by decide)).trans h12
          · exact (hB₁_eq 2 3 (by decide)).trans h23
          · exact (hB₁_eq 3 4 (by decide)).trans h34
          · exact (hB₁_eq 4 5 (by decide)).trans h45
          · exact (hB₁_eq 5 0 (by decide)).trans h50
          · exact hB₁_06)
      (fun i j hij hji ↦ (hB₁_eq i j (by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hji (by decide)
        · exact hij (by decide))).trans (hzero7 i j hij hji))
  have hEC := edgeCard_matMutWord_core_upper emb hSk₁ [0, 1, 2, 5, 6, 0, 1] hclosed
  rw [hC] at hEC
  have hdiff := C6_leaf_core_diff
  refine ⟨w₁ ++ ([0, 1, 2, 5, 6, 0, 1] : List (Fin 7)).map emb, ?_⟩
  rw [matMutWord_append]
  exact isTree_of_connected_and_edgeCard
    (diagramGraph_matMutWord_connected hSk₁ hConn₁ _)
    (by rw [hdiff.1, hdiff.2, hcard₁] at hEC; omega)

private lemma E5_fan_witness :
    let E5 : List (Fin 5 × Fin 5) :=
      [(0, 1), (1, 2), (2, 0), (1, 3), (3, 0), (1, 4), (4, 0)]
    mutStepsFin (mkFinMat E5) [2, 3, 4] 0 1 = -2 := by decide

/-- **Obstruction (`5`-vertex 3-triangle fan)**: A `5`-vertex skew-symmetric matrix with three
directed triangles sharing the edge `0 -> 1` (`1 -> 2 -> 0`, `1 -> 3 -> 0`, `1 -> 4 -> 0`) is
not mutation-`1`-bounded (witness word `[2, 3, 4]`). -/
theorem not_isMutationOneBounded_E5_fan
    {B : Matrix (Fin 5) (Fin 5) ℤ} (hSkew : Bᵀ = -B)
    (harr : B 0 1 = 1 ∧ B 1 2 = 1 ∧ B 2 0 = 1 ∧
      B 1 3 = 1 ∧ B 3 0 = 1 ∧ B 1 4 = 1 ∧ B 4 0 = 1)
    (hzero : B 2 3 = 0 ∧ B 2 4 = 0 ∧ B 3 4 = 0) :
    ¬ IsMutationOneBounded B := by
  intro h1b
  let E5 : List (Fin 5 × Fin 5) :=
    [(0, 1), (1, 2), (2, 0), (1, 3), (3, 0), (1, 4), (4, 0)]
  have hBeq : B = mkFinMat E5 := by
    have hsub := submatrix_eq_mkFinMat_of_arrows (Function.Embedding.refl (Fin 5)) hSkew E5
      (by rintro ⟨i, j⟩ hp; simp only [E5, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h <;> cases h
          · exact harr.1
          · exact harr.2.1
          · exact harr.2.2.1
          · exact harr.2.2.2.1
          · exact harr.2.2.2.2.1
          · exact harr.2.2.2.2.2.1
          · exact harr.2.2.2.2.2.2)
      (by intro i j hij hji
          fin_cases i <;> fin_cases j <;>
            first
            | exact absurd (by decide) hij
            | exact absurd (by decide) hji
            | exact skew_diag_obst hSkew _
            | exact hzero.1
            | exact hzero.2.1
            | exact hzero.2.2
            | (rw [skew_symm_obst hSkew]; simp [hzero.1, hzero.2.1, hzero.2.2]))
    ext i j; exact congrFun (congrFun hsub i) j
  have habs := h1b [2, 3, 4] 0 1
  rw [matMutWord_eq_mutStepsFin, hBeq, E5_fan_witness] at habs
  norm_num at habs

private lemma C5_adj_leaves_witness :
    let E7 : List (Fin 7 × Fin 7) :=
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6)]
    mutStepsFin (mkFinMat E7) [1, 0, 2, 5, 6] 0 4 = -2 := by decide

/-- **Obstruction (`5`-cycle with two adjacent leaves)**: A `7`-vertex skew-symmetric matrix
whose diagram is a cyclically oriented `5`-cycle `0 -> 1 -> 2 -> 3 -> 4 -> 0` with leaves `5`
at `0` and `6` at `1` is not mutation-`1`-bounded. -/
theorem not_isMutationOneBounded_C5_adj_leaves
    {B : Matrix (Fin 7) (Fin 7) ℤ} (hSkew : Bᵀ = -B)
    (hcyc : B 0 1 = 1 ∧ B 1 2 = 1 ∧ B 2 3 = 1 ∧ B 3 4 = 1 ∧ B 4 0 = 1)
    (hG : ∀ i j : Fin 7, B i j ≠ 0 ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6)] :
        List (Fin 7 × Fin 7)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6)] :
        List (Fin 7 × Fin 7))) :
    ¬ IsMutationOneBounded B := by
  intro h1b
  let E7 : List (Fin 7 × Fin 7) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6)]
  let M7 : Matrix (Fin 7) (Fin 7) ℤ := mkFinMat E7
  have hadj_iff : ∀ a b : Fin 7, B a b ≠ 0 ↔ M7 a b ≠ 0 := fun a b ↦ by
    rw [hG]; fin_cases a <;> fin_cases b <;> decide
  obtain ⟨w₁, hw₁_dir, hw₁_other, hG1⟩ := exists_orient_leaf hSkew (h1b []) 5 0 (by decide)
    (fun x ↦ by rw [hadj_iff]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁
  have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hadj₁ : ∀ a b : Fin 7, B₁ a b ≠ 0 ↔ M7 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hG1, diagramGraph_adj_iff_ne_zero hSkew]
    exact hadj_iff a b
  obtain ⟨w₂, hw₂_dir, hw₂_other, hG2⟩ := exists_orient_leaf hSk₁ (h1b₁ []) 6 1 (by decide)
    (fun x ↦ by rw [hadj₁]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₂ := matMutWord B₁ w₂
  have hSk₂ := matMutWord_skew hSk₁ w₂
  have h1b₂ := isMutationOneBounded_matMutWord h1b₁ w₂
  have hadj₂ : ∀ a b : Fin 7, B₂ a b ≠ 0 ↔ M7 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₂, hG2, diagramGraph_adj_iff_ne_zero hSk₁]
    exact hadj₁ a b
  have hB₂_eq : B₂ = M7 := by
    have hsub := submatrix_eq_mkFinMat_of_arrows (Function.Embedding.refl (Fin 7)) hSk₂ E7
      (by rintro ⟨i, j⟩ hp; simp only [E7, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h <;> cases h <;>
            simp only [Function.Embedding.refl_apply]
          · exact (hw₂_other 0 1 (by decide)).trans ((hw₁_other 0 1 (by decide)).trans hcyc.1)
          · exact (hw₂_other 1 2 (by decide)).trans ((hw₁_other 1 2 (by decide)).trans hcyc.2.1)
          · exact (hw₂_other 2 3 (by decide)).trans ((hw₁_other 2 3 (by decide)).trans hcyc.2.2.1)
          · exact (hw₂_other 3 4 (by decide)).trans
              ((hw₁_other 3 4 (by decide)).trans hcyc.2.2.2.1)
          · exact (hw₂_other 4 0 (by decide)).trans
              ((hw₁_other 4 0 (by decide)).trans hcyc.2.2.2.2)
          · rw [hw₂_other 0 5 (by decide), skew_symm_obst hSk₁ 5 0, hw₁_dir]; rfl
          · rw [skew_symm_obst hSk₂ 6 1, hw₂_dir]; rfl)
      (fun i j hij hji ↦ by
        by_contra hne
        have hM : M7 i j ≠ 0 := (hadj₂ i j).mp hne
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd (by decide) hij
          | exact absurd (by decide) hji
          | exact hM (by decide))
    ext i j; exact congrFun (congrFun hsub i) j
  have habs : |matMutWord B₂ [1, 0, 2, 5, 6] 0 4| ≤ 1 := h1b₂ [1, 0, 2, 5, 6] 0 4
  rw [matMutWord_eq_mutStepsFin, hB₂_eq, C5_adj_leaves_witness] at habs
  norm_num at habs

private lemma C6_adj_leaves_witness :
    let E8 : List (Fin 8 × Fin 8) :=
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (1, 7)]
    mutStepsFin (mkFinMat E8) [1, 0, 2, 6, 7] 0 5 = -2 := by decide

/-- **Obstruction (`6`-cycle with two adjacent leaves)**: An `8`-vertex skew-symmetric matrix
whose diagram is a cyclically oriented `6`-cycle `0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 0` with leaves
`6` at `0` and `7` at `1` is not mutation-`1`-bounded. -/
theorem not_isMutationOneBounded_C6_adj_leaves
    {B : Matrix (Fin 8) (Fin 8) ℤ} (hSkew : Bᵀ = -B)
    (hcyc : B 0 1 = 1 ∧ B 1 2 = 1 ∧ B 2 3 = 1 ∧ B 3 4 = 1 ∧ B 4 5 = 1 ∧ B 5 0 = 1)
    (hG : ∀ i j : Fin 8, B i j ≠ 0 ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (1, 7)] :
        List (Fin 8 × Fin 8)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (1, 7)] :
        List (Fin 8 × Fin 8))) :
    ¬ IsMutationOneBounded B := by
  intro h1b
  let E8 : List (Fin 8 × Fin 8) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (1, 7)]
  let M8 : Matrix (Fin 8) (Fin 8) ℤ := mkFinMat E8
  have hadj_iff : ∀ a b : Fin 8, B a b ≠ 0 ↔ M8 a b ≠ 0 := fun a b ↦ by
    rw [hG]; fin_cases a <;> fin_cases b <;> decide
  obtain ⟨w₁, hw₁_dir, hw₁_other, hG1⟩ := exists_orient_leaf hSkew (h1b []) 6 0 (by decide)
    (fun x ↦ by rw [hadj_iff]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁
  have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hadj₁ : ∀ a b : Fin 8, B₁ a b ≠ 0 ↔ M8 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hG1, diagramGraph_adj_iff_ne_zero hSkew]
    exact hadj_iff a b
  obtain ⟨w₂, hw₂_dir, hw₂_other, hG2⟩ := exists_orient_leaf hSk₁ (h1b₁ []) 7 1 (by decide)
    (fun x ↦ by rw [hadj₁]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₂ := matMutWord B₁ w₂
  have hSk₂ := matMutWord_skew hSk₁ w₂
  have h1b₂ := isMutationOneBounded_matMutWord h1b₁ w₂
  have hadj₂ : ∀ a b : Fin 8, B₂ a b ≠ 0 ↔ M8 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₂, hG2, diagramGraph_adj_iff_ne_zero hSk₁]
    exact hadj₁ a b
  have hB₂_eq : B₂ = M8 := by
    have hsub := submatrix_eq_mkFinMat_of_arrows (Function.Embedding.refl (Fin 8)) hSk₂ E8
      (by rintro ⟨i, j⟩ hp; simp only [E8, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h | h <;> cases h <;>
            simp only [Function.Embedding.refl_apply]
          · exact (hw₂_other 0 1 (by decide)).trans ((hw₁_other 0 1 (by decide)).trans hcyc.1)
          · exact (hw₂_other 1 2 (by decide)).trans ((hw₁_other 1 2 (by decide)).trans hcyc.2.1)
          · exact (hw₂_other 2 3 (by decide)).trans ((hw₁_other 2 3 (by decide)).trans hcyc.2.2.1)
          · exact (hw₂_other 3 4 (by decide)).trans
              ((hw₁_other 3 4 (by decide)).trans hcyc.2.2.2.1)
          · exact (hw₂_other 4 5 (by decide)).trans
              ((hw₁_other 4 5 (by decide)).trans hcyc.2.2.2.2.1)
          · exact (hw₂_other 5 0 (by decide)).trans
              ((hw₁_other 5 0 (by decide)).trans hcyc.2.2.2.2.2)
          · rw [hw₂_other 0 6 (by decide), skew_symm_obst hSk₁ 6 0, hw₁_dir]; rfl
          · rw [skew_symm_obst hSk₂ 7 1, hw₂_dir]; rfl)
      (fun i j hij hji ↦ by
        by_contra hne
        have hM : M8 i j ≠ 0 := (hadj₂ i j).mp hne
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd (by decide) hij
          | exact absurd (by decide) hji
          | exact hM (by decide))
    ext i j; exact congrFun (congrFun hsub i) j
  have habs : |matMutWord B₂ [1, 0, 2, 6, 7] 0 5| ≤ 1 := h1b₂ [1, 0, 2, 6, 7] 0 5
  rw [matMutWord_eq_mutStepsFin, hB₂_eq, C6_adj_leaves_witness] at habs
  norm_num at habs

private lemma C7_leaves_0_3_witness :
    let E9 : List (Fin 9 × Fin 9) :=
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 7), (3, 8)]
    mutStepsFin (mkFinMat E9) [1, 2, 3, 0, 4, 7, 8] 0 6 = -2 := by decide

/-- **Obstruction (`7`-cycle with leaves at distance `3`)**: A `9`-vertex skew-symmetric matrix
whose diagram is a cyclically oriented `7`-cycle `0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 -> 0` with
leaves `7` at `0` and `8` at `3` is not mutation-`1`-bounded. -/
theorem not_isMutationOneBounded_C7_leaves_0_3
    {B : Matrix (Fin 9) (Fin 9) ℤ} (hSkew : Bᵀ = -B)
    (hcyc : B 0 1 = 1 ∧ B 1 2 = 1 ∧ B 2 3 = 1 ∧ B 3 4 = 1 ∧
      B 4 5 = 1 ∧ B 5 6 = 1 ∧ B 6 0 = 1)
    (hG : ∀ i j : Fin 9, B i j ≠ 0 ↔
      (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 7), (3, 8)] :
        List (Fin 9 × Fin 9)) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 7), (3, 8)] :
        List (Fin 9 × Fin 9))) :
    ¬ IsMutationOneBounded B := by
  intro h1b
  let E9 : List (Fin 9 × Fin 9) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 7), (3, 8)]
  let M9 : Matrix (Fin 9) (Fin 9) ℤ := mkFinMat E9
  have hadj_iff : ∀ a b : Fin 9, B a b ≠ 0 ↔ M9 a b ≠ 0 := fun a b ↦ by
    rw [hG]; fin_cases a <;> fin_cases b <;> decide
  obtain ⟨w₁, hw₁_dir, hw₁_other, hG1⟩ := exists_orient_leaf hSkew (h1b []) 7 0 (by decide)
    (fun x ↦ by rw [hadj_iff]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₁ := matMutWord B w₁
  have hSk₁ := matMutWord_skew hSkew w₁
  have h1b₁ := isMutationOneBounded_matMutWord h1b w₁
  have hadj₁ : ∀ a b : Fin 9, B₁ a b ≠ 0 ↔ M9 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₁, hG1, diagramGraph_adj_iff_ne_zero hSkew]
    exact hadj_iff a b
  obtain ⟨w₂, hw₂_dir, hw₂_other, hG2⟩ := exists_orient_leaf hSk₁ (h1b₁ []) 8 3 (by decide)
    (fun x ↦ by rw [hadj₁]; fin_cases x <;> decide) (-1) (Or.inr rfl)
  let B₂ := matMutWord B₁ w₂
  have hSk₂ := matMutWord_skew hSk₁ w₂
  have h1b₂ := isMutationOneBounded_matMutWord h1b₁ w₂
  have hadj₂ : ∀ a b : Fin 9, B₂ a b ≠ 0 ↔ M9 a b ≠ 0 := fun a b ↦ by
    rw [← diagramGraph_adj_iff_ne_zero hSk₂, hG2, diagramGraph_adj_iff_ne_zero hSk₁]
    exact hadj₁ a b
  have hB₂_eq : B₂ = M9 := by
    have hsub := submatrix_eq_mkFinMat_of_arrows (Function.Embedding.refl (Fin 9)) hSk₂ E9
      (by rintro ⟨i, j⟩ hp; simp only [E9, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h | h | h | h | h | h | h | h <;> cases h <;>
            simp only [Function.Embedding.refl_apply]
          · exact (hw₂_other 0 1 (by decide)).trans ((hw₁_other 0 1 (by decide)).trans hcyc.1)
          · exact (hw₂_other 1 2 (by decide)).trans ((hw₁_other 1 2 (by decide)).trans hcyc.2.1)
          · exact (hw₂_other 2 3 (by decide)).trans ((hw₁_other 2 3 (by decide)).trans hcyc.2.2.1)
          · exact (hw₂_other 3 4 (by decide)).trans
              ((hw₁_other 3 4 (by decide)).trans hcyc.2.2.2.1)
          · exact (hw₂_other 4 5 (by decide)).trans
              ((hw₁_other 4 5 (by decide)).trans hcyc.2.2.2.2.1)
          · exact (hw₂_other 5 6 (by decide)).trans
              ((hw₁_other 5 6 (by decide)).trans hcyc.2.2.2.2.2.1)
          · exact (hw₂_other 6 0 (by decide)).trans
              ((hw₁_other 6 0 (by decide)).trans hcyc.2.2.2.2.2.2)
          · rw [hw₂_other 0 7 (by decide), skew_symm_obst hSk₁ 7 0, hw₁_dir]; rfl
          · rw [skew_symm_obst hSk₂ 8 3, hw₂_dir]; rfl)
      (fun i j hij hji ↦ by
        by_contra hne
        have hM : M9 i j ≠ 0 := (hadj₂ i j).mp hne
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd (by decide) hij
          | exact absurd (by decide) hji
          | exact hM (by decide))
    ext i j; exact congrFun (congrFun hsub i) j
  have habs : |matMutWord B₂ [1, 2, 3, 0, 4, 7, 8] 0 6| ≤ 1 := h1b₂ [1, 2, 3, 0, 4, 7, 8] 0 6
  rw [matMutWord_eq_mutStepsFin, hB₂_eq, C7_leaves_0_3_witness] at habs
  norm_num at habs

end PaperLib.ClusterAlgebra
