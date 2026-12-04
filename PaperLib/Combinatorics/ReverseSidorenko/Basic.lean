/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RegularIndepSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import PaperLib.Combinatorics.MatchingEnumeration.DoubleCover
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric-Matrix Homomorphisms, Zhao's Coloring Conjecture, and Hypothesis Sharpness

This module develops the foundational symmetric-matrix homomorphism carriers, exact complete
bipartite and independent-set evaluations, open bipartite swapping conjecture for proper colorings,
and hypothesis-sharpness counterexamples for reverse Sidorenko theory on canonical `SimpleGraph`
and `Matrix` types:

1. **Symmetric-matrix edge weights, homomorphism counts, and exact evaluations
   (`\label{def:rs_matrix_hom}`, `\label{prop:rs_matrix_hom_identities}`)**:
   - Orientation-free edge weights `SimpleGraph.symmMatrixEdgeWeight`, homomorphism weights
     `SimpleGraph.matrixHomWeight`, and partition functions `SimpleGraph.matrixHomCount` defined on
     arbitrary finite vertex types without decidability typeclasses in their signatures.
   - Nonnegativity, edgeless/empty evaluations, source-isomorphism and target-bijection invariance,
     disjoint-union multiplicativity, the closed-form degree-moment identity
     `SimpleGraph.matrixHomCount_completeBipartiteGraph` for `completeBipartiteGraph U₁ U₂`, and
     specializations to simple-graph homomorphisms (`matrixHomCount_adjMatrix_eq_natCard_hom`),
     proper `q`-colorings (`matrixHomCount_top_adjMatrix_eq_natCard_coloring`), and independent-set
     counts `SimpleGraph.indepSets.card` via `SimpleGraph.indepWeightMatrix`
     (`matrixHomCount_indepWeightMatrix_eq_card_indepSets`,
     `card_indepSets_completeBipartiteGraph`).
2. **Zhao's open bipartite swapping conjecture for proper colorings
   (`\label{conj:rs_zhao_coloring}`)**:
   - Canonical statement of Zhao's (2011) bipartite swapping conjecture for proper `q`-colorings
     (`SimpleGraph.ZhaoColoringSwapConjecture`) and its universe-polymorphic equivalence
     `SimpleGraph.zhaoColoringSwapConjecture_iff_forall_finite`.
3. **Hypothesis-sharpness counterexamples (under standard Lean axioms)
   (`\label{prop:rs_sharpness}`)**:
   - Necessity of triangle-freeness when self-loops are permitted: `K₃` into `I₂`
     (`SimpleGraph.lt_matrixHomCount_pow_top_fin3_one`).
   - Necessity of `d`-regularity even on bipartite source graphs and loopless complete targets:
     `K₂ ⊔ K₁` into `K₂` (`SimpleGraph.exists_isBipartite_coloring_card_pow_gt`).

## Main declarations

* `SimpleGraph.symmMatrixEdgeWeight`, `SimpleGraph.matrixHomWeight`, `SimpleGraph.matrixHomCount`,
  `SimpleGraph.indepWeightMatrix`
* `SimpleGraph.matrixHomCount_congr`, `SimpleGraph.matrixHomCount_sum`,
  `SimpleGraph.matrixHomCount_completeBipartiteGraph`,
  `SimpleGraph.matrixHomCount_adjMatrix_eq_natCard_hom`,
  `SimpleGraph.matrixHomCount_top_adjMatrix_eq_natCard_coloring`,
  `SimpleGraph.natCard_isIndepSet_eq_card_indepSets`,
  `SimpleGraph.matrixHomCount_indepWeightMatrix_eq_card_indepSets`,
  `SimpleGraph.card_indepSets_completeBipartiteGraph`
* `SimpleGraph.ZhaoColoringSwapConjecture`,
  `SimpleGraph.Iso.coloringEquiv`,
  `SimpleGraph.zhaoColoringSwapConjecture_iff_forall_finite`
* `SimpleGraph.lt_matrixHomCount_pow_top_fin3_one`,
  `SimpleGraph.exists_isBipartite_coloring_card_pow_gt`
-/

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Symmetric-Matrix Edge Weights, Homomorphism Counts, and Exact Evaluations -/

@[expose] public section MatrixHom

variable {U U₁ U₂ V V₁ V₂ : Type*}

/-- Symmetrized matrix edge weight `(W x y + W y x) / 2` on unordered pairs `Sym2 V`. When `W` is
symmetric (`W.IsSymm`), `symmMatrixEdgeWeight W s(x, y) = W x y`. -/
noncomputable def symmMatrixEdgeWeight (W : Matrix V V ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ (W x y + W y x) / 2, fun x y ↦ by ring⟩

/-- Evaluation of `SimpleGraph.symmMatrixEdgeWeight` on an unordered pair `s(x, y)`. -/
@[simp]
lemma symmMatrixEdgeWeight_mk (W : Matrix V V ℝ) (x y : V) :
    symmMatrixEdgeWeight W s(x, y) = (W x y + W y x) / 2 := rfl

/-- For a symmetric matrix `W`, `symmMatrixEdgeWeight W s(x, y)` equals `W x y`. -/
lemma symmMatrixEdgeWeight_of_isSymm {W : Matrix V V ℝ} (hW : W.IsSymm) (x y : V) :
    symmMatrixEdgeWeight W s(x, y) = W x y := by
  rw [symmMatrixEdgeWeight_mk, hW.apply y x]
  ring

/-- If `W` has nonnegative entries, then `symmMatrixEdgeWeight W` is nonnegative on `Sym2 V`. -/
lemma symmMatrixEdgeWeight_nonneg {W : Matrix V V ℝ} (hW : ∀ x y, 0 ≤ W x y) (e : Sym2 V) :
    0 ≤ symmMatrixEdgeWeight W e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [symmMatrixEdgeWeight_mk]
    linarith [hW x y, hW y x]

/-- Multiplicative edge weight `∏_{e ∈ E(H)} w_W(φ(e))` of a map `φ : U → V` with respect to a
finite simple graph `H` on `U` and a target matrix `W : Matrix V V ℝ`. -/
noncomputable def matrixHomWeight [Fintype U] (H : SimpleGraph U) (W : Matrix V V ℝ)
    (φ : U → V) : ℝ := by
  classical exact ∏ e ∈ H.edgeFinset, symmMatrixEdgeWeight W (e.map φ)

/-- Definitional unfolding of `SimpleGraph.matrixHomWeight`. -/
lemma matrixHomWeight_def [Fintype U] (H : SimpleGraph U) (W : Matrix V V ℝ) (φ : U → V) :
    H.matrixHomWeight W φ = by
      classical exact ∏ e ∈ H.edgeFinset, symmMatrixEdgeWeight W (e.map φ) := rfl

/-- Under decidable adjacency, `H.matrixHomWeight W φ` equals the product over `H.edgeFinset`. -/
lemma matrixHomWeight_eq_prod_edgeFinset [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (W : Matrix V V ℝ) (φ : U → V) :
    H.matrixHomWeight W φ = ∏ e ∈ H.edgeFinset, symmMatrixEdgeWeight W (e.map φ) := by
  rw [matrixHomWeight_def]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [mem_edgeFinset]

private lemma matrixHomWeight_eq_prod_edgeSet [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (W : Matrix V V ℝ) (φ : U → V) :
    H.matrixHomWeight W φ = ∏ e : H.edgeSet, symmMatrixEdgeWeight W (e.1.map φ) := by
  rw [matrixHomWeight_eq_prod_edgeFinset]
  exact Finset.prod_subtype H.edgeFinset (fun _ ↦ H.mem_edgeFinset)
    (fun e ↦ symmMatrixEdgeWeight W (e.map φ))

/-- If `W` has nonnegative entries, every homomorphism weight `H.matrixHomWeight W φ` is
nonnegative. -/
lemma matrixHomWeight_nonneg [Fintype U] (H : SimpleGraph U) {W : Matrix V V ℝ}
    (hW : ∀ x y, 0 ≤ W x y) (φ : U → V) : 0 ≤ H.matrixHomWeight W φ := by
  classical
  rw [matrixHomWeight_eq_prod_edgeFinset]
  exact Finset.prod_nonneg fun e _ ↦ symmMatrixEdgeWeight_nonneg hW (e.map φ)

/-- On an edgeless graph `⊥`, every vertex map has weight `1`. -/
@[simp]
lemma matrixHomWeight_bot [Fintype U] (W : Matrix V V ℝ) (φ : U → V) :
    (⊥ : SimpleGraph U).matrixHomWeight W φ = 1 := by
  classical
  rw [matrixHomWeight_eq_prod_edgeFinset]
  exact Finset.prod_eq_one fun e he ↦ False.elim (by simp [mem_edgeFinset] at he)

/-- On an empty vertex type `U`, every map `U → V` has weight `1`. -/
@[simp]
lemma matrixHomWeight_of_isEmpty [Fintype U] [IsEmpty U] (H : SimpleGraph U) (W : Matrix V V ℝ)
    (φ : U → V) : H.matrixHomWeight W φ = 1 := by
  classical
  rw [matrixHomWeight_eq_prod_edgeFinset]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u _ => exact isEmptyElim u

/-- Weighted homomorphism count (partition function) `hom(H, W) = ∑_{φ : U → V} wt(H, W, φ)`. -/
noncomputable def matrixHomCount [Fintype U] [Fintype V] (H : SimpleGraph U)
    (W : Matrix V V ℝ) : ℝ := by
  classical exact ∑ φ : U → V, H.matrixHomWeight W φ

/-- Definitional unfolding of `SimpleGraph.matrixHomCount`. -/
lemma matrixHomCount_def [Fintype U] [Fintype V] (H : SimpleGraph U) (W : Matrix V V ℝ) :
    H.matrixHomCount W = by classical exact ∑ φ : U → V, H.matrixHomWeight W φ := rfl

/-- When `[DecidableEq U]` is available, `H.matrixHomCount W` unfolds to the `Finset.univ` sum over
`U → V`. -/
lemma matrixHomCount_eq_sum [Fintype U] [DecidableEq U] [Fintype V] (H : SimpleGraph U)
    (W : Matrix V V ℝ) :
    H.matrixHomCount W = ∑ φ : U → V, H.matrixHomWeight W φ := by
  rw [matrixHomCount_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext φ
  simp [@Finset.mem_univ (U → V) _]

/-- If `W` has nonnegative entries, `H.matrixHomCount W` is nonnegative. -/
lemma matrixHomCount_nonneg [Fintype U] [Fintype V] (H : SimpleGraph U) {W : Matrix V V ℝ}
    (hW : ∀ x y, 0 ≤ W x y) : 0 ≤ H.matrixHomCount W := by
  classical
  rw [matrixHomCount_eq_sum]
  exact Finset.sum_nonneg fun φ _ ↦ H.matrixHomWeight_nonneg hW φ

/-- For the edgeless graph `⊥`, `matrixHomCount` equals `|V| ^ |U|`. -/
@[simp]
lemma matrixHomCount_bot [Fintype U] [Fintype V] (W : Matrix V V ℝ) :
    (⊥ : SimpleGraph U).matrixHomCount W = (Fintype.card V : ℝ) ^ Fintype.card U := by
  classical
  simp [matrixHomCount_eq_sum, Fintype.card_pi]

/-- When the source vertex type `U` is empty, `H.matrixHomCount W = 1` (even when `V` is empty). -/
@[simp]
lemma matrixHomCount_of_isEmpty_left [Fintype U] [IsEmpty U] [Fintype V] (H : SimpleGraph U)
    (W : Matrix V V ℝ) : H.matrixHomCount W = 1 := by
  classical
  rw [matrixHomCount_eq_sum, Finset.univ_unique, Finset.sum_singleton, matrixHomWeight_of_isEmpty]

/-- When `U` is nonempty and `V` is empty, `H.matrixHomCount W = 0`. -/
@[simp]
lemma matrixHomCount_of_isEmpty_right [Fintype U] [Nonempty U] [Fintype V] [IsEmpty V]
    (H : SimpleGraph U) (W : Matrix V V ℝ) : H.matrixHomCount W = 0 := by
  classical
  rw [matrixHomCount_eq_sum]
  exact Finset.sum_eq_zero fun φ _ ↦ isEmptyElim (φ (Classical.arbitrary U))

/-- Reindexing `H` by a graph isomorphism and `W` by a target bijection preserves
`matrixHomWeight`. -/
lemma matrixHomWeight_congr [Fintype U₁] [Fintype U₂] {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e₁ : H₁ ≃g H₂) (e₂ : V₁ ≃ V₂) (W : Matrix V₂ V₂ ℝ) (φ : U₁ → V₁) :
    H₁.matrixHomWeight (W.submatrix e₂ e₂) φ = H₂.matrixHomWeight W (e₂ ∘ φ ∘ e₁.symm) := by
  classical
  rw [matrixHomWeight_eq_prod_edgeSet, matrixHomWeight_eq_prod_edgeSet,
    ← Equiv.prod_comp e₁.mapEdgeSet]
  refine Fintype.prod_congr _ _ fun ⟨e, _⟩ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp [Function.comp_apply, e₁.symm_apply_apply]

/-- Reindexing `H` by a graph isomorphism and `W` by a target bijection preserves
`matrixHomCount`. -/
theorem matrixHomCount_congr [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e₁ : H₁ ≃g H₂) (e₂ : V₁ ≃ V₂)
    (W : Matrix V₂ V₂ ℝ) :
    H₁.matrixHomCount (W.submatrix e₂ e₂) = H₂.matrixHomCount W := by
  classical
  rw [matrixHomCount_eq_sum, matrixHomCount_eq_sum]
  let eqv : (U₁ → V₁) ≃ (U₂ → V₂) := Equiv.arrowCongr e₁.toEquiv e₂
  rw [← Equiv.sum_comp eqv]
  exact Fintype.sum_congr _ _ fun φ ↦ matrixHomWeight_congr e₁ e₂ W φ

/-- Homomorphism weights factor multiplicatively across a disjoint sum `H₁ ⊕g H₂`. -/
lemma matrixHomWeight_sum [Fintype U₁] [Fintype U₂] (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂)
    (W : Matrix V V ℝ) (φ : U₁ ⊕ U₂ → V) :
    (H₁ ⊕g H₂).matrixHomWeight W φ =
      H₁.matrixHomWeight W (φ ∘ Sum.inl) * H₂.matrixHomWeight W (φ ∘ Sum.inr) := by
  classical
  rw [matrixHomWeight_eq_prod_edgeSet, matrixHomWeight_eq_prod_edgeSet,
    matrixHomWeight_eq_prod_edgeSet,
    ← Equiv.prod_comp (edgeSetSumEquiv (G := H₁) (H := H₂)).symm, Fintype.prod_sum_type]
  congr 1 <;> refine Fintype.prod_congr _ _ fun ⟨e, _⟩ ↦ ?_ <;>
    (induction e using Sym2.ind with | _ _ _ => rfl)

/-- Homomorphism counts multiply across a disjoint sum `H₁ ⊕g H₂`. -/
theorem matrixHomCount_sum [Fintype U₁] [Fintype U₂] [Fintype V] (H₁ : SimpleGraph U₁)
    (H₂ : SimpleGraph U₂) (W : Matrix V V ℝ) :
    (H₁ ⊕g H₂).matrixHomCount W = H₁.matrixHomCount W * H₂.matrixHomCount W := by
  classical
  rw [matrixHomCount_eq_sum, matrixHomCount_eq_sum, matrixHomCount_eq_sum]
  simp_rw [matrixHomWeight_sum H₁ H₂ W]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow U₁ U₂ V).symm, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  rfl

/-- Exact degree-moment evaluation of `matrixHomCount` on a complete bipartite graph
`_root_.completeBipartiteGraph U₁ U₂` for any symmetric matrix `W`:
`hom(K_{U₁, U₂}, W) = ∑_{f : U₁ → V} (∑_{y : V} ∏_{a : U₁} W (f a) y) ^ |U₂|`. -/
theorem matrixHomCount_completeBipartiteGraph [Fintype U₁] [Fintype U₂] [Fintype V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (_root_.completeBipartiteGraph U₁ U₂).matrixHomCount W =
      by classical exact ∑ f : U₁ → V, (∑ y : V, ∏ a : U₁, W (f a) y) ^ Fintype.card U₂ := by
  classical
  let eEdge : U₁ × U₂ ≃ (_root_.completeBipartiteGraph U₁ U₂).edgeSet :=
    Equiv.ofBijective (fun p ↦ ⟨s(.inl p.1, .inr p.2), by simp⟩)
      ⟨(by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨h1, h2⟩ | ⟨h1, _⟩
        · cases h1; cases h2; rfl
        · cases h1),
       (by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          change (_root_.completeBipartiteGraph U₁ U₂).Adj x y at he
          rcases x with a | b <;> rcases y with a' | b'
          · simp at he
          · exact ⟨(a, b'), rfl⟩
          · exact ⟨(a', b), Subtype.ext Sym2.eq_swap⟩
          · simp at he)⟩
  have hwt : ∀ (f : U₁ → V) (g : U₂ → V),
      (_root_.completeBipartiteGraph U₁ U₂).matrixHomWeight W (Sum.elim f g) =
        ∏ b : U₂, ∏ a : U₁, W (f a) (g b) := fun f g ↦ by
    rw [matrixHomWeight_eq_prod_edgeSet, ← Equiv.prod_comp eEdge, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    change symmMatrixEdgeWeight W s(f a, g b) = W (f a) (g b)
    exact symmMatrixEdgeWeight_of_isSymm hW (f a) (g b)
  rw [matrixHomCount_eq_sum, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow U₁ U₂ V).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hfg : ∀ g : U₂ → V, (Equiv.sumArrowEquivProdArrow U₁ U₂ V).symm (f, g) = Sum.elim f g :=
    fun _ ↦ rfl
  simp_rw [hfg, hwt f]
  rw [(Fintype.prod_sum (fun (_ : U₂) (y : V) ↦ ∏ a : U₁, W (f a) y)).symm, Finset.prod_const,
    Finset.card_univ]

/-- `[DecidableEq U₁]`-specialization of `SimpleGraph.matrixHomCount_completeBipartiteGraph`. -/
lemma matrixHomCount_completeBipartiteGraph_eq_sum [Fintype U₁] [DecidableEq U₁] [Fintype U₂]
    [Fintype V] {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (_root_.completeBipartiteGraph U₁ U₂).matrixHomCount W =
      ∑ f : U₁ → V, (∑ y : V, ∏ a : U₁, W (f a) y) ^ Fintype.card U₂ := by
  rw [matrixHomCount_completeBipartiteGraph hW]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext f
  simp [@Finset.mem_univ (U₁ → V) _]

/-- For any finite simple graphs `H` and `G`, `H.matrixHomCount (G.adjMatrix ℝ)` equals the number
`Nat.card (H →g G)` of simple-graph homomorphisms from `H` to `G`. -/
theorem matrixHomCount_adjMatrix_eq_natCard_hom [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel G.Adj] :
    H.matrixHomCount (G.adjMatrix ℝ) = (Nat.card (H →g G) : ℝ) := by
  classical
  have hwt : ∀ φ : U → V,
      H.matrixHomWeight (G.adjMatrix ℝ) φ =
        if ∀ ⦃u v : U⦄, H.Adj u v → G.Adj (φ u) (φ v) then 1 else 0 := fun φ ↦ by
    rw [matrixHomWeight_eq_prod_edgeFinset]
    split_ifs with h
    · refine Finset.prod_eq_one fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := H.mem_edgeFinset.mp he
        change symmMatrixEdgeWeight (G.adjMatrix ℝ) s(φ u, φ v) = 1
        rw [symmMatrixEdgeWeight_of_isSymm G.isSymm_adjMatrix, adjMatrix_apply]
        simp [h hadj]
    · push Not at h
      rcases h with ⟨u, v, huv, hnot⟩
      have he : s(u, v) ∈ H.edgeFinset := H.mem_edgeFinset.mpr huv
      refine Finset.prod_eq_zero he ?_
      change symmMatrixEdgeWeight (G.adjMatrix ℝ) s(φ u, φ v) = 0
      rw [symmMatrixEdgeWeight_of_isSymm G.isSymm_adjMatrix, adjMatrix_apply]
      simp [hnot]
  rw [matrixHomCount_eq_sum]
  simp_rw [hwt]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let eqv : (H →g G) ≃ {φ : U → V // ∀ ⦃u v : U⦄, H.Adj u v → G.Adj (φ u) (φ v)} :=
    ⟨fun f ↦ ⟨f, fun _ _ h ↦ f.map_rel h⟩, fun f ↦ ⟨f.1, fun h ↦ f.2 h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype (H →g G) := Fintype.ofEquiv _ eqv.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_subtype]

/-- Evaluating `matrixHomCount` on the adjacency matrix of `⊤ : SimpleGraph (Fin q)` gives the
proper `q`-coloring count `Nat.card (H.Coloring (Fin q))`. -/
theorem matrixHomCount_top_adjMatrix_eq_natCard_coloring [Fintype U] (H : SimpleGraph U) (q : ℕ) :
    H.matrixHomCount ((⊤ : SimpleGraph (Fin q)).adjMatrix ℝ) =
      (Nat.card (H.Coloring (Fin q)) : ℝ) :=
  matrixHomCount_adjMatrix_eq_natCard_hom H (⊤ : SimpleGraph (Fin q))

/-- On a finite vertex type `U`, the subtype `{s : Set U // H.IsIndepSet s}` has cardinality equal
to `H.indepSets.card`. -/
theorem natCard_isIndepSet_eq_card_indepSets [Fintype U] (H : SimpleGraph U) :
    Nat.card {s : Set U // H.IsIndepSet s} = H.indepSets.card := by
  classical
  let eqv : {s : Set U // H.IsIndepSet s} ≃ ↥H.indepSets :=
    { toFun := fun s ↦ ⟨s.1.toFinset, mem_indepSets_iff.mpr (by simpa using s.2)⟩
      invFun := fun s ↦ ⟨(s.1 : Set U), mem_indepSets_iff.mp s.2⟩
      left_inv := fun s ↦ by ext u; simp
      right_inv := fun s ↦ by ext u; simp }
  let _ : Fintype {s : Set U // H.IsIndepSet s} := Fintype.ofEquiv _ eqv.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_coe]

/-- Graph isomorphisms preserve `SimpleGraph.indepSets.card`. -/
theorem Iso.card_indepSets_eq [Fintype U₁] [Fintype U₂] {H₁ : SimpleGraph U₁}
    {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) :
    H₁.indepSets.card = H₂.indepSets.card := by
  rw [← natCard_isIndepSet_eq_card_indepSets, ← natCard_isIndepSet_eq_card_indepSets]
  refine Nat.card_congr ⟨fun s ↦ ⟨e '' s.1, ?_⟩, fun t ↦ ⟨e.symm '' t.1, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact s.2 hu hv (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact t.2 hu hv (fun h ↦ hne (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)
  · intro s; ext u; simp
  · intro t; ext u; simp

/-- The symmetric `{0, 1}` matrix on `Bool` classifying independent sets (`false` unlooped,
`true` looped and adjacent to `false`). -/
def indepWeightMatrix : Matrix Bool Bool ℝ :=
  Matrix.of fun a b ↦ if a = true ∨ b = true then 1 else 0

/-- Entrywise evaluation of `SimpleGraph.indepWeightMatrix`. -/
@[simp]
lemma indepWeightMatrix_apply (a b : Bool) :
    indepWeightMatrix a b = if a = true ∨ b = true then 1 else 0 := rfl

/-- `SimpleGraph.indepWeightMatrix` is symmetric. -/
lemma isSymm_indepWeightMatrix : indepWeightMatrix.IsSymm :=
  Matrix.IsSymm.ext fun a b ↦ by simp [indepWeightMatrix_apply, or_comm]

/-- `SimpleGraph.indepWeightMatrix` has nonnegative entries. -/
lemma indepWeightMatrix_nonneg (a b : Bool) : 0 ≤ indepWeightMatrix a b := by
  simp only [indepWeightMatrix_apply]
  split_ifs <;> norm_num

/-- For every finite simple graph `H`, `H.matrixHomCount indepWeightMatrix` equals the independent
set count `(H.indepSets.card : ℝ)`. -/
theorem matrixHomCount_indepWeightMatrix_eq_card_indepSets [Fintype U] (H : SimpleGraph U) :
    H.matrixHomCount indepWeightMatrix = (H.indepSets.card : ℝ) := by
  classical
  have hwt : ∀ φ : U → Bool,
      H.matrixHomWeight indepWeightMatrix φ =
        if H.IsIndepSet {u | φ u = false} then 1 else 0 := fun φ ↦ by
    rw [matrixHomWeight_eq_prod_edgeFinset]
    split_ifs with h
    · refine Finset.prod_eq_one fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := H.mem_edgeFinset.mp he
        have hor : φ u = true ∨ φ v = true := by
          cases hu : φ u <;> cases hv : φ v
          · exact False.elim (h hu hv hadj.ne hadj)
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
        change symmMatrixEdgeWeight indepWeightMatrix s(φ u, φ v) = 1
        rw [symmMatrixEdgeWeight_of_isSymm isSymm_indepWeightMatrix, indepWeightMatrix_apply]
        simp [hor]
    · rw [isIndepSet_iff, Set.Pairwise] at h
      push Not at h
      obtain ⟨u, hu, v, hv, _, hadj⟩ := h
      have he : s(u, v) ∈ H.edgeFinset := H.mem_edgeFinset.mpr hadj
      refine Finset.prod_eq_zero he ?_
      have hu' : φ u = false := hu
      have hv' : φ v = false := hv
      change symmMatrixEdgeWeight indepWeightMatrix s(φ u, φ v) = 0
      rw [symmMatrixEdgeWeight_of_isSymm isSymm_indepWeightMatrix, indepWeightMatrix_apply,
        hu', hv']
      simp
  rw [matrixHomCount_eq_sum]
  simp_rw [hwt]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← natCard_isIndepSet_eq_card_indepSets]
  congr 1
  let eqv : {s : Set U // H.IsIndepSet s} ≃ {φ : U → Bool // H.IsIndepSet {u | φ u = false}} :=
    { toFun := fun s ↦ ⟨fun u ↦ !decide (u ∈ s.1), by
        convert s.2 using 1
        ext u
        simp⟩
      invFun := fun φ ↦ ⟨{u | φ.1 u = false}, φ.2⟩
      left_inv := fun s ↦ by ext u; simp
      right_inv := fun φ ↦ by
        ext u
        cases h : φ.1 u <;> simp [h] }
  let _ : Fintype {s : Set U // H.IsIndepSet s} := Fintype.ofEquiv _ eqv.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_subtype]

/-- Exact independent-set count of `_root_.completeBipartiteGraph (Fin d) (Fin d)`:
`i(K_{d, d}) = 2 ^ (d + 1) - 1`. -/
theorem card_indepSets_completeBipartiteGraph (d : ℕ) :
    (_root_.completeBipartiteGraph (Fin d) (Fin d)).indepSets.card = 2 ^ (d + 1) - 1 := by
  have hreal := matrixHomCount_indepWeightMatrix_eq_card_indepSets
    (_root_.completeBipartiteGraph (Fin d) (Fin d))
  rw [matrixHomCount_completeBipartiteGraph_eq_sum isSymm_indepWeightMatrix,
    Fintype.card_fin] at hreal
  let fTrue : Fin d → Bool := fun _ ↦ true
  have hterm : ∀ f : Fin d → Bool,
      (∑ y : Bool, ∏ a : Fin d, indepWeightMatrix (f a) y) ^ d =
        if f = fTrue then (2 : ℝ) ^ d else 1 := fun f ↦ by
    rw [Fintype.sum_bool]
    have htrue : (∏ a : Fin d, indepWeightMatrix (f a) true) = 1 :=
      Finset.prod_eq_one fun a _ ↦ by simp
    split_ifs with hf
    · subst hf
      have hfalse : (∏ a : Fin d, indepWeightMatrix (fTrue a) false) = 1 :=
        Finset.prod_eq_one fun a _ ↦ by simp [fTrue]
      rw [htrue, hfalse]
      norm_num
    · have hex : ∃ a : Fin d, f a = false := by
        by_contra hnot
        apply hf
        ext a
        cases hfa : f a
        · exact False.elim (hnot ⟨a, hfa⟩)
        · rfl
      rcases hex with ⟨a₀, ha₀⟩
      have hfalse : (∏ a : Fin d, indepWeightMatrix (f a) false) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
      rw [htrue, hfalse, add_zero, one_pow]
  simp_rw [hterm] at hreal
  have hsum : (∑ f : Fin d → Bool, if f = fTrue then (2 : ℝ) ^ d else 1) =
      (2 : ℝ) ^ d + ((2 : ℝ) ^ d - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fTrue)]
    simp only [↓reduceIte]
    congr 1
    have herase :
        (∑ f ∈ Finset.univ.erase fTrue, if f = fTrue then (2 : ℝ) ^ d else 1) =
          ∑ _ ∈ Finset.univ.erase fTrue, (1 : ℝ) :=
      Finset.sum_congr rfl fun f hf ↦ by simp [Finset.ne_of_mem_erase hf]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ fTrue),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hsum] at hreal
  have hge1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hpow : (2 : ℝ) ^ d + ((2 : ℝ) ^ d - 1) = ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    ring
  rw [hpow] at hreal
  exact Nat.cast_injective hreal.symm

end MatrixHom

/-! ### 2. Zhao's Bipartite Swapping Conjecture for Proper Colorings -/

public section ZhaoColoringConjecture

/-- **Zhao's Bipartite Swapping Conjecture for Proper Colorings** (Zhao 2011, *SIAM J. Discrete
Math.* **25**): for every finite simple graph `H` on `Fin n` and every integer `q ≥ 2`,
`c_q(H) ^ 2 ≤ c_q(H × K₂)`. -/
@[expose]
def ZhaoColoringSwapConjecture : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℕ), 2 ≤ q →
    Nat.card (H.Coloring (Fin q)) ^ 2 ≤
      Nat.card (H.bipartiteDoubleCover.Coloring (Fin q))

/-- Definitional unfolding of `SimpleGraph.ZhaoColoringSwapConjecture`. -/
lemma zhaoColoringSwapConjecture_def :
    ZhaoColoringSwapConjecture =
      (∀ (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℕ), 2 ≤ q →
        Nat.card (H.Coloring (Fin q)) ^ 2 ≤
          Nat.card (H.bipartiteDoubleCover.Coloring (Fin q))) := rfl

/-- Logical characterization of `SimpleGraph.ZhaoColoringSwapConjecture`. -/
@[simp]
lemma zhaoColoringSwapConjecture_iff :
    ZhaoColoringSwapConjecture ↔
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℕ), 2 ≤ q →
        Nat.card (H.Coloring (Fin q)) ^ 2 ≤
          Nat.card (H.bipartiteDoubleCover.Coloring (Fin q)) := .rfl

/-- Transport proper colorings across a graph isomorphism `H₁ ≃g H₂`. -/
@[expose]
def Iso.coloringEquiv {U₁ U₂ α : Type*} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (he : H₁ ≃g H₂) : H₁.Coloring α ≃ H₂.Coloring α where
  toFun c := Coloring.mk (c ∘ he.symm) fun hadj ↦ c.valid (he.symm.map_rel_iff.mpr hadj)
  invFun c := Coloring.mk (c ∘ he) fun hadj ↦ c.valid (he.map_rel_iff.mpr hadj)
  left_inv c := by
    ext u
    change c (he.symm (he u)) = c u
    simp
  right_inv c := by
    ext u
    change c (he (he.symm u)) = c u
    simp

/-- Universe-polymorphic equivalence of `SimpleGraph.ZhaoColoringSwapConjecture` across all finite
vertex types `U : Type u`. -/
theorem zhaoColoringSwapConjecture_iff_forall_finite.{u} :
    ZhaoColoringSwapConjecture ↔
      ∀ {U : Type u} [Finite U] (H : SimpleGraph U) (q : ℕ), 2 ≤ q →
        Nat.card (H.Coloring (Fin q)) ^ 2 ≤
          Nat.card (H.bipartiteDoubleCover.Coloring (Fin q)) := by
  constructor
  · intro hZ U _ H q hq
    let _ : Fintype U := Fintype.ofFinite U
    let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
    let H' : SimpleGraph (Fin (Fintype.card U)) := H.comap e.symm
    let isoH : H ≃g H' :=
      { toEquiv := e
        map_rel_iff' := by
          intro u v
          change H.Adj (e.symm (e u)) (e.symm (e v)) ↔ H.Adj u v
          simp }
    rw [Nat.card_congr isoH.coloringEquiv,
      Nat.card_congr isoH.bipartiteDoubleCover.coloringEquiv]
    exact hZ (Fintype.card U) H' q hq
  · intro hZ n H q hq
    let H' : SimpleGraph (ULift.{u} (Fin n)) := H.comap Equiv.ulift
    let isoH : H ≃g H' :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := .rfl }
    rw [Nat.card_congr isoH.coloringEquiv,
      Nat.card_congr isoH.bipartiteDoubleCover.coloringEquiv]
    exact hZ H' q hq

end ZhaoColoringConjecture

/-! ### 3. Hypothesis-Sharpness Counterexamples -/

public section Sharpness

/-- **Sharpness of triangle-freeness when self-loops are permitted**: the `2`-regular graph `K₃`
(`⊤ : SimpleGraph (Fin 3)`) and the nonnegative symmetric identity matrix
`1 : Matrix (Fin 2) (Fin 2) ℝ` strictly violate the reverse Sidorenko bound
(`16 = hom(K₃, I₂)^4 > hom(K_{2, 2}, I₂)^3 = 8`). -/
theorem lt_matrixHomCount_pow_top_fin3_one :
    (_root_.completeBipartiteGraph (Fin 2) (Fin 2)).matrixHomCount (1 : Matrix (Fin 2) (Fin 2) ℝ) ^
        Fintype.card (Fin 3) <
      (⊤ : SimpleGraph (Fin 3)).matrixHomCount (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ (2 * 2) := by
  have h1_symm : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := Matrix.isSymm_one
  have hK22 :
      (_root_.completeBipartiteGraph (Fin 2) (Fin 2)).matrixHomCount
        (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    rw [matrixHomCount_completeBipartiteGraph_eq_sum h1_symm, Fintype.card_fin,
      ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
    norm_num
  have hK3 :
      (⊤ : SimpleGraph (Fin 3)).matrixHomCount (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    rw [matrixHomCount_eq_sum]
    have hwt : ∀ φ : Fin 3 → Fin 2,
        (⊤ : SimpleGraph (Fin 3)).matrixHomWeight (1 : Matrix (Fin 2) (Fin 2) ℝ) φ =
          if φ 0 = φ 1 ∧ φ 1 = φ 2 then 1 else 0 := fun φ ↦ by
      rw [matrixHomWeight_eq_prod_edgeFinset]
      split_ifs with h
      · refine Finset.prod_eq_one fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          have hEq : φ u = φ v := by
            fin_cases u <;> fin_cases v <;> simp_all
          change symmMatrixEdgeWeight (1 : Matrix (Fin 2) (Fin 2) ℝ) s(φ u, φ v) = 1
          rw [symmMatrixEdgeWeight_of_isSymm h1_symm, hEq, Matrix.one_apply_eq]
      · have hne : φ 0 ≠ φ 1 ∨ φ 1 ≠ φ 2 := by tauto
        rcases hne with h01 | h12
        · have he01 : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by decide
          refine Finset.prod_eq_zero he01 ?_
          change symmMatrixEdgeWeight (1 : Matrix (Fin 2) (Fin 2) ℝ) s(φ 0, φ 1) = 0
          rw [symmMatrixEdgeWeight_of_isSymm h1_symm, Matrix.one_apply_ne h01]
        · have he12 : s((1 : Fin 3), 2) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by decide
          refine Finset.prod_eq_zero he12 ?_
          change symmMatrixEdgeWeight (1 : Matrix (Fin 2) (Fin 2) ℝ) s(φ 1, φ 2) = 0
          rw [symmMatrixEdgeWeight_of_isSymm h1_symm, Matrix.one_apply_ne h12]
    simp_rw [hwt]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard :
        (Finset.univ.filter fun φ : Fin 3 → Fin 2 ↦ φ 0 = φ 1 ∧ φ 1 = φ 2).card = 2 := by
      decide
    rw [hcard]
    norm_num
  rw [hK22, hK3, Fintype.card_fin]
  norm_num

/-- **Sharpness of `d`-regularity**: the bipartite (hence triangle-free) `3`-vertex graph
`K₂ ⊔ K₁` (`edge (0 : Fin 3) 1`) strictly violates the `2`-coloring reverse Sidorenko bound at both
its maximum degree `d = 1` and `d = 2`. -/
theorem exists_isBipartite_coloring_card_pow_gt :
    ∃ H : SimpleGraph (Fin 3), H.IsBipartite ∧ H.CliqueFree 3 ∧
      Nat.card ((_root_.completeBipartiteGraph (Fin 1) (Fin 1)).Coloring (Fin 2)) ^
          Fintype.card (Fin 3) <
        Nat.card (H.Coloring (Fin 2)) ^ (2 * 1) ∧
      Nat.card ((_root_.completeBipartiteGraph (Fin 2) (Fin 2)).Coloring (Fin 2)) ^
          Fintype.card (Fin 3) <
        Nat.card (H.Coloring (Fin 2)) ^ (2 * 2) := by
  let H : SimpleGraph (Fin 3) := edge 0 1
  have hbip : H.IsBipartite :=
    ⟨Coloring.mk ![0, 1, 0] fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp [H, edge_adj] at hadj ⊢⟩
  have htri : H.CliqueFree 3 := by
    obtain ⟨c⟩ := hbip
    intro s ⟨hcl, hcard⟩
    have hinj : Set.InjOn c (s : Set (Fin 3)) := fun u hu v hv hEq ↦ by
      by_contra hne
      exact c.valid (hcl hu hv hne) hEq
    have hle : s.card ≤ Fintype.card (Fin 2) :=
      (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_univ _)
    rw [hcard, Fintype.card_fin] at hle
    omega
  have hH_col : Nat.card (H.Coloring (Fin 2)) = 4 := by
    let eqv : H.Coloring (Fin 2) ≃ {φ : Fin 3 → Fin 2 // φ 0 ≠ φ 1} :=
      ⟨fun c ↦ ⟨c, c.valid (by simp [H, edge_adj])⟩,
       fun φ ↦ Coloring.mk φ.1 fun {u v} hadj ↦ by
         fin_cases u <;> fin_cases v <;> simp [H, edge_adj, φ.2, φ.2.symm] at hadj ⊢,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card]
    decide
  have hKdd_col : ∀ d : ℕ, 1 ≤ d →
      Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring (Fin 2)) = 2 :=
    fun d hd ↦ by
      have hreal := matrixHomCount_top_adjMatrix_eq_natCard_coloring
        (_root_.completeBipartiteGraph (Fin d) (Fin d)) 2
      let W := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ
      have hW : W.IsSymm := (⊤ : SimpleGraph (Fin 2)).isSymm_adjMatrix
      rw [matrixHomCount_completeBipartiteGraph_eq_sum hW, Fintype.card_fin] at hreal
      let f0 : Fin d → Fin 2 := fun _ ↦ 0
      let f1 : Fin d → Fin 2 := fun _ ↦ 1
      have hne01 : f0 ≠ f1 := fun h ↦ by
        have h0 := congrFun h ⟨0, hd⟩
        simp [f0, f1] at h0
      have hterm : ∀ f : Fin d → Fin 2,
          (∑ y : Fin 2, ∏ a : Fin d, W (f a) y) ^ d =
            if f = f0 ∨ f = f1 then 1 else 0 := fun f ↦ by
        rw [Fin.sum_univ_two]
        split_ifs with h01
        · rcases h01 with rfl | rfl
          · have hp0 : (∏ a : Fin d, W (f0 a) 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [W, f0])
            have hp1 : (∏ a : Fin d, W (f0 a) 1) = 1 :=
              Finset.prod_eq_one fun a _ ↦ by simp [W, f0]
            rw [hp0, hp1, zero_add, one_pow]
          · have hp0 : (∏ a : Fin d, W (f1 a) 0) = 1 :=
              Finset.prod_eq_one fun a _ ↦ by simp [W, f1]
            have hp1 : (∏ a : Fin d, W (f1 a) 1) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp [W, f1])
            rw [hp0, hp1, add_zero, one_pow]
        · push Not at h01
          obtain ⟨hf0, hf1⟩ := h01
          have hex0 : ∃ a : Fin d, f a = 1 := by
            by_contra! hno
            exact hf0 (funext fun a ↦ Fin.ext (by
              have := Fin.val_ne_of_ne (hno a); have := (f a).isLt; simp [f0]; omega))
          have hex1 : ∃ b : Fin d, f b = 0 := by
            by_contra! hno
            exact hf1 (funext fun b ↦ Fin.ext (by
              have := Fin.val_ne_of_ne (hno b); have := (f b).isLt; simp [f1]; omega))
          rcases hex0 with ⟨a, ha⟩
          rcases hex1 with ⟨b, hb⟩
          have hp0 : (∏ i : Fin d, W (f i) 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ b) (by simp [W, hb])
          have hp1 : (∏ i : Fin d, W (f i) 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ a) (by simp [W, ha])
          rw [hp0, hp1, add_zero, zero_pow (by omega)]
      simp_rw [hterm] at hreal
      have hfilt :
          (Finset.univ.filter fun f : Fin d → Fin 2 ↦ f = f0 ∨ f = f1) = {f0, f1} := by
        ext f
        simp
      have htwo : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne01, htwo] at hreal
      exact Nat.cast_injective hreal.symm
  refine ⟨H, hbip, htri, ?_, ?_⟩
  · rw [hH_col, hKdd_col 1 le_rfl, Fintype.card_fin]
    decide
  · rw [hH_col, hKdd_col 2 (by decide), Fintype.card_fin]
    decide

end Sharpness

end SimpleGraph
