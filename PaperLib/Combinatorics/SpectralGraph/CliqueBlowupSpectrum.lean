/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Clique Blow-Up Adjacency Spectra, Positive-Eigenvalue Square Sum, and the Elphick–Wocjan Bound

This module develops two general pieces of spectral graph theory on canonical `SimpleGraph` and
`Matrix` types:

1. **Clique blow-ups (`SimpleGraph.cliqueSubst`) and their adjacency spectra**:
   - The clique blow-up `H.cliqueSubst p := H.subst fun i ↦ (⊤ : SimpleGraph (Fin (p i)))`
     replacing each vertex `i` of a base graph `H` by a clique of size `p i`, together with its
     quotient matrix `H.cliqueSubstQuotient p` and symmetrization `H.symmCliqueSubstQuotient p`.
   - Exact adjacency matrix identification with `Matrix.blockEquitableMatrix`, the Oboudi-type
     characteristic polynomial factorization
     `((H.cliqueSubst p).adjMatrix ℝ).charpoly =
       (H.cliqueSubstQuotient p).charpoly * (X + 1) ^ (∑ p_i - |ι|)`, real splitting, root
     multiset decomposition, trace-of-square formula `tr(Q^2)`, eigenvalue sum-of-squares identity
     for non-`-1` eigenvalues when `det(A(H) + I)` is invertible, and the unconditional upper bound
     `s^+(H.cliqueSubst p) ≤ tr(Q^2)`.
   - Exact clique-number characterization of `H.cliqueSubst p` as the maximum vertex weight
     `∑_{i ∈ S} p i` over cliques `S` of `H`, and the base embedding `H ↪g H.cliqueSubst p`.
2. **Positive-eigenvalue square sum `s^+(G)` and the Elphick–Wocjan clique-number inequality**:
   - `SimpleGraph.posEigenvalueSqSum` (`s^+(G) = ∑_{λ_i > 0} λ_i^2`), isomorphism invariance,
     comparison `ρ(G)^2 ≤ s^+(G)`, and equality when `G` has a unique positive eigenvalue.
   - `SimpleGraph.SatisfiesElphickWocjan`, `SimpleGraph.ElphickWocjanConjecture`, Wilf's bound in
     `cliqueNum` form (`G.adjSpectralRadius ≤ |V| * (1 - 1 / G.cliqueNum)`), and the unconditional
     proof that every finite nonempty graph with at most one positive adjacency eigenvalue satisfies
     the Elphick–Wocjan inequality.
   - Concrete nontrivial witnesses on `cliqueSubst (⊤ : SimpleGraph (Fin 2)) ![2, 3]` and
     `completeMultipartiteGraphFin ![2, 1, 1]`.

## Main declarations

- **Clique blow-ups and quotient matrices**: `SimpleGraph.cliqueSubst`,
  `SimpleGraph.cliqueSubst_def`, `SimpleGraph.cliqueSubst_adj`,
  `SimpleGraph.cliqueSubst_adj_same`, `SimpleGraph.cliqueSubst_adj_of_ne`,
  `SimpleGraph.instDecidableRelCliqueSubstAdj`, `SimpleGraph.card_cliqueSubst`,
  `SimpleGraph.Embedding.cliqueSubstBase`, `SimpleGraph.cliqueSubstQuotient`,
  `SimpleGraph.cliqueSubstQuotient_def`, `SimpleGraph.cliqueSubstQuotient_apply`,
  `SimpleGraph.cliqueSubstQuotient_apply_self`, `SimpleGraph.cliqueSubstQuotient_apply_of_ne`,
  `SimpleGraph.symmCliqueSubstQuotient`, `SimpleGraph.symmCliqueSubstQuotient_def`,
  `SimpleGraph.symmCliqueSubstQuotient_apply`,
  `SimpleGraph.adjMatrix_cliqueSubst_eq_blockEquitableMatrix`.
- **Clique blow-up spectrum and trace of square**:
  `SimpleGraph.charpoly_adjMatrix_cliqueSubst_prod`, `SimpleGraph.charpoly_adjMatrix_cliqueSubst`,
  `SimpleGraph.splits_charpoly_cliqueSubstQuotient`,
  `SimpleGraph.roots_charpoly_adjMatrix_cliqueSubst`,
  `SimpleGraph.isSymm_symmCliqueSubstQuotient`, `SimpleGraph.isHermitian_symmCliqueSubstQuotient`,
  `SimpleGraph.charpoly_symmCliqueSubstQuotient`, `SimpleGraph.trace_symmCliqueSubstQuotient_sq`,
  `SimpleGraph.trace_cliqueSubstQuotient_sq`,
  `SimpleGraph.sum_sq_roots_charpoly_cliqueSubstQuotient`,
  `SimpleGraph.cliqueSubstQuotient_add_one_eq_mul_diagonal`,
  `SimpleGraph.not_isRoot_neg_one_charpoly_cliqueSubstQuotient`,
  `SimpleGraph.roots_charpoly_adjMatrix_cliqueSubst_filter_ne_neg_one`,
  `SimpleGraph.sum_sq_adjEigenvalues_ne_neg_one_cliqueSubst`.
- **Clique number of clique blow-ups**: `SimpleGraph.sum_le_cliqueNum_cliqueSubst`,
  `SimpleGraph.cliqueNum_cliqueSubst_le_iff`, `SimpleGraph.le_cliqueNum_cliqueSubst_iff`.
- **Positive-eigenvalue square sum and Elphick–Wocjan bound**:
  `SimpleGraph.posEigenvalueSqSum`, `SimpleGraph.posEigenvalueSqSum_def`,
  `SimpleGraph.posEigenvalueSqSum_nonneg`, `SimpleGraph.Iso.posEigenvalueSqSum_eq`,
  `SimpleGraph.adjSpectralRadius_sq_le_posEigenvalueSqSum`,
  `SimpleGraph.posEigenvalueSqSum_eq_adjSpectralRadius_sq_of_card_pos_eq_one`,
  `SimpleGraph.sqrt_posEigenvalueSqSum_eq_adjSpectralRadius_of_card_pos_eq_one`,
  `SimpleGraph.posEigenvalueSqSum_cliqueSubst_le_trace_sq`,
  `SimpleGraph.SatisfiesElphickWocjan`, `SimpleGraph.satisfiesElphickWocjan_def`,
  `SimpleGraph.satisfiesElphickWocjan_iff`, `SimpleGraph.Iso.satisfiesElphickWocjan_iff`,
  `SimpleGraph.satisfiesElphickWocjan_iff_div_le`,
  `SimpleGraph.satisfiesElphickWocjan_of_posEigenvalueSqSum_le`,
  `SimpleGraph.ElphickWocjanConjecture`, `SimpleGraph.elphickWocjanConjecture_def`,
  `SimpleGraph.elphickWocjanConjecture_iff`,
  `SimpleGraph.adjSpectralRadius_le_card_mul_one_sub_inv_cliqueNum`,
  `SimpleGraph.satisfiesElphickWocjan_of_card_pos_adjEigenvalues_le_one`.
- **Concrete witnesses**: `SimpleGraph.charpoly_adjMatrix_cliqueSubst_top_fin_two_two_three`,
  `SimpleGraph.cliqueNum_cliqueSubst_top_fin_two_two_three`,
  `SimpleGraph.satisfiesElphickWocjan_cliqueSubst_top_fin_two_two_three`,
  `SimpleGraph.satisfiesElphickWocjan_completeMultipartiteGraphFin_two_one_one`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace SimpleGraph

/-! ### 1. Clique Blow-Up Graphs, Base Embedding, and Quotient Matrices -/

section CliqueSubstDefs

variable {ι : Type*}

/-- The **clique blow-up** `H.cliqueSubst p` of a base simple graph `H : SimpleGraph ι` with
clique sizes `p : ι → ℕ`, obtained by substituting the complete graph `⊤` on `Fin (p i)` into each
vertex `i : ι`. -/
def cliqueSubst (H : SimpleGraph ι) (p : ι → ℕ) : SimpleGraph (Σ i : ι, Fin (p i)) :=
  H.subst fun i ↦ (⊤ : SimpleGraph (Fin (p i)))

/-- Definitional unfolding of `SimpleGraph.cliqueSubst`. -/
theorem cliqueSubst_def (H : SimpleGraph ι) (p : ι → ℕ) :
    H.cliqueSubst p = H.subst fun i ↦ (⊤ : SimpleGraph (Fin (p i))) := rfl

/-- Adjacency characterization in `H.cliqueSubst p`: two vertices are adjacent iff they are
distinct vertices in the same fiber or lie in fibers indexed by adjacent vertices of `H`. -/
@[simp, grind =]
theorem cliqueSubst_adj {H : SimpleGraph ι} {p : ι → ℕ} {x y : Σ i : ι, Fin (p i)} :
    (H.cliqueSubst p).Adj x y ↔ (x.1 = y.1 ∧ x ≠ y) ∨ (x.1 ≠ y.1 ∧ H.Adj x.1 y.1) := by
  rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [cliqueSubst_def, subst_adj_mk_same, top_adj, ne_eq, true_and, not_true_eq_false,
      false_and, or_false]
    exact ⟨fun hab h ↦ hab (eq_of_heq (Sigma.mk.inj h).2), fun h hab ↦ h (by subst hab; rfl)⟩
  · simp [cliqueSubst_def, subst_adj_mk_of_ne hij, hij]

/-- Within a single fiber `i`, two vertices of `H.cliqueSubst p` are adjacent iff they are
distinct. -/
@[grind =]
theorem cliqueSubst_adj_same {H : SimpleGraph ι} {p : ι → ℕ} {i : ι} {a b : Fin (p i)} :
    (H.cliqueSubst p).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ a ≠ b := by
  simp [cliqueSubst_def]

/-- Across distinct fibers `i ≠ j`, two vertices of `H.cliqueSubst p` are adjacent iff `H.Adj i j`.
-/
@[grind =]
theorem cliqueSubst_adj_of_ne {H : SimpleGraph ι} {p : ι → ℕ} {i j : ι} (hij : i ≠ j)
    {a : Fin (p i)} {b : Fin (p j)} :
    (H.cliqueSubst p).Adj ⟨i, a⟩ ⟨j, b⟩ ↔ H.Adj i j := by
  simp [cliqueSubst_def, hij]

/-- Decidability of adjacency in `H.cliqueSubst p` from decidable equality on `ι` and decidable
adjacency on `H`. -/
instance instDecidableRelCliqueSubstAdj [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) : DecidableRel (H.cliqueSubst p).Adj := by
  unfold cliqueSubst
  infer_instance

/-- The total number of vertices of `H.cliqueSubst p` equals `∑ i : ι, p i`. -/
theorem card_cliqueSubst [Fintype ι] (p : ι → ℕ) :
    Fintype.card (Σ i : ι, Fin (p i)) = ∑ i : ι, p i := by
  simp

/-- When all fibers are nonempty (`∀ i, 1 ≤ p i`), the base graph `H` embeds as an induced
subgraph into `H.cliqueSubst p` by selecting vertex `0` in each fiber. -/
def Embedding.cliqueSubstBase (H : SimpleGraph ι) (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    H ↪g H.cliqueSubst p where
  toFun i := ⟨i, ⟨0, hp i⟩⟩
  inj' _ _ h := (Sigma.mk.inj h).1
  map_rel_iff' {i j} := by
    by_cases hij : i = j
    · subst hij; simp
    · exact cliqueSubst_adj_of_ne hij

@[simp]
theorem Embedding.cliqueSubstBase_apply (H : SimpleGraph ι) (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (i : ι) : Embedding.cliqueSubstBase H p hp i = ⟨i, ⟨0, hp i⟩⟩ := rfl

/-- The **clique-blowup quotient matrix** of `H` with block sizes `p`, defined as the
block-equitable quotient matrix `Matrix.blockEquitableQuotient p (fun _ ↦ 1) (H.adjMatrix ℝ)`. -/
def cliqueSubstQuotient [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj] (p : ι → ℕ) :
    Matrix ι ι ℝ :=
  Matrix.blockEquitableQuotient p (fun _ ↦ (1 : ℝ)) (H.adjMatrix ℝ)

/-- Definitional unfolding of `SimpleGraph.cliqueSubstQuotient`. -/
theorem cliqueSubstQuotient_def [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) :
    H.cliqueSubstQuotient p =
      Matrix.blockEquitableQuotient p (fun _ ↦ (1 : ℝ)) (H.adjMatrix ℝ) := rfl

/-- Entrywise evaluation of `SimpleGraph.cliqueSubstQuotient`. -/
@[simp, grind =]
theorem cliqueSubstQuotient_apply [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (i j : ι) :
    H.cliqueSubstQuotient p i j =
      if i = j then ((p i - 1 : ℕ) : ℝ) else if H.Adj i j then (p j : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp [cliqueSubstQuotient_def]
  · simp [cliqueSubstQuotient_def, hij, adjMatrix_apply]

/-- Diagonal entries of `H.cliqueSubstQuotient p` equal `((p i - 1 : ℕ) : ℝ)`. -/
@[grind =]
theorem cliqueSubstQuotient_apply_self [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (i : ι) :
    H.cliqueSubstQuotient p i i = ((p i - 1 : ℕ) : ℝ) := by
  simp

/-- Off-diagonal entries of `H.cliqueSubstQuotient p` equal `(p j : ℝ)` if `H.Adj i j` and `0`
otherwise. -/
@[grind =]
theorem cliqueSubstQuotient_apply_of_ne [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) {i j : ι} (hij : i ≠ j) :
    H.cliqueSubstQuotient p i j = if H.Adj i j then (p j : ℝ) else 0 := by
  simp [hij]

/-- The **symmetrized clique-blowup quotient matrix** `D^{1/2} Q D^{-1/2}` with diagonal entries
`(p i - 1)` and off-diagonal entries `√(p i * p j)` on edges of `H`, where
`D = diag(√(p i))`. -/
noncomputable def symmCliqueSubstQuotient [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then ((p i - 1 : ℕ) : ℝ)
    else if H.Adj i j then Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ) else 0

/-- Definitional unfolding of `SimpleGraph.symmCliqueSubstQuotient`. -/
theorem symmCliqueSubstQuotient_def [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) :
    H.symmCliqueSubstQuotient p =
      Matrix.of fun i j ↦
        if i = j then ((p i - 1 : ℕ) : ℝ)
        else if H.Adj i j then Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ) else 0 := rfl

/-- Entrywise evaluation of `SimpleGraph.symmCliqueSubstQuotient`. -/
@[simp, grind =]
theorem symmCliqueSubstQuotient_apply [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (i j : ι) :
    H.symmCliqueSubstQuotient p i j =
      if i = j then ((p i - 1 : ℕ) : ℝ)
      else if H.Adj i j then Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ) else 0 := rfl

/-- The real adjacency matrix of `H.cliqueSubst p` equals
`Matrix.blockEquitableMatrix p (fun _ ↦ 1) (H.adjMatrix ℝ)`. -/
theorem adjMatrix_cliqueSubst_eq_blockEquitableMatrix [DecidableEq ι] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (p : ι → ℕ) :
    (H.cliqueSubst p).adjMatrix ℝ =
      Matrix.blockEquitableMatrix p (fun _ ↦ (1 : ℝ)) (H.adjMatrix ℝ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [adjMatrix_apply, Matrix.blockEquitableMatrix_apply]
  by_cases h : (⟨i, a⟩ : Σ k : ι, Fin (p k)) = ⟨j, b⟩
  · have hi : i = j := congrArg Sigma.fst h
    subst hi
    have ha : a = b := eq_of_heq (Sigma.mk.inj h).2
    subst ha
    simp
  · by_cases hij : i = j
    · subst hij
      simp [h]
    · simp [h, hij]

end CliqueSubstDefs

/-! ### 2. Characteristic Polynomial, Symmetrization, Trace of Square, and Non-`-1` Spectrum -/

section CliqueSubstSpectrum

private lemma sum_sub_one_eq_sum_sub_card {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ∑ i : ι, (p i - 1) = (∑ i : ι, p i) - Fintype.card ι := by
  have h1 : ∑ i : ι, (p i - 1) + Fintype.card ι = ∑ i : ι, p i := by
    calc
      ∑ i : ι, (p i - 1) + Fintype.card ι
          = ∑ i : ι, (p i - 1) + ∑ _i : ι, 1 := by simp
      _ = ∑ i : ι, ((p i - 1) + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ i : ι, p i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hp i)
  omega

variable {ι : Type*} [DecidableEq ι]

/-- Product form of the clique-blowup characteristic polynomial factorization:
`((H.cliqueSubst p).adjMatrix ℝ).charpoly =
  (H.cliqueSubstQuotient p).charpoly * ∏ i, (X + 1) ^ (p i - 1)`. -/
theorem charpoly_adjMatrix_cliqueSubst_prod [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((H.cliqueSubst p).adjMatrix ℝ).charpoly =
      (H.cliqueSubstQuotient p).charpoly *
        ∏ i : ι, (Polynomial.X + (1 : ℝ[X])) ^ (p i - 1) := by
  rw [adjMatrix_cliqueSubst_eq_blockEquitableMatrix,
    Matrix.charpoly_blockEquitableMatrix p hp (fun _ ↦ 1) (H.adjMatrix ℝ)]
  simp [cliqueSubstQuotient_def]

/-- **Clique-blowup characteristic polynomial factorization** (Oboudi 2016, Theorem 2.21): when
every fiber is nonempty (`∀ i, 1 ≤ p i`),
`((H.cliqueSubst p).adjMatrix ℝ).charpoly =
  (H.cliqueSubstQuotient p).charpoly * (X + 1) ^ ((∑ i, p i) - Fintype.card ι)`. -/
theorem charpoly_adjMatrix_cliqueSubst [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((H.cliqueSubst p).adjMatrix ℝ).charpoly =
      (H.cliqueSubstQuotient p).charpoly *
        (Polynomial.X + (1 : ℝ[X])) ^ ((∑ i : ι, p i) - Fintype.card ι) := by
  rw [charpoly_adjMatrix_cliqueSubst_prod H p hp, Finset.prod_pow_eq_pow_sum,
    sum_sub_one_eq_sum_sub_card p hp]

/-- The symmetrized clique-blowup quotient matrix `H.symmCliqueSubstQuotient p` is symmetric. -/
theorem isSymm_symmCliqueSubstQuotient (H : SimpleGraph ι) [DecidableRel H.Adj] (p : ι → ℕ) :
    (H.symmCliqueSubstQuotient p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmCliqueSubstQuotient_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, H.adj_comm, mul_comm]

/-- The symmetrized clique-blowup quotient matrix `H.symmCliqueSubstQuotient p` is Hermitian. -/
theorem isHermitian_symmCliqueSubstQuotient (H : SimpleGraph ι) [DecidableRel H.Adj] (p : ι → ℕ) :
    (H.symmCliqueSubstQuotient p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (H.isSymm_symmCliqueSubstQuotient p)

private lemma symmCliqueSubstQuotient_eq_conj [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    H.symmCliqueSubstQuotient p =
      Matrix.diagonal (fun i ↦ Real.sqrt (p i : ℝ)) * H.cliqueSubstQuotient p *
        Matrix.diagonal (fun i ↦ (Real.sqrt (p i : ℝ))⁻¹) := by
  ext i j
  have hpi : 0 < Real.sqrt (p i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp i))
  have hpj : 0 < Real.sqrt (p j : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp j))
  simp only [symmCliqueSubstQuotient_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    cliqueSubstQuotient_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [mul_right_comm, mul_inv_cancel₀ hpi.ne', one_mul]
  · simp only [hij, ↓reduceIte]
    split_ifs with hadj
    · calc
        Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ)
            = Real.sqrt (p i : ℝ) *
                (Real.sqrt (p j : ℝ) * (Real.sqrt (p j : ℝ) * (Real.sqrt (p j : ℝ))⁻¹)) := by
              rw [mul_inv_cancel₀ hpj.ne', mul_one]
        _ = Real.sqrt (p i : ℝ) * ((p j : ℝ) * (Real.sqrt (p j : ℝ))⁻¹) := by
              rw [← mul_assoc (Real.sqrt (p j : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ = Real.sqrt (p i : ℝ) * (p j : ℝ) * (Real.sqrt (p j : ℝ))⁻¹ := by ring
    · simp

/-- When every fiber is nonempty (`∀ i, 1 ≤ p i`), `H.symmCliqueSubstQuotient p` is similar to
`H.cliqueSubstQuotient p` and hence shares the same characteristic polynomial. -/
theorem charpoly_symmCliqueSubstQuotient [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (H.symmCliqueSubstQuotient p).charpoly = (H.cliqueSubstQuotient p).charpoly := by
  have hinv : Matrix.diagonal (fun i ↦ (Real.sqrt (p i : ℝ))⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (p i : ℝ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i : ι ↦ (Real.sqrt (p i : ℝ))⁻¹ * Real.sqrt (p i : ℝ)) = fun _ ↦ (1 : ℝ) from
        funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp i))).ne',
      Matrix.diagonal_one]
  rw [symmCliqueSubstQuotient_eq_conj H p hp, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    hinv, Matrix.one_mul]

/-- When every fiber is nonempty (`∀ i, 1 ≤ p i`), `(H.cliqueSubstQuotient p).charpoly` splits
completely over `ℝ`. -/
theorem splits_charpoly_cliqueSubstQuotient [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (H.cliqueSubstQuotient p).charpoly.Splits := by
  rw [← charpoly_symmCliqueSubstQuotient H p hp]
  exact (H.isHermitian_symmCliqueSubstQuotient p).splits_charpoly

/-- Root-multiset decomposition of the adjacency characteristic polynomial of `H.cliqueSubst p`:
the roots are the quotient roots together with `(∑ i, p i) - Fintype.card ι` copies of `-1`. -/
theorem roots_charpoly_adjMatrix_cliqueSubst [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((H.cliqueSubst p).adjMatrix ℝ).charpoly.roots =
      (H.cliqueSubstQuotient p).charpoly.roots +
        Multiset.replicate ((∑ i : ι, p i) - Fintype.card ι) (-1 : ℝ) := by
  set m : ℕ := (∑ i : ι, p i) - Fintype.card ι
  have hq_ne : (H.cliqueSubstQuotient p).charpoly ≠ 0 := Matrix.charpoly_monic _ |>.ne_zero
  have hp_ne : (Polynomial.X + (1 : ℝ[X])) ^ m ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow m).ne_zero
  have hpow_roots : ((Polynomial.X + (1 : ℝ[X])) ^ m).roots = Multiset.replicate m (-1 : ℝ) := by
    have hX : Polynomial.X + (1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
    rw [hX, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  rw [charpoly_adjMatrix_cliqueSubst H p hp, Polynomial.roots_mul (mul_ne_zero hq_ne hp_ne),
    hpow_roots]

/-- Similarity preserves the trace of the square:
`((H.symmCliqueSubstQuotient p) ^ 2).trace = ((H.cliqueSubstQuotient p) ^ 2).trace`. -/
theorem trace_symmCliqueSubstQuotient_sq [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((H.symmCliqueSubstQuotient p) ^ 2).trace = ((H.cliqueSubstQuotient p) ^ 2).trace := by
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (p i : ℝ)
  let Dinv : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (p i : ℝ))⁻¹
  have hDDinv : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i : ι ↦ (Real.sqrt (p i : ℝ))⁻¹ * Real.sqrt (p i : ℝ)) = fun _ ↦ (1 : ℝ) from
        funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp i))).ne',
      Matrix.diagonal_one]
  have hsim : H.symmCliqueSubstQuotient p = D * H.cliqueSubstQuotient p * Dinv :=
    symmCliqueSubstQuotient_eq_conj H p hp
  have hsq : (H.symmCliqueSubstQuotient p) ^ 2 =
      D * (H.cliqueSubstQuotient p ^ 2) * Dinv := by
    rw [hsim, sq, sq]
    calc
      (D * H.cliqueSubstQuotient p * Dinv) * (D * H.cliqueSubstQuotient p * Dinv)
          = D * H.cliqueSubstQuotient p * (Dinv * D) * H.cliqueSubstQuotient p * Dinv := by
            simp only [Matrix.mul_assoc]
      _ = D * (H.cliqueSubstQuotient p * H.cliqueSubstQuotient p) * Dinv := by
            rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul]

/-- Explicit formula for the trace of the square of `H.cliqueSubstQuotient p` when `∀ i, 1 ≤ p i`:
`tr(Q^2) = ∑ i, (p i - 1)^2 + ∑ i, ∑ j, if H.Adj i j then p i * p j else 0`. -/
theorem trace_cliqueSubstQuotient_sq [Fintype ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((H.cliqueSubstQuotient p) ^ 2).trace =
      ∑ i : ι, ((p i : ℝ) - 1) ^ 2 +
        ∑ i : ι, ∑ j : ι, if H.Adj i j then (p i : ℝ) * (p j : ℝ) else 0 := by
  rw [Matrix.trace, sq]
  have hdiag : ∀ i : ι,
      (H.cliqueSubstQuotient p * H.cliqueSubstQuotient p) i i =
        ((p i : ℝ) - 1) ^ 2 + ∑ j : ι, if H.Adj i j then (p i : ℝ) * (p j : ℝ) else 0 := by
    intro i
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hself : H.cliqueSubstQuotient p i i * H.cliqueSubstQuotient p i i =
        ((p i : ℝ) - 1) ^ 2 := by
      rw [cliqueSubstQuotient_apply_self, Nat.cast_sub (hp i), Nat.cast_one, sq]
    rw [hself]
    congr 1
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset ι))
      (f := fun j ↦ if H.Adj i j then (p i : ℝ) * (p j : ℝ) else 0) (Finset.mem_univ i)]
    simp only [H.loopless.irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hij : i ≠ j := hji.symm
    rw [cliqueSubstQuotient_apply_of_ne H p hij, cliqueSubstQuotient_apply_of_ne H p hji]
    by_cases hadj : H.Adj i j
    · have hadj' : H.Adj j i := H.adj_symm hadj
      simp [hadj, hadj', mul_comm]
    · have hadj' : ¬ H.Adj j i := fun h ↦ hadj (H.adj_symm h)
      simp [hadj, hadj']
  simp only [Matrix.diag_apply, hdiag, Finset.sum_add_distrib]

/-- The sum of squares of the roots of `(H.cliqueSubstQuotient p).charpoly` equals
`((H.cliqueSubstQuotient p) ^ 2).trace` whenever `∀ i, 1 ≤ p i`. -/
theorem sum_sq_roots_charpoly_cliqueSubstQuotient [Fintype ι] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((H.cliqueSubstQuotient p).charpoly.roots.map fun x ↦ x ^ 2).sum =
      ((H.cliqueSubstQuotient p) ^ 2).trace := by
  rw [← charpoly_symmCliqueSubstQuotient H p hp, ← trace_symmCliqueSubstQuotient_sq H p hp]
  have hH := H.isHermitian_symmCliqueSubstQuotient p
  rw [hH.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  change ∑ x : Fin (Fintype.card ι), hH.eigenvalues₀ x ^ 2 = _
  rw [hH.trace_pow_eq_sum_eigenvalues_pow 2]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvalues]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
    _ _ fun _ ↦ rfl).symm

/-- Algebraic identity factoring `Q + I` for a clique blow-up quotient matrix: when `∀ i, 1 ≤ p i`,
`H.cliqueSubstQuotient p + 1 = (H.adjMatrix ℝ + 1) * Matrix.diagonal (fun i ↦ (p i : ℝ))`. -/
theorem cliqueSubstQuotient_add_one_eq_mul_diagonal [Fintype ι] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    H.cliqueSubstQuotient p + 1 =
      (H.adjMatrix ℝ + 1) * Matrix.diagonal (fun i ↦ (p i : ℝ)) := by
  ext i j
  simp only [Matrix.add_apply, cliqueSubstQuotient_apply, Matrix.one_apply, Matrix.mul_diagonal,
    adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, H.loopless.irrefl, zero_add, one_mul, Nat.cast_sub (hp i), Nat.cast_one,
      sub_add_cancel]
  · simp only [hij, ↓reduceIte, add_zero]
    split_ifs <;> simp

/-- If `∀ i, 1 ≤ p i` and `(H.adjMatrix ℝ + 1).det` is a unit (nonzero), then `-1` is not a root
of `(H.cliqueSubstQuotient p).charpoly`. -/
theorem not_isRoot_neg_one_charpoly_cliqueSubstQuotient [Fintype ι] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hdet : IsUnit ((H.adjMatrix ℝ + 1).det)) :
    ¬ (H.cliqueSubstQuotient p).charpoly.IsRoot (-1 : ℝ) := by
  intro hroot
  have hQ_eval : (H.cliqueSubstQuotient p).charpoly.eval (-1 : ℝ) =
      (-1 : ℝ) ^ Fintype.card ι * (H.cliqueSubstQuotient p + 1).det := by
    rw [Matrix.charpoly]
    have hdet_eval := (Polynomial.evalRingHom (-1 : ℝ)).map_det
      (H.cliqueSubstQuotient p).charmatrix
    rw [Polynomial.coe_evalRingHom] at hdet_eval
    rw [hdet_eval]
    have hmat : (H.cliqueSubstQuotient p).charmatrix.map (Polynomial.evalRingHom (-1 : ℝ)) =
        -(H.cliqueSubstQuotient p + 1) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq, sub_eq_add_neg, add_comm]
      · simp [Matrix.charmatrix_apply_ne, hij]
    rw [RingHom.mapMatrix_apply, hmat, Matrix.det_neg]
  rw [Polynomial.IsRoot.def, hQ_eval, cliqueSubstQuotient_add_one_eq_mul_diagonal H p hp,
    Matrix.det_mul, Matrix.det_diagonal] at hroot
  have hneg_ne : (-1 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hprod_ne : (∏ i : ι, (p i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Nat.cast_pos.mpr (hp i)).ne'
  have hmul : ((-1 : ℝ) ^ Fintype.card ι * (H.adjMatrix ℝ + 1).det) * (∏ i : ι, (p i : ℝ)) = 0 := by
    simpa [mul_assoc] using hroot
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact (mul_eq_zero.mp h1).elim hneg_ne hdet.ne_zero
  · exact hprod_ne h2

/-- When `∀ i, 1 ≤ p i` and `IsUnit ((H.adjMatrix ℝ + 1).det)`, filtering out `-1` from the
adjacency spectrum of `H.cliqueSubst p` recovers exactly the roots of
`(H.cliqueSubstQuotient p).charpoly`. -/
theorem roots_charpoly_adjMatrix_cliqueSubst_filter_ne_neg_one [Fintype ι] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hdet : IsUnit ((H.adjMatrix ℝ + 1).det)) :
    (((H.cliqueSubst p).adjMatrix ℝ).charpoly.roots.filter (· ≠ (-1 : ℝ))) =
      (H.cliqueSubstQuotient p).charpoly.roots := by
  have hnot_mem : (-1 : ℝ) ∉ (H.cliqueSubstQuotient p).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact not_isRoot_neg_one_charpoly_cliqueSubstQuotient H p hp hdet
  have hfilt_self : (H.cliqueSubstQuotient p).charpoly.roots.filter (· ≠ (-1 : ℝ)) =
      (H.cliqueSubstQuotient p).charpoly.roots :=
    Multiset.filter_eq_self.mpr fun x hx hEq ↦ hnot_mem (by subst hEq; exact hx)
  have hfilt_rep : (Multiset.replicate ((∑ i : ι, p i) - Fintype.card ι) (-1 : ℝ)).filter
      (· ≠ (-1 : ℝ)) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by simp [(Multiset.mem_replicate.mp hx).2]
  rw [roots_charpoly_adjMatrix_cliqueSubst H p hp, Multiset.filter_add, hfilt_self, hfilt_rep,
    add_zero]

/-- When `∀ i, 1 ≤ p i` and `IsUnit ((H.adjMatrix ℝ + 1).det)`, the sum of squares of all
adjacency eigenvalues of `H.cliqueSubst p` different from `-1` equals
`((H.cliqueSubstQuotient p) ^ 2).trace`. -/
theorem sum_sq_adjEigenvalues_ne_neg_one_cliqueSubst [Fintype ι] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hdet : IsUnit ((H.adjMatrix ℝ + 1).det)) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ (H.cliqueSubst p).adjEigenvalues i ≠ -1),
        (H.cliqueSubst p).adjEigenvalues i ^ 2 =
      ((H.cliqueSubstQuotient p) ^ 2).trace := by
  have hsum_ms :
      ∑ i ∈ Finset.univ.filter (fun i ↦ (H.cliqueSubst p).adjEigenvalues i ≠ -1),
          (H.cliqueSubst p).adjEigenvalues i ^ 2 =
        ((((H.cliqueSubst p).adjMatrix ℝ).charpoly.roots.filter (· ≠ (-1 : ℝ))).map
          fun x ↦ x ^ 2).sum := by
    rw [(H.cliqueSubst p).roots_charpoly_adjMatrix_real, Multiset.filter_map, Multiset.map_map]
    simp only [Function.comp_def]; rfl
  rw [hsum_ms, roots_charpoly_adjMatrix_cliqueSubst_filter_ne_neg_one H p hp hdet,
    sum_sq_roots_charpoly_cliqueSubstQuotient H p hp]

end CliqueSubstSpectrum

/-! ### 3. Clique Number of a Clique Blow-Up -/

section CliqueSubstCliqueNum

private lemma clique_image_fst_of_isNClique {ι : Type*} [DecidableEq ι] (H : SimpleGraph ι)
    (p : ι → ℕ) {T : Finset (Σ i : ι, Fin (p i))}
    (hT : (H.cliqueSubst p).IsNClique ((H.cliqueSubst p).cliqueNum) T) :
    H.IsClique ((T.image Sigma.fst : Finset ι) : Set ι) ∧
      (H.cliqueSubst p).cliqueNum ≤ ∑ i ∈ T.image Sigma.fst, p i := by
  refine ⟨fun i hi j hj hij ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_image] at hi hj
    obtain ⟨x, hxT, rfl⟩ := hi
    obtain ⟨y, hyT, rfl⟩ := hj
    have hadj := hT.isClique hxT hyT fun hEq ↦ hij (congrArg Sigma.fst hEq)
    rw [cliqueSubst_adj] at hadj
    exact (hadj.resolve_left fun h1 ↦ hij h1.1).2
  · have hsub : T ⊆ (T.image Sigma.fst).sigma fun i ↦ Finset.univ := fun x hx ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_univ _⟩
    simpa [hT.card_eq] using Finset.card_le_card hsub

/-- Every clique `s` of `H` lifts to a clique of size `∑ i ∈ s, p i` in `H.cliqueSubst p`. -/
theorem sum_le_cliqueNum_cliqueSubst {ι : Type*} [Finite ι] (H : SimpleGraph ι) (p : ι → ℕ)
    {s : Finset ι} (hs : H.IsClique (s : Set ι)) :
    ∑ i ∈ s, p i ≤ (H.cliqueSubst p).cliqueNum := by
  classical
  let T : Finset (Σ i : ι, Fin (p i)) := s.sigma fun i ↦ Finset.univ
  have hT_card : T.card = ∑ i ∈ s, p i := by simp [T]
  have hT_clique : (H.cliqueSubst p).IsClique (T : Set (Σ i : ι, Fin (p i))) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, and_true, T] at hx hy
    rw [cliqueSubst_adj]
    by_cases h1 : x.1 = y.1
    · exact Or.inl ⟨h1, hxy⟩
    · exact Or.inr ⟨h1, hs hx hy h1⟩
  simpa [hT_card] using hT_clique.card_le_cliqueNum

/-- Upper-bound characterization of `(H.cliqueSubst p).cliqueNum`: it is at most `k` iff every
clique `s` of `H` has total weight `∑ i ∈ s, p i ≤ k`. -/
theorem cliqueNum_cliqueSubst_le_iff {ι : Type*} [Finite ι] (H : SimpleGraph ι) (p : ι → ℕ)
    (k : ℕ) :
    (H.cliqueSubst p).cliqueNum ≤ k ↔
      ∀ s : Finset ι, H.IsClique (s : Set ι) → ∑ i ∈ s, p i ≤ k := by
  classical
  refine ⟨fun h s hs ↦ (sum_le_cliqueNum_cliqueSubst H p hs).trans h, fun h ↦ ?_⟩
  obtain ⟨T, hT⟩ := (H.cliqueSubst p).exists_isNClique_cliqueNum
  obtain ⟨hs, hle⟩ := clique_image_fst_of_isNClique H p hT
  exact hle.trans (h _ hs)

/-- Lower-bound characterization of `(H.cliqueSubst p).cliqueNum`:
`k ≤ (H.cliqueSubst p).cliqueNum` iff there exists a clique `s` of `H` with `k ≤ ∑ i ∈ s, p i`. -/
theorem le_cliqueNum_cliqueSubst_iff {ι : Type*} [Finite ι] (H : SimpleGraph ι) (p : ι → ℕ)
    (k : ℕ) :
    k ≤ (H.cliqueSubst p).cliqueNum ↔
      ∃ s : Finset ι, H.IsClique (s : Set ι) ∧ k ≤ ∑ i ∈ s, p i := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨s, hs, hks⟩ ↦ hks.trans (sum_le_cliqueNum_cliqueSubst H p hs)⟩
  obtain ⟨T, hT⟩ := (H.cliqueSubst p).exists_isNClique_cliqueNum
  obtain ⟨hs, hle⟩ := clique_image_fst_of_isNClique H p hT
  exact ⟨_, hs, h.trans hle⟩

end CliqueSubstCliqueNum

/-! ### 4. Positive-Eigenvalue Square Sum `s^+(G)` and the Elphick–Wocjan Bound -/

section PosEigenvalueSqSum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **positive-eigenvalue square sum** `s^+(G) = ∑_{λ_i(G) > 0} λ_i(G)^2` of a finite simple
graph `G`. -/
noncomputable def posEigenvalueSqSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i), G.adjEigenvalues i ^ 2

/-- Definitional unfolding of `SimpleGraph.posEigenvalueSqSum`. -/
theorem posEigenvalueSqSum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.posEigenvalueSqSum =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i), G.adjEigenvalues i ^ 2 := rfl

/-- Nonnegativity of `SimpleGraph.posEigenvalueSqSum`. -/
theorem posEigenvalueSqSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.posEigenvalueSqSum :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Graph isomorphisms preserve `SimpleGraph.posEigenvalueSqSum`. -/
theorem Iso.posEigenvalueSqSum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.posEigenvalueSqSum = H.posEigenvalueSqSum := by
  rw [posEigenvalueSqSum_def, posEigenvalueSqSum_def]
  let f : Fin (Fintype.card V) ≃ Fin (Fintype.card W) := finCongr (Fintype.card_congr e.toEquiv)
  refine Finset.sum_bij (fun i _ ↦ f i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [e.adjEigenvalues_eq, Function.comp_apply] at hi
  · intro _ _ _ _ h; exact f.injective h
  · intro j hj
    refine ⟨f.symm j, ?_, f.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [e.adjEigenvalues_eq, Function.comp_apply, f.apply_symm_apply]
    exact hj
  · intro i _
    rw [e.adjEigenvalues_eq, Function.comp_apply]

/-- The square of the adjacency spectral radius is always bounded above by
`G.posEigenvalueSqSum`. -/
theorem adjSpectralRadius_sq_le_posEigenvalueSqSum (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ^ 2 ≤ G.posEigenvalueSqSum := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty, zero_pow two_ne_zero]; exact G.posEigenvalueSqSum_nonneg
  · by_cases hρ0 : G.adjSpectralRadius = 0
    · rw [hρ0, zero_pow two_ne_zero]; exact G.posEigenvalueSqSum_nonneg
    · have hρ_pos : 0 < G.adjSpectralRadius :=
        lt_of_le_of_ne G.adjSpectralRadius_nonneg (Ne.symm hρ0)
      rw [G.adjSpectralRadius_eq_adjEigenvalues_zero] at hρ_pos ⊢
      have hmem : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ∈
          Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ_pos⟩
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem

/-- If `G` has exactly one strictly positive adjacency eigenvalue, then
`G.posEigenvalueSqSum = G.adjSpectralRadius ^ 2`. -/
theorem posEigenvalueSqSum_eq_adjSpectralRadius_sq_of_card_pos_eq_one (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h1 : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1) :
    G.posEigenvalueSqSum = G.adjSpectralRadius ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
  have hcard_pos : 0 < Fintype.card V := Fin.pos i₀
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hi₀_pos : 0 < G.adjEigenvalues i₀ := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i) := by simp [hi₀]
    exact (Finset.mem_filter.mp hmem).2
  have h0_pos : 0 < G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
    lt_of_lt_of_le hi₀_pos (G.adjEigenvalues_antitone (Fin.zero_le i₀))
  have h0_mem : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ∈
      Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_pos⟩
  rw [hi₀, Finset.mem_singleton] at h0_mem
  rw [posEigenvalueSqSum_def, hi₀, Finset.sum_singleton, ← h0_mem,
    G.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- If `G` has exactly one strictly positive adjacency eigenvalue, then
`√(s^+(G)) = G.adjSpectralRadius`. -/
theorem sqrt_posEigenvalueSqSum_eq_adjSpectralRadius_of_card_pos_eq_one (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h1 : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1) :
    Real.sqrt G.posEigenvalueSqSum = G.adjSpectralRadius := by
  rw [posEigenvalueSqSum_eq_adjSpectralRadius_sq_of_card_pos_eq_one G h1,
    Real.sqrt_sq G.adjSpectralRadius_nonneg]

/-- Unconditional upper bound for clique blow-ups (without requiring `det(A(H) + I) ≠ 0`): whenever
`∀ i, 1 ≤ p i`, `s^+(H.cliqueSubst p) ≤ tr((H.cliqueSubstQuotient p)^2)`. -/
theorem posEigenvalueSqSum_cliqueSubst_le_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph ι) [DecidableRel H.Adj] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (H.cliqueSubst p).posEigenvalueSqSum ≤ ((H.cliqueSubstQuotient p) ^ 2).trace := by
  have hsum_ms :
      (H.cliqueSubst p).posEigenvalueSqSum =
        ((((H.cliqueSubst p).adjMatrix ℝ).charpoly.roots.filter (fun x ↦ 0 < x)).map
          fun x ↦ x ^ 2).sum := by
    rw [posEigenvalueSqSum_def, (H.cliqueSubst p).roots_charpoly_adjMatrix_real,
      Multiset.filter_map, Multiset.map_map]
    simp only [Function.comp_def]
    rfl
  have hfilt_rep : (Multiset.replicate ((∑ i : ι, p i) - Fintype.card ι) (-1 : ℝ)).filter
      (fun x ↦ 0 < x) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by
      rw [(Multiset.mem_replicate.mp hx).2]
      norm_num
  have hfilt :
      (((H.cliqueSubst p).adjMatrix ℝ).charpoly.roots.filter (fun x ↦ 0 < x)) =
        (H.cliqueSubstQuotient p).charpoly.roots.filter (fun x ↦ 0 < x) := by
    rw [roots_charpoly_adjMatrix_cliqueSubst H p hp, Multiset.filter_add, hfilt_rep, add_zero]
  rw [hsum_ms, hfilt, ← sum_sq_roots_charpoly_cliqueSubstQuotient H p hp]
  have hle : ((H.cliqueSubstQuotient p).charpoly.roots.filter (fun x ↦ 0 < x)).map
      (fun x ↦ x ^ 2) ≤ (H.cliqueSubstQuotient p).charpoly.roots.map (fun x ↦ x ^ 2) :=
    Multiset.map_le_map (Multiset.filter_le _ _)
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  rw [ht, Multiset.sum_add]
  have ht_nonneg : 0 ≤ t.sum := Multiset.sum_nonneg fun y hy ↦ by
    have hy' : y ∈ (H.cliqueSubstQuotient p).charpoly.roots.map (fun x ↦ x ^ 2) := by
      rw [ht]; exact Multiset.mem_add.mpr (Or.inr hy)
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy'
    exact sq_nonneg x
  linarith

end PosEigenvalueSqSum

/-! ### 5. Elphick–Wocjan Conjecture, Wilf's Bound in `cliqueNum` Form, and `n^+ ≤ 1` -/

section ElphickWocjan

private lemma iso_cliqueNum_le {A B : Type*} [Finite B]
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (f : G₁ ≃g G₂) :
    G₁.cliqueNum ≤ G₂.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G₁.exists_isNClique_cliqueNum
  have hclq : G₂.IsClique ((s.map f.toEquiv.toEmbedding : Finset B) : Set B) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact f.map_rel_iff.mpr (hs.isClique ha hb (fun hab ↦ hxy (congrArg f hab)))
  simpa [hs.card_eq] using hclq.card_le_cliqueNum

private lemma iso_cliqueNum_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum :=
  le_antisymm (iso_cliqueNum_le e) (iso_cliqueNum_le e.symm)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` **satisfies the Elphick–Wocjan inequality** (Elphick & Wocjan 2018;
Elphick, Linz & Wocjan 2024) if `√(s^+(G)) ≤ |V| · (1 - 1 / ω(G))`. -/
def SatisfiesElphickWocjan (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Real.sqrt G.posEigenvalueSqSum ≤ (Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ))

/-- Definitional unfolding of `SimpleGraph.SatisfiesElphickWocjan`. -/
theorem satisfiesElphickWocjan_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.SatisfiesElphickWocjan =
      (Real.sqrt G.posEigenvalueSqSum ≤ (Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ))) := rfl

/-- Equivalence unfolding `SimpleGraph.SatisfiesElphickWocjan`. -/
@[simp, grind =]
theorem satisfiesElphickWocjan_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.SatisfiesElphickWocjan ↔
      Real.sqrt G.posEigenvalueSqSum ≤ (Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ)) :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesElphickWocjan`. -/
theorem Iso.satisfiesElphickWocjan_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.SatisfiesElphickWocjan ↔ H.SatisfiesElphickWocjan := by
  have hpos : G.posEigenvalueSqSum = H.posEigenvalueSqSum := e.posEigenvalueSqSum_eq
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hclq : G.cliqueNum = H.cliqueNum := iso_cliqueNum_eq e
  rw [SimpleGraph.satisfiesElphickWocjan_iff G, SimpleGraph.satisfiesElphickWocjan_iff H,
    hpos, hcard, hclq]

/-- Equivalent ratio form of the Elphick–Wocjan inequality: when `0 < G.cliqueNum` and
`√(s^+(G)) < |V|`, `G.SatisfiesElphickWocjan` holds iff `|V| / (|V| - √(s^+(G))) ≤ G.cliqueNum`.
-/
theorem satisfiesElphickWocjan_iff_div_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hω : 0 < G.cliqueNum) (hlt : Real.sqrt G.posEigenvalueSqSum < (Fintype.card V : ℝ)) :
    G.SatisfiesElphickWocjan ↔
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt G.posEigenvalueSqSum) ≤
        (G.cliqueNum : ℝ) := by
  have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := Nat.cast_pos.mpr hω
  have hsub_pos : 0 < (Fintype.card V : ℝ) - Real.sqrt G.posEigenvalueSqSum := sub_pos.mpr hlt
  rw [satisfiesElphickWocjan_iff, div_le_iff₀ hsub_pos]
  constructor
  · intro h
    have h1 : (Fintype.card V : ℝ) / (G.cliqueNum : ℝ) ≤
        (Fintype.card V : ℝ) - Real.sqrt G.posEigenvalueSqSum := by
      have hmul : (Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ)) =
          (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (G.cliqueNum : ℝ) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hω_pos.le
    rw [mul_div_cancel₀ _ hω_pos.ne'] at h2
    exact h2
  · intro h
    have h1 : (Fintype.card V : ℝ) / (G.cliqueNum : ℝ) ≤
        (Fintype.card V : ℝ) - Real.sqrt G.posEigenvalueSqSum := by
      rw [div_le_iff₀ hω_pos]; linarith
    have hmul : (Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ)) =
        (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (G.cliqueNum : ℝ) := by ring
    linarith

/-- Sufficient squared-sum criterion for `SimpleGraph.SatisfiesElphickWocjan`: if
`G.posEigenvalueSqSum ≤ ((Fintype.card V : ℝ) * (1 - 1 / G.cliqueNum)) ^ 2` and `1 ≤ G.cliqueNum`,
then `G.SatisfiesElphickWocjan`. -/
theorem satisfiesElphickWocjan_of_posEigenvalueSqSum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hω : 1 ≤ G.cliqueNum)
    (hsq : G.posEigenvalueSqSum ≤ ((Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ))) ^ 2) :
    G.SatisfiesElphickWocjan := by
  have hω1 : (1 : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hω
  have hrhs_nn : 0 ≤ (Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hω1))
  rw [satisfiesElphickWocjan_iff]
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq⟩

/-- The **Elphick–Wocjan conjecture** (Elphick & Wocjan 2018; Elphick, Linz & Wocjan 2024): every
nonempty finite simple graph satisfies `√(s^+(G)) ≤ |V| · (1 - 1 / ω(G))`. -/
def ElphickWocjanConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n → G.SatisfiesElphickWocjan

/-- Definitional unfolding of `SimpleGraph.ElphickWocjanConjecture`. -/
theorem elphickWocjanConjecture_def :
    ElphickWocjanConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ n → G.SatisfiesElphickWocjan) := rfl

/-- Equivalence unfolding `SimpleGraph.ElphickWocjanConjecture`. -/
@[simp, grind =]
theorem elphickWocjanConjecture_iff :
    ElphickWocjanConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ n → G.SatisfiesElphickWocjan := Iff.rfl

omit [DecidableEq V] in
/-- **Wilf's spectral clique-number inequality (1986)** in `cliqueNum` form: for every nonempty
finite simple graph `G`, `G.adjSpectralRadius ≤ |V| · (1 - 1 / ω(G))`. -/
theorem adjSpectralRadius_le_card_mul_one_sub_inv_cliqueNum [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (Fintype.card V : ℝ) * (1 - 1 / (G.cliqueNum : ℝ)) := by
  have hω_pos : 1 ≤ G.cliqueNum := Nat.one_le_iff_ne_zero.mpr G.cliqueNum_ne_zero_of_finite
  have hcf : G.CliqueFree (G.cliqueNum + 1) := fun s hs ↦ by
    have hle := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq] at hle
    omega
  simpa [mul_comm] using hcf.adjSpectralRadius_le_one_sub_inv_mul_card hω_pos

/-- Every nonempty finite simple graph with at most one strictly positive adjacency eigenvalue
satisfies the Elphick–Wocjan inequality. -/
theorem satisfiesElphickWocjan_of_card_pos_adjEigenvalues_le_one [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h1 : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card ≤ 1) :
    G.SatisfiesElphickWocjan := by
  rw [satisfiesElphickWocjan_iff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | heq1
  · have hemp : Finset.univ.filter (fun i ↦ 0 < G.adjEigenvalues i) = ∅ :=
      Finset.card_eq_zero.mp h0
    have hs0 : G.posEigenvalueSqSum = 0 := by rw [posEigenvalueSqSum_def, hemp, Finset.sum_empty]
    rw [hs0, Real.sqrt_zero]
    have hω : (1 : ℝ) ≤ (G.cliqueNum : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr G.cliqueNum_ne_zero_of_finite
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hω))
  · rw [sqrt_posEigenvalueSqSum_eq_adjSpectralRadius_of_card_pos_eq_one G heq1]
    exact G.adjSpectralRadius_le_card_mul_one_sub_inv_cliqueNum

end ElphickWocjan

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete witness: the clique blow-up `cliqueSubst (⊤ : SimpleGraph (Fin 2)) ![2, 3]`
(isomorphic to `K_5`) has adjacency characteristic polynomial `(X - 4) * (X + 1) ^ 4`. -/
theorem charpoly_adjMatrix_cliqueSubst_top_fin_two_two_three :
    (((⊤ : SimpleGraph (Fin 2)).cliqueSubst ![2, 3]).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (4 : ℝ)) * (Polynomial.X + (1 : ℝ[X])) ^ 4 := by
  have hp : ∀ i : Fin 2, 1 ≤ (![2, 3] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  rw [charpoly_adjMatrix_cliqueSubst (⊤ : SimpleGraph (Fin 2)) ![2, 3] hp]
  have hQ : ((⊤ : SimpleGraph (Fin 2)).cliqueSubstQuotient ![2, 3]).charpoly =
      (Polynomial.X - Polynomial.C (4 : ℝ)) * (Polynomial.X + (1 : ℝ[X])) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h00 : (⊤ : SimpleGraph (Fin 2)).cliqueSubstQuotient ![2, 3] 0 0 = 1 := by
      simp [cliqueSubstQuotient_apply]
    have h11 : (⊤ : SimpleGraph (Fin 2)).cliqueSubstQuotient ![2, 3] 1 1 = 2 := by
      simp [cliqueSubstQuotient_apply]
    have h01 : (⊤ : SimpleGraph (Fin 2)).cliqueSubstQuotient ![2, 3] 0 1 = 3 := by
      simp [cliqueSubstQuotient_apply]
    have h10 : (⊤ : SimpleGraph (Fin 2)).cliqueSubstQuotient ![2, 3] 1 0 = 2 := by
      simp [cliqueSubstQuotient_apply]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, zero_ne_one,
      not_false_eq_true, one_ne_zero, h00, h11, h01, h10, map_one, map_ofNat]
    ring
  have hexp : (∑ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) - Fintype.card (Fin 2) = 3 := by decide
  rw [hQ, hexp]; ring

/-- Concrete witness: the clique number of `cliqueSubst (⊤ : SimpleGraph (Fin 2)) ![2, 3]` is
`5`. -/
theorem cliqueNum_cliqueSubst_top_fin_two_two_three :
    ((⊤ : SimpleGraph (Fin 2)).cliqueSubst ![2, 3]).cliqueNum = 5 := by
  apply le_antisymm
  · rw [cliqueNum_cliqueSubst_le_iff]
    intro s _
    calc
      ∑ i ∈ s, (![2, 3] : Fin 2 → ℕ) i
          ≤ ∑ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 5 := by decide
  · rw [le_cliqueNum_cliqueSubst_iff]
    refine ⟨Finset.univ, by simp [IsClique], by decide⟩

/-- Concrete witness: `cliqueSubst (⊤ : SimpleGraph (Fin 2)) ![2, 3]` satisfies the
Elphick–Wocjan inequality (`√16 = 4 ≤ 5 * (1 - 1/5) = 4`, sharp equality). -/
theorem satisfiesElphickWocjan_cliqueSubst_top_fin_two_two_three :
    ((⊤ : SimpleGraph (Fin 2)).cliqueSubst ![2, 3]).SatisfiesElphickWocjan := by
  have : Nonempty (Σ i : Fin 2, Fin ((![2, 3] : Fin 2 → ℕ) i)) := ⟨⟨0, ⟨0, by decide⟩⟩⟩
  apply satisfiesElphickWocjan_of_card_pos_adjEigenvalues_le_one
  have hroots : (((⊤ : SimpleGraph (Fin 2)).cliqueSubst ![2, 3]).adjMatrix ℝ).charpoly.roots =
      (4 : ℝ) ::ₘ Multiset.replicate 4 (-1 : ℝ) := by
    rw [charpoly_adjMatrix_cliqueSubst_top_fin_two_two_three]
    have h1 : (Polynomial.X - Polynomial.C (4 : ℝ)) ≠ 0 := (Polynomial.monic_X_sub_C 4).ne_zero
    have h2 : (Polynomial.X + (1 : ℝ[X])) ^ 4 ≠ 0 :=
      ((Polynomial.monic_X_add_C (1 : ℝ)).pow 4).ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
      show Polynomial.X + (1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) by simp,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.singleton_add]
  have hcard :
      (Finset.univ.filter fun i ↦
        0 < ((⊤ : SimpleGraph (Fin 2)).cliqueSubst ![2, 3]).adjEigenvalues i).card =
      ((((⊤ : SimpleGraph (Fin 2)).cliqueSubst ![2, 3]).adjMatrix ℝ).charpoly.roots.filter
        fun x ↦ 0 < x).card := by
    rw [((⊤ : SimpleGraph (Fin 2)).cliqueSubst ![2, 3]).roots_charpoly_adjMatrix_real,
      Multiset.filter_map, Multiset.card_map]; rfl
  rw [hcard, hroots, Multiset.filter_cons_of_pos _ (by norm_num : (0 : ℝ) < 4),
    Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; norm_num)]
  simp

/-- Concrete witness: the complete tripartite graph `K_{2, 1, 1}`
(`completeMultipartiteGraphFin ![2, 1, 1]`) satisfies the Elphick–Wocjan inequality via
`satisfiesElphickWocjan_of_card_pos_adjEigenvalues_le_one` and Smith's theorem
(`card_pos_adjEigenvalues_completeMultipartiteGraphFin`). -/
theorem satisfiesElphickWocjan_completeMultipartiteGraphFin_two_one_one :
    (completeMultipartiteGraphFin ![2, 1, 1]).SatisfiesElphickWocjan := by
  have : Nonempty (Σ i : Fin 3, Fin ((![2, 1, 1] : Fin 3 → ℕ) i)) := ⟨⟨0, ⟨0, by decide⟩⟩⟩
  apply satisfiesElphickWocjan_of_card_pos_adjEigenvalues_le_one
  have hp : ∀ i : Fin 3, 1 ≤ (![2, 1, 1] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  rw [card_pos_adjEigenvalues_completeMultipartiteGraphFin (r := 3) (by omega) hp]

end Witnesses

end SimpleGraph
