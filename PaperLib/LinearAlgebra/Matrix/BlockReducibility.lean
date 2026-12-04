module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Data.Matrix.SupportGraph

/-!
# Matrix Support Digraphs, Cogredient and Two-Sided Reducibility, and Block Backsolve

This module develops foundational combinatorics and block-elimination algebra for general matrices
over arbitrary types and rings, building on `Digraph` (`PaperLib.Combinatorics.Digraph`),
`TauCeti`'s bipartite `Matrix.supportGraph`, `Equiv.Perm.permMatrix`, and
`PaperLib.LinearAlgebra.Matrix.BlockTriangularRank`:

1. **Directed support graph (`Matrix.nonzeroSupportDigraph`) and bipartite `supportGraph`
   bridges**: defines `M.nonzeroSupportDigraph : Digraph ι` with `Adj i j ↔ M i j ≠ 0`, proves
   transpose reversal, `Digraph.mapEquiv` equivariance under `submatrix`/`reindex`, `fromBlocks`
   adjacency laws, and exact inequalities, identities, and strong-connectivity bridges linking
   `TauCeti`'s bipartite `B.supportGraph` on `m ⊕ n` with
   `(fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph`.
2. **Cogredient (symmetric-permutation) reducibility**: defines `Matrix.IsCogredientReducible` and
   `Matrix.IsCogredientIrreducible`, proves boundary behavior for empty and singleton index types,
   strong-connectivity characterization for `2 ≤ Fintype.card ι`, transpose and reindex invariance,
   and exact equivalence with simultaneous permutation-matrix reduction to block lower-triangular
   form `p.permMatrix R * M * (p.permMatrix R)ᵀ`.
3. **Two-sided (unsymmetric-permutation) reducibility**: defines `Matrix.IsTwoSidedReducible` and
   `Matrix.IsTwoSidedIrreducible`, proves transpose and two-sided reindex invariance, permutation
   `p.permMatrix R * M * q.permMatrix R` equivalence on `Fin n`, the `Finset`-pair Hall-obstruction
   characterization, the implication `IsCogredientReducible → IsTwoSidedReducible` for
   `2 ≤ Fintype.card ι`, and exact equivalence when all diagonal entries are nonzero.
4. **Block-lower-triangular forward backsolve**: recursively constructs `Matrix.blockLowerBacksolve`
   for sigma-indexed block-lower-triangular matrices with unit diagonal blocks over a commutative
   ring, proves `ofSigmaBlocks M *ᵥ Sigma.uncurry X = Sigma.uncurry B` and existence-uniqueness
   for both `ofSigmaBlocks` and fibered `IsLowerBlockTriangularBy`.
5. **Concrete `ℚ` witnesses**: explicit non-vacuity and hypothesis-sharpness witnesses separating
   cogredient and two-sided reducibility and verifying `blockLowerBacksolve`.

## Main declarations

- **Support graphs**: `Matrix.nonzeroSupportDigraph` (`_def`, `_adj`, `_zero`, `_transpose`,
  `_submatrix_equiv`, `_reindex`, `_fromBlocks_*`), `Matrix.supportGraph` / `fromBlocks` bridges
  (`Matrix.supportGraph_adj_inl_inr_iff_nonzeroSupportDigraph_fromBlocks`,
  `Matrix.supportGraph_adj_inr_inl_iff_nonzeroSupportDigraph_fromBlocks`,
  `Matrix.nonzeroSupportDigraph_fromBlocks_zero_transpose_eq`,
  `Matrix.toDigraph_supportGraph_mapEquiv_le_nonzeroSupportDigraph_fromBlocks`,
  `Matrix.nonzeroSupportDigraph_fromBlocks_zero_eq`,
  `Matrix.toDigraph_supportGraph_le_nonzeroSupportDigraph_fromBlocks`,
  `Matrix.isStronglyConnected_nonzeroSupportDigraph_fromBlocks_of_preconnected`,
  `Matrix.isStronglyConnected_nonzeroSupportDigraph_fromBlocks_zero_iff`,
  `Matrix.isStronglyConnected_nonzeroSupportDigraph_fromBlocks_zero_iff_connected`).
- **Cogredient reducibility**: `Matrix.IsCogredientReducible` (`_def`, `_iff`),
  `Matrix.IsCogredientIrreducible` (`_def`, `_iff`),
  `Matrix.isCogredientReducible_iff_not_isStronglyConnected_nonzeroSupportDigraph`,
  `Matrix.isCogredientIrreducible_iff_isStronglyConnected_nonzeroSupportDigraph`,
  `Matrix.isCogredientReducible_transpose_iff`, `Matrix.isCogredientIrreducible_transpose_iff`,
  `Matrix.isCogredientReducible_submatrix_equiv_iff`,
  `Matrix.isCogredientIrreducible_submatrix_equiv_iff`,
  `Matrix.isCogredientReducible_iff_exists_equiv_fin`,
  `Matrix.isCogredientReducible_fin_iff_exists_permMatrix`.
- **Two-sided reducibility**: `Matrix.IsTwoSidedReducible` (`_def`, `_iff`),
  `Matrix.IsTwoSidedIrreducible` (`_def`, `_iff`),
  `Matrix.isTwoSidedReducible_iff_exists_finset_pair`, `Matrix.isTwoSidedReducible_transpose_iff`,
  `Matrix.isTwoSidedIrreducible_transpose_iff`, `Matrix.isTwoSidedReducible_submatrix_equiv_iff`,
  `Matrix.isTwoSidedIrreducible_submatrix_equiv_iff`,
  `Matrix.isTwoSidedReducible_fin_iff_exists_permMatrix`,
  `Matrix.IsCogredientReducible.isTwoSidedReducible`,
  `Matrix.isTwoSidedReducible_iff_isCogredientReducible_of_diag_ne_zero`,
  `Matrix.isTwoSidedIrreducible_iff_isCogredientIrreducible_of_diag_ne_zero`.
- **Forward backsolve & witnesses**: `Matrix.blockLowerBacksolve` (`_def`, `_apply`),
  `Matrix.ofSigmaBlocks_mulVec_blockLowerBacksolve`,
  `Matrix.eq_sigmaUncurry_blockLowerBacksolve_of_mulVec_eq`,
  `Matrix.existsUnique_mulVec_of_lowerBlockTriangular`,
  `Matrix.IsLowerBlockTriangularBy.existsUnique_mulVec`,
  `Matrix.exists_isTwoSidedReducible_and_isCogredientIrreducible_rat`,
  `Matrix.exists_isCogredientReducible_card_one_not_isTwoSidedReducible_rat`,
  `Matrix.exists_isTwoSidedIrreducible_rat`, `Matrix.blockLowerBacksolve_fin_two_witness`.
-/

public section

namespace Matrix

/-! ### 1. Directed support graph and bipartite `supportGraph` bridges -/

section NonzeroDigraph

section Square

variable {ι κ R : Type*} [Zero R]

/-- The directed support graph of a square matrix `M`, with an arc `i → j` iff `M i j ≠ 0`. -/
def nonzeroSupportDigraph (M : Matrix ι ι R) : Digraph ι where Adj i j := M i j ≠ 0

/-- Definitional unfolding of `Matrix.nonzeroSupportDigraph`. -/
lemma nonzeroSupportDigraph_def (M : Matrix ι ι R) :
    M.nonzeroSupportDigraph = ⟨fun i j ↦ M i j ≠ 0⟩ := by
  ext i j; rfl

/-- Adjacency in `M.nonzeroSupportDigraph` is entrywise nonvanishing `M i j ≠ 0`. -/
@[simp, grind =]
theorem nonzeroSupportDigraph_adj (M : Matrix ι ι R) (i j : ι) :
    M.nonzeroSupportDigraph.Adj i j ↔ M i j ≠ 0 := Iff.rfl

/-- The directed support graph of the zero matrix is the empty digraph `⊥`. -/
@[simp]
theorem nonzeroSupportDigraph_zero : (0 : Matrix ι ι R).nonzeroSupportDigraph = ⊥ := by
  ext i j; simp

/-- The directed support graph of `Mᵀ` is the arc-reversed converse of `M.nonzeroSupportDigraph`. -/
@[simp]
theorem nonzeroSupportDigraph_transpose (M : Matrix ι ι R) :
    Mᵀ.nonzeroSupportDigraph = M.nonzeroSupportDigraph.reverse := by
  ext i j; simp

/-- Principal reindexing along `e : κ ≃ ι` maps `M.nonzeroSupportDigraph` along `e.symm`. -/
theorem nonzeroSupportDigraph_submatrix_equiv (M : Matrix ι ι R) (e : κ ≃ ι) :
    (M.submatrix e e).nonzeroSupportDigraph = M.nonzeroSupportDigraph.mapEquiv e.symm := by
      ext i j; simp

/-- Reindexing `M` along `e : ι ≃ κ` pushes `M.nonzeroSupportDigraph` forward along `e`. -/
theorem nonzeroSupportDigraph_reindex (M : Matrix ι ι R) (e : ι ≃ κ) :
    (M.reindex e e).nonzeroSupportDigraph = M.nonzeroSupportDigraph.mapEquiv e := by ext i j; simp

end Square

section FromBlocks

variable {m n R : Type*} [Zero R]

/-- Off-diagonal `(inl i, inr j)` adjacency in `fromBlocks D₁ B₁₂ B₂₁ D₂`. -/
theorem nonzeroSupportDigraph_fromBlocks_inl_inr (D₁ : Matrix m m R) (B₁₂ : Matrix m n R)
    (B₂₁ : Matrix n m R) (D₂ : Matrix n n R) (i : m) (j : n) :
    (fromBlocks D₁ B₁₂ B₂₁ D₂).nonzeroSupportDigraph.Adj (.inl i) (.inr j) ↔ B₁₂ i j ≠ 0 :=
  Iff.rfl

/-- Off-diagonal `(inr j, inl i)` adjacency in `fromBlocks D₁ B₁₂ B₂₁ D₂`. -/
theorem nonzeroSupportDigraph_fromBlocks_inr_inl (D₁ : Matrix m m R) (B₁₂ : Matrix m n R)
    (B₂₁ : Matrix n m R) (D₂ : Matrix n n R) (j : n) (i : m) :
    (fromBlocks D₁ B₁₂ B₂₁ D₂).nonzeroSupportDigraph.Adj (.inr j) (.inl i) ↔ B₂₁ j i ≠ 0 :=
  Iff.rfl

/-- Diagonal-block `(inl i₁, inl i₂)` adjacency in `fromBlocks D₁ B₁₂ B₂₁ D₂`. -/
theorem nonzeroSupportDigraph_fromBlocks_inl_inl (D₁ : Matrix m m R) (B₁₂ : Matrix m n R)
    (B₂₁ : Matrix n m R) (D₂ : Matrix n n R) (i₁ i₂ : m) :
    (fromBlocks D₁ B₁₂ B₂₁ D₂).nonzeroSupportDigraph.Adj (.inl i₁) (.inl i₂) ↔ D₁ i₁ i₂ ≠ 0 :=
  Iff.rfl

/-- Diagonal-block `(inr j₁, inr j₂)` adjacency in `fromBlocks D₁ B₁₂ B₂₁ D₂`. -/
theorem nonzeroSupportDigraph_fromBlocks_inr_inr (D₁ : Matrix m m R) (B₁₂ : Matrix m n R)
    (B₂₁ : Matrix n m R) (D₂ : Matrix n n R) (j₁ j₂ : n) :
    (fromBlocks D₁ B₁₂ B₂₁ D₂).nonzeroSupportDigraph.Adj (.inr j₁) (.inr j₂) ↔ D₂ j₁ j₂ ≠ 0 :=
  Iff.rfl

/-- Row-to-column edges in `B.supportGraph` match `(inr i, inl j)` arcs in
`(fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph`. -/
theorem supportGraph_adj_inl_inr_iff_nonzeroSupportDigraph_fromBlocks (D₁ : Matrix n n R)
    (B : Matrix m n R) (D₂ : Matrix m m R) (i : m) (j : n) :
    B.supportGraph.Adj (.inl i) (.inr j) ↔
      (fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph.Adj (.inr i) (.inl j) := by
  rw [supportGraph_adj_inl_inr, nonzeroSupportDigraph_fromBlocks_inr_inl]

/-- Column-to-row edges in `B.supportGraph` match `(inl j, inr i)` arcs in
`(fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph`. -/
theorem supportGraph_adj_inr_inl_iff_nonzeroSupportDigraph_fromBlocks (D₁ : Matrix n n R)
    (B : Matrix m n R) (D₂ : Matrix m m R) (j : n) (i : m) :
    B.supportGraph.Adj (.inr j) (.inl i) ↔
      (fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph.Adj (.inl j) (.inr i) := by
  rw [supportGraph_adj_inr_inl, nonzeroSupportDigraph_fromBlocks_inl_inr, transpose_apply]

/-- For zero diagonal blocks, `(fromBlocks 0 Bᵀ B 0).nonzeroSupportDigraph` is the pushforward of
`B.supportGraph.toDigraph` along `Equiv.sumComm m n`. -/
theorem nonzeroSupportDigraph_fromBlocks_zero_transpose_eq (B : Matrix m n R) :
    (fromBlocks (0 : Matrix n n R) Bᵀ B (0 : Matrix m m R)).nonzeroSupportDigraph =
      B.supportGraph.toDigraph.mapEquiv (Equiv.sumComm m n) := by
  ext u v; rcases u with j₁ | i₁ <;> rcases v with j₂ | i₂ <;> simp

/-- Pushing `B.supportGraph.toDigraph` forward along `Equiv.sumComm m n` yields a spanning
subdigraph of `(fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph`. -/
theorem toDigraph_supportGraph_mapEquiv_le_nonzeroSupportDigraph_fromBlocks (D₁ : Matrix n n R)
    (B : Matrix m n R) (D₂ : Matrix m m R) :
    B.supportGraph.toDigraph.mapEquiv (Equiv.sumComm m n) ≤
      (fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph := by
  intro u v huv; rcases u with j₁ | i₁ <;> rcases v with j₂ | i₂ <;> simp_all

/-- For zero diagonal blocks ordered as `(m ⊕ n)`, `(fromBlocks 0 B Bᵀ 0).nonzeroSupportDigraph`
equals `B.supportGraph.toDigraph`. -/
theorem nonzeroSupportDigraph_fromBlocks_zero_eq (B : Matrix m n R) :
    (fromBlocks (0 : Matrix m m R) B Bᵀ (0 : Matrix n n R)).nonzeroSupportDigraph =
      B.supportGraph.toDigraph := by
  ext u v; rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂ <;> simp

/-- `B.supportGraph.toDigraph` is a spanning subdigraph of
`(fromBlocks D₁ B Bᵀ D₂).nonzeroSupportDigraph`. -/
theorem toDigraph_supportGraph_le_nonzeroSupportDigraph_fromBlocks (D₁ : Matrix m m R)
    (B : Matrix m n R) (D₂ : Matrix n n R) :
    B.supportGraph.toDigraph ≤ (fromBlocks D₁ B Bᵀ D₂).nonzeroSupportDigraph := by
  intro u v huv; rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂ <;> simp_all

private theorem toDigraph_isStronglyConnected_iff_preconnected {V : Type*} (G : SimpleGraph V) :
    G.toDigraph.IsStronglyConnected ↔ G.Preconnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  refine forall₂_congr fun u v ↦ ?_
  rw [G.reachable_iff_reflTransGen]; rfl

/-- If `B.supportGraph` is preconnected, then `(fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph` is
strongly connected for all diagonal blocks `D₁`, `D₂`. -/
theorem isStronglyConnected_nonzeroSupportDigraph_fromBlocks_of_preconnected {B : Matrix m n R}
    (hB : B.supportGraph.Preconnected) (D₁ : Matrix n n R) (D₂ : Matrix m m R) :
    (fromBlocks D₁ Bᵀ B D₂).nonzeroSupportDigraph.IsStronglyConnected := by
  have hsc : (B.supportGraph.toDigraph.mapEquiv (Equiv.sumComm m n)).IsStronglyConnected :=
    Digraph.isStronglyConnected_mapEquiv_iff.mpr
      ((toDigraph_isStronglyConnected_iff_preconnected B.supportGraph).mpr hB)
  exact hsc.mono (toDigraph_supportGraph_mapEquiv_le_nonzeroSupportDigraph_fromBlocks D₁ B D₂)

/-- `(fromBlocks 0 Bᵀ B 0).nonzeroSupportDigraph` is strongly connected iff `B.supportGraph` is
preconnected. -/
theorem isStronglyConnected_nonzeroSupportDigraph_fromBlocks_zero_iff (B : Matrix m n R) :
    (fromBlocks (0 : Matrix n n R) Bᵀ B
        (0 : Matrix m m R)).nonzeroSupportDigraph.IsStronglyConnected
      ↔ B.supportGraph.Preconnected := by
  rw [nonzeroSupportDigraph_fromBlocks_zero_transpose_eq,
    Digraph.isStronglyConnected_mapEquiv_iff, toDigraph_isStronglyConnected_iff_preconnected]

/-- On a nonempty sum type `m ⊕ n`, `(fromBlocks 0 Bᵀ B 0).nonzeroSupportDigraph` is strongly
connected iff `B.supportGraph` is connected. -/
theorem isStronglyConnected_nonzeroSupportDigraph_fromBlocks_zero_iff_connected [Nonempty (m ⊕ n)]
    (B : Matrix m n R) :
    (fromBlocks (0 : Matrix n n R) Bᵀ B
        (0 : Matrix m m R)).nonzeroSupportDigraph.IsStronglyConnected
      ↔ B.supportGraph.Connected := by
  rw [isStronglyConnected_nonzeroSupportDigraph_fromBlocks_zero_iff, SimpleGraph.connected_iff]
  exact ⟨fun h ↦ ⟨h, ‹_›⟩, And.left⟩

end FromBlocks

end NonzeroDigraph

/-! ### 2. Finset-to-Fin equivalence helpers -/

section Helpers

private noncomputable def equivFinSumOfFinset {ι : Type*} [Fintype ι] (s : Finset ι) :
    ι ≃ Fin s.card ⊕ Fin (Fintype.card ι - s.card) := by
  classical
  let e₁ : {x : ι // x ∈ s} ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
  let e₂ : {x : ι // x ∈ sᶜ} ≃ Fin (Fintype.card ι - s.card) :=
    Fintype.equivFinOfCardEq (by simp)
  exact
    { toFun := fun x ↦
        if hx : x ∈ s then .inl (e₁ ⟨x, hx⟩) else .inr (e₂ ⟨x, Finset.mem_compl.mpr hx⟩)
      invFun := Sum.elim (fun a ↦ (e₁.symm a).1) (fun b ↦ (e₂.symm b).1)
      left_inv := fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
      right_inv := fun z ↦ by
        rcases z with a | b
        · simp [(e₁.symm a).2]
        · simp [Finset.mem_compl.mp (e₂.symm b).2] }

private def equivFinAddSub {ι : Type*} [Fintype ι] (s : Finset ι) :
    Fin s.card ⊕ Fin (Fintype.card ι - s.card) ≃ Fin (Fintype.card ι) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Finset.card_le_univ s)))

private noncomputable def equivFinOfFinset {ι : Type*} [Fintype ι] (s : Finset ι) :
    ι ≃ Fin (Fintype.card ι) :=
  (equivFinSumOfFinset s).trans (equivFinAddSub s)

private lemma equivFinSumOfFinset_symm_inl_mem {ι : Type*} [Fintype ι] (s : Finset ι)
    (a : Fin s.card) : (equivFinSumOfFinset s).symm (.inl a) ∈ s := by
  classical
  let e₁ : {x : ι // x ∈ s} ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
  exact (e₁.symm a).2

private lemma equivFinSumOfFinset_symm_inr_notMem {ι : Type*} [Fintype ι] (s : Finset ι)
    (b : Fin (Fintype.card ι - s.card)) : (equivFinSumOfFinset s).symm (.inr b) ∉ s := by
  classical
  let e₂ : {x : ι // x ∈ sᶜ} ≃ Fin (Fintype.card ι - s.card) :=
    Fintype.equivFinOfCardEq (by simp)
  exact Finset.mem_compl.mp (e₂.symm b).2

private lemma mem_of_equivFinOfFinset_symm_lt {ι : Type*} [Fintype ι] (s : Finset ι)
    {i : Fin (Fintype.card ι)} (hi : (i : ℕ) < s.card) :
    (equivFinOfFinset s).symm i ∈ s := by
  rcases h : (equivFinAddSub s).symm i with a | b
  · have heq : (equivFinOfFinset s).symm i = (equivFinSumOfFinset s).symm (.inl a) := by
      simp [equivFinOfFinset, h]
    exact heq ▸ equivFinSumOfFinset_symm_inl_mem s a
  · have hi_eq : i = equivFinAddSub s (.inr b) := (Equiv.symm_apply_eq _).mp h
    have hi_val : (i : ℕ) = s.card + b.1 := by
      simpa [equivFinAddSub] using congrArg Fin.val hi_eq
    omega

private lemma notMem_of_le_equivFinOfFinset_symm {ι : Type*} [Fintype ι] (s : Finset ι)
    {j : Fin (Fintype.card ι)} (hj : s.card ≤ (j : ℕ)) :
    (equivFinOfFinset s).symm j ∉ s := by
  rcases h : (equivFinAddSub s).symm j with a | b
  · have hj_eq : j = equivFinAddSub s (.inl a) := (Equiv.symm_apply_eq _).mp h
    have hj_val : (j : ℕ) = a.1 := by
      simpa [equivFinAddSub] using congrArg Fin.val hj_eq
    omega
  · have heq : (equivFinOfFinset s).symm j = (equivFinSumOfFinset s).symm (.inr b) := by
      simp [equivFinOfFinset, h]
    exact heq ▸ equivFinSumOfFinset_symm_inr_notMem s b

private lemma card_filter_lt_eq {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (Finset.univ.filter fun x : ι ↦ (e x : ℕ) < k).card = k := by
  classical
  conv_rhs => rw [← Fintype.card_fin k]
  refine Finset.card_bij (fun x hx ↦ (⟨(e x : ℕ), (Finset.mem_filter.mp hx).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.injective (Fin.ext (Fin.mk.inj h)))
    (fun i _ ↦ ⟨e.symm ⟨i.1, lt_of_lt_of_le i.2 hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)

private lemma card_filter_le_eq {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (Finset.univ.filter fun x : ι ↦ k ≤ (e x : ℕ)).card = Fintype.card ι - k := by
  classical
  have hcompl : (Finset.univ.filter fun x : ι ↦ k ≤ (e x : ℕ)) =
      (Finset.univ.filter fun x : ι ↦ (e x : ℕ) < k)ᶜ := by
    ext x; simp [not_lt]
  rw [hcompl, Finset.card_compl, card_filter_lt_eq e hk]

end Helpers

/-! ### 3. Cogredient (symmetric-permutation) reducibility -/

section CogredientReducible

section Basic

variable {ι κ R : Type*} [Fintype ι] [Zero R]

/-- A finite square matrix `M : Matrix ι ι R` is **cogredient reducible** if either `M` is `1 × 1`
and zero (`Fintype.card ι = 1 ∧ M = 0`), or there exists a nonempty proper subset `I : Set ι` with
`M i j = 0` for all `i ∈ I` and `j ∉ I`. -/
def IsCogredientReducible (M : Matrix ι ι R) : Prop :=
  (Fintype.card ι = 1 ∧ M = 0) ∨
    ∃ I : Set ι, I.Nonempty ∧ I ≠ Set.univ ∧ ∀ i ∈ I, ∀ j ∉ I, M i j = 0

/-- Definitional unfolding of `Matrix.IsCogredientReducible`. -/
lemma isCogredientReducible_def (M : Matrix ι ι R) :
    M.IsCogredientReducible =
      ((Fintype.card ι = 1 ∧ M = 0) ∨
        ∃ I : Set ι, I.Nonempty ∧ I ≠ Set.univ ∧ ∀ i ∈ I, ∀ j ∉ I, M i j = 0) :=
  propext Iff.rfl

/-- Characterization of `Matrix.IsCogredientReducible`. -/
@[grind =]
theorem isCogredientReducible_iff {M : Matrix ι ι R} :
    M.IsCogredientReducible ↔
      (Fintype.card ι = 1 ∧ M = 0) ∨
        ∃ I : Set ι, I.Nonempty ∧ I ≠ Set.univ ∧ ∀ i ∈ I, ∀ j ∉ I, M i j = 0 := Iff.rfl

/-- A finite square matrix `M` is **cogredient irreducible** if it is not cogredient reducible. -/
def IsCogredientIrreducible (M : Matrix ι ι R) : Prop := ¬ M.IsCogredientReducible

/-- Definitional unfolding of `Matrix.IsCogredientIrreducible`. -/
lemma isCogredientIrreducible_def (M : Matrix ι ι R) :
    M.IsCogredientIrreducible = ¬ M.IsCogredientReducible := propext Iff.rfl

/-- `M` is cogredient irreducible iff `¬ M.IsCogredientReducible`. -/
@[simp, grind =]
theorem isCogredientIrreducible_iff {M : Matrix ι ι R} :
    M.IsCogredientIrreducible ↔ ¬ M.IsCogredientReducible := Iff.rfl

/-- A cogredient-irreducible matrix is not cogredient reducible. -/
theorem IsCogredientIrreducible.not_isCogredientReducible {M : Matrix ι ι R}
    (h : M.IsCogredientIrreducible) : ¬ M.IsCogredientReducible := h

/-- On an empty index type, no matrix is cogredient reducible. -/
@[simp]
theorem not_isCogredientReducible_of_isEmpty [IsEmpty ι] (M : Matrix ι ι R) :
    ¬ M.IsCogredientReducible := by
  rintro (⟨h1, _⟩ | ⟨_, ⟨i, _⟩, _⟩)
  · simp at h1
  · exact IsEmpty.elim ‹IsEmpty ι› i

/-- On an empty index type, every matrix is cogredient irreducible. -/
theorem isCogredientIrreducible_of_isEmpty [IsEmpty ι] (M : Matrix ι ι R) :
    M.IsCogredientIrreducible := not_isCogredientReducible_of_isEmpty M

/-- When `Fintype.card ι = 1`, `M` is cogredient reducible iff `M = 0`. -/
theorem isCogredientReducible_card_eq_one_iff (hcard : Fintype.card ι = 1) (M : Matrix ι ι R) :
    M.IsCogredientReducible ↔ M = 0 := by
  refine ⟨?_, fun h ↦ Or.inl ⟨hcard, h⟩⟩
  rintro (⟨_, hM⟩ | ⟨I, ⟨i, hi⟩, hne, _⟩)
  · exact hM
  · exfalso; have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact hne (Set.eq_univ_iff_forall.mpr fun j ↦ Subsingleton.elim i j ▸ hi)

/-- When `2 ≤ Fintype.card ι`, cogredient reducibility yields a proper nonempty cut `I` with
vanishing outgoing entries `M i j = 0` for `i ∈ I`, `j ∉ I`. -/
theorem IsCogredientReducible.exists_mem_notMem_of_two_le {M : Matrix ι ι R}
    (hcard : 2 ≤ Fintype.card ι) (hM : M.IsCogredientReducible) :
    ∃ I : Set ι, I.Nonempty ∧ I ≠ Set.univ ∧ ∀ i ∈ I, ∀ j ∉ I, M i j = 0 := by
  rcases hM with ⟨h1, _⟩ | hI
  · omega
  · exact hI

/-- The zero matrix on any nonempty finite index type is cogredient reducible. -/
theorem isCogredientReducible_zero [Nonempty ι] : (0 : Matrix ι ι R).IsCogredientReducible := by
  by_cases hcard : Fintype.card ι = 1
  · exact Or.inl ⟨hcard, rfl⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have htwo : 2 ≤ Fintype.card ι := by have hpos := Fintype.card_pos (α := ι); omega
    refine Or.inr ⟨{i₀}, ⟨i₀, rfl⟩, fun huniv ↦ ?_, fun _ _ _ _ ↦ rfl⟩
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp htwo
    have ha : a ∈ ({i₀} : Set ι) := huniv ▸ Set.mem_univ a
    have hb : b ∈ ({i₀} : Set ι) := huniv ▸ Set.mem_univ b
    exact hab (ha.trans hb.symm)

/-- In a cogredient-irreducible matrix, every proper nonempty subset `I` has an outgoing nonzero
entry `M i j ≠ 0` with `i ∈ I` and `j ∉ I`. -/
theorem IsCogredientIrreducible.exists_ne_zero_of_nonempty_of_ne_univ {M : Matrix ι ι R}
    (hM : M.IsCogredientIrreducible) {I : Set ι} (hne : I.Nonempty) (hnu : I ≠ Set.univ) :
    ∃ i ∈ I, ∃ j ∉ I, M i j ≠ 0 := by
  by_contra hno; push Not at hno; exact hM (Or.inr ⟨I, hne, hnu, hno⟩)

/-- For `2 ≤ Fintype.card ι`, a matrix is cogredient reducible iff its directed support graph is
not strongly connected. -/
theorem isCogredientReducible_iff_not_isStronglyConnected_nonzeroSupportDigraph
    (hcard : 2 ≤ Fintype.card ι) (M : Matrix ι ι R) :
    M.IsCogredientReducible ↔ ¬ M.nonzeroSupportDigraph.IsStronglyConnected := by
  constructor
  · intro hM hsc
    obtain ⟨I, hne, hnu, hzero⟩ := hM.exists_mem_notMem_of_two_le hcard
    obtain ⟨i, hi, j, hj, hadj⟩ := hsc.exists_adj_mem_notMem hne hnu
    exact (nonzeroSupportDigraph_adj M i j).mp hadj (hzero i hi j hj)
  · intro hnot
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hnot; push Not at hnot
    obtain ⟨a, b, hab⟩ := hnot
    let I : Set ι := {x : ι | Relation.ReflTransGen M.nonzeroSupportDigraph.Adj a x}
    refine Or.inr ⟨I, ⟨a, .refl⟩, fun huniv ↦ hab ?_, fun i hi j hj ↦ ?_⟩
    · change b ∈ I; rw [huniv]; trivial
    · by_contra hne
      exact hj (Relation.ReflTransGen.tail hi ((nonzeroSupportDigraph_adj M i j).mpr hne))

/-- For `2 ≤ Fintype.card ι`, a matrix is cogredient irreducible iff its directed support graph is
strongly connected. -/
theorem isCogredientIrreducible_iff_isStronglyConnected_nonzeroSupportDigraph
    (hcard : 2 ≤ Fintype.card ι) (M : Matrix ι ι R) :
    M.IsCogredientIrreducible ↔ M.nonzeroSupportDigraph.IsStronglyConnected := by
  rw [isCogredientIrreducible_iff,
    isCogredientReducible_iff_not_isStronglyConnected_nonzeroSupportDigraph hcard, not_not]

/-- Transposition preserves and reflects cogredient reducibility. -/
@[simp]
theorem isCogredientReducible_transpose_iff (M : Matrix ι ι R) :
    Mᵀ.IsCogredientReducible ↔ M.IsCogredientReducible := by
  suffices h : ∀ A : Matrix ι ι R, A.IsCogredientReducible → Aᵀ.IsCogredientReducible from
    ⟨fun ht ↦ by simpa using h Mᵀ ht, h M⟩
  intro A hA
  rcases hA with ⟨h1, rfl⟩ | ⟨I, ⟨a, ha⟩, hnu, hzero⟩
  · exact Or.inl ⟨h1, transpose_zero⟩
  · obtain ⟨b, hb⟩ := Set.nonempty_compl.mpr hnu
    refine Or.inr ⟨Iᶜ, ⟨b, hb⟩, fun huniv ↦ ?_, fun i hi j hj ↦ hzero j (not_not.mp hj) i hi⟩
    have ha_mem : a ∈ Iᶜ := huniv ▸ Set.mem_univ a
    exact ha_mem ha

/-- Transposition preserves and reflects cogredient irreducibility. -/
theorem isCogredientIrreducible_transpose_iff (M : Matrix ι ι R) :
    Mᵀ.IsCogredientIrreducible ↔ M.IsCogredientIrreducible := by
  rw [isCogredientIrreducible_iff, isCogredientIrreducible_iff, isCogredientReducible_transpose_iff]

private lemma isCogredientReducible_of_submatrix_equiv [Fintype κ] {M : Matrix ι ι R}
    (e : κ ≃ ι) (h : (M.submatrix e e).IsCogredientReducible) : M.IsCogredientReducible := by
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  rcases h with ⟨h1, hzero⟩ | ⟨I, ⟨k, hk⟩, hnu, hzero⟩
  · refine Or.inl ⟨hcard.symm.trans h1, ext fun i j ↦ ?_⟩
    simpa using congr_fun₂ hzero (e.symm i) (e.symm j)
  · refine Or.inr ⟨e '' I, ⟨e k, k, hk, rfl⟩, fun huniv ↦ hnu ?_, ?_⟩
    · ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨y, hy, hyx⟩ := huniv ▸ Set.mem_univ (e x); exact e.injective hyx ▸ hy
    · rintro _ ⟨i, hi, rfl⟩ j hj
      exact (e.apply_symm_apply j ▸ hzero i hi (e.symm j) fun hm ↦ hj ⟨e.symm j, hm, by simp⟩)

/-- Simultaneous reindexing along a bijection preserves and reflects cogredient reducibility. -/
theorem isCogredientReducible_submatrix_equiv_iff [Fintype κ] (M : Matrix ι ι R) (e : κ ≃ ι) :
    (M.submatrix e e).IsCogredientReducible ↔ M.IsCogredientReducible :=
  ⟨isCogredientReducible_of_submatrix_equiv e, fun h ↦
    isCogredientReducible_of_submatrix_equiv e.symm (by simpa using h)⟩

/-- Simultaneous reindexing along a bijection preserves and reflects cogredient irreducibility. -/
theorem isCogredientIrreducible_submatrix_equiv_iff [Fintype κ] (M : Matrix ι ι R) (e : κ ≃ ι) :
    (M.submatrix e e).IsCogredientIrreducible ↔ M.IsCogredientIrreducible := by
  simp only [isCogredientIrreducible_iff, isCogredientReducible_submatrix_equiv_iff]

/-- When `2 ≤ Fintype.card ι`, `M.IsCogredientReducible` holds iff a symmetric reindexing
`e : ι ≃ Fin (Fintype.card ι)` places `M` into nontrivial block lower-triangular form. -/
theorem isCogredientReducible_iff_exists_equiv_fin {M : Matrix ι ι R}
    (hcard : 2 ≤ Fintype.card ι) :
    M.IsCogredientReducible ↔
      ∃ (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ), 1 ≤ k ∧ k < Fintype.card ι ∧
        ∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → k ≤ (j : ℕ) →
          M (e.symm i) (e.symm j) = 0 := by
  classical
  constructor
  · intro hM
    obtain ⟨I, hne, hnu, hzero⟩ := hM.exists_mem_notMem_of_two_le hcard
    let s : Finset ι := Finset.univ.filter fun x ↦ x ∈ I
    have hs_ne : s.Nonempty :=
      let ⟨x, hx⟩ := hne; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have hs_lt : s.card < Fintype.card ι :=
      lt_of_le_of_ne (Finset.card_le_univ s) fun hcard_eq ↦ hnu <| by
        have huniv := Finset.eq_univ_of_card s hcard_eq
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ x)).2⟩
    refine ⟨equivFinOfFinset s, s.card, Finset.card_pos.mpr hs_ne, hs_lt, fun i j hi hj ↦ ?_⟩
    exact hzero _ (Finset.mem_filter.mp (mem_of_equivFinOfFinset_symm_lt s hi)).2 _ fun hm ↦
      notMem_of_le_equivFinOfFinset_symm s hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  · rintro ⟨e, k, hk1, hkn, hzero⟩
    let I : Set ι := {x : ι | (e x : ℕ) < k}
    have hne : I.Nonempty := ⟨e.symm ⟨0, by omega⟩, by simp [I]; omega⟩
    have hnu : I ≠ Set.univ := fun huniv ↦ by
      have hmem : e.symm ⟨k, hkn⟩ ∈ I := huniv ▸ Set.mem_univ _
      simp [I] at hmem
    refine Or.inr ⟨I, hne, hnu, fun i hi j hj ↦ ?_⟩
    simpa using hzero (e i) (e j) hi (by simpa [I] using hj)

end Basic

section PermMatrix

/-- Conjugation by `p.permMatrix R` equals `M.submatrix p p`. -/
private theorem permMatrix_mul_mul_transpose_permMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (p : Equiv.Perm n) (M : Matrix n n R) :
    p.permMatrix R * M * (p.permMatrix R)ᵀ = M.submatrix p p := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, transpose_permMatrix,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  ext i j; rfl

/-- For `2 ≤ n`, `M : Matrix (Fin n) (Fin n) R` is cogredient reducible iff some permutation matrix
`p.permMatrix R` conjugates `M` into nontrivial block lower-triangular form. -/
theorem isCogredientReducible_fin_iff_exists_permMatrix {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) R} :
    M.IsCogredientReducible ↔
      ∃ (p : Equiv.Perm (Fin n)) (k : ℕ), 1 ≤ k ∧ k < n ∧
        ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) →
          (p.permMatrix R * M * (p.permMatrix R)ᵀ) i j = 0 := by
  rw [isCogredientReducible_iff_exists_equiv_fin (by simpa using hn)]
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  constructor
  · rintro ⟨e, k, hk1, hkn, hzero⟩
    refine ⟨(e.trans c).symm, k, hk1, by simpa using hkn, fun i j hi hj ↦ ?_⟩
    rw [permMatrix_mul_mul_transpose_permMatrix, submatrix_apply]
    exact hzero (c.symm i) (c.symm j) (by simpa [c] using hi) (by simpa [c] using hj)
  · rintro ⟨p, k, hk1, hkn, hzero⟩
    refine ⟨p.symm.trans c.symm, k, hk1, by simpa using hkn, fun i j hi hj ↦ ?_⟩
    have h0 := hzero (c i) (c j) (by simpa [c] using hi) (by simpa [c] using hj)
    rw [permMatrix_mul_mul_transpose_permMatrix, submatrix_apply] at h0
    simpa [c] using h0

end PermMatrix

end CogredientReducible

/-! ### 4. Two-sided reducibility and diagonal-nonvanishing equivalence -/

section TwoSidedReducible

section Basic

variable {ι κ R₀ : Type*} [Fintype ι] [Zero R₀]

/-- A finite square matrix `M : Matrix ι ι R₀` is **two-sided reducible** if independent row and
column permutations place a `k × (card ι - k)` zero block in the upper-right corner for some
`1 ≤ k < Fintype.card ι`. -/
def IsTwoSidedReducible (M : Matrix ι ι R₀) : Prop :=
  ∃ (r c : ι ≃ Fin (Fintype.card ι)) (k : ℕ), 1 ≤ k ∧ k < Fintype.card ι ∧
    ∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → k ≤ (j : ℕ) → M (r.symm i) (c.symm j) = 0

/-- Definitional unfolding of `Matrix.IsTwoSidedReducible`. -/
lemma isTwoSidedReducible_def (M : Matrix ι ι R₀) :
    M.IsTwoSidedReducible =
      (∃ (r c : ι ≃ Fin (Fintype.card ι)) (k : ℕ), 1 ≤ k ∧ k < Fintype.card ι ∧
        ∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → k ≤ (j : ℕ) →
          M (r.symm i) (c.symm j) = 0) := propext Iff.rfl

/-- Characterization of `Matrix.IsTwoSidedReducible`. -/
@[grind =]
theorem isTwoSidedReducible_iff {M : Matrix ι ι R₀} :
    M.IsTwoSidedReducible ↔
      ∃ (r c : ι ≃ Fin (Fintype.card ι)) (k : ℕ), 1 ≤ k ∧ k < Fintype.card ι ∧
        ∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → k ≤ (j : ℕ) →
          M (r.symm i) (c.symm j) = 0 := Iff.rfl

/-- A finite square matrix `M` is **two-sided irreducible** if it is not two-sided reducible. -/
def IsTwoSidedIrreducible (M : Matrix ι ι R₀) : Prop := ¬ M.IsTwoSidedReducible

/-- Definitional unfolding of `Matrix.IsTwoSidedIrreducible`. -/
lemma isTwoSidedIrreducible_def (M : Matrix ι ι R₀) :
    M.IsTwoSidedIrreducible = ¬ M.IsTwoSidedReducible := propext Iff.rfl

/-- `M` is two-sided irreducible iff `¬ M.IsTwoSidedReducible`. -/
@[simp, grind =]
theorem isTwoSidedIrreducible_iff {M : Matrix ι ι R₀} :
    M.IsTwoSidedIrreducible ↔ ¬ M.IsTwoSidedReducible := Iff.rfl

/-- When `Fintype.card ι ≤ 1`, no matrix is two-sided reducible. -/
theorem not_isTwoSidedReducible_of_card_le_one (hcard : Fintype.card ι ≤ 1)
    (M : Matrix ι ι R₀) : ¬ M.IsTwoSidedReducible := by
  rintro ⟨_, _, k, hk1, hkn, _⟩; omega

/-- When `Fintype.card ι ≤ 1`, every matrix is two-sided irreducible. -/
theorem isTwoSidedIrreducible_of_card_le_one (hcard : Fintype.card ι ≤ 1)
    (M : Matrix ι ι R₀) : M.IsTwoSidedIrreducible := not_isTwoSidedReducible_of_card_le_one hcard M

/-- On an index type with `2 ≤ Fintype.card ι`, the zero matrix is two-sided reducible. -/
theorem isTwoSidedReducible_zero_of_two_le (hcard : 2 ≤ Fintype.card ι) :
    (0 : Matrix ι ι R₀).IsTwoSidedReducible :=
  ⟨Fintype.equivFin ι, Fintype.equivFin ι, 1, le_rfl, hcard, fun _ _ _ _ ↦ rfl⟩

/-- **Finset-pair characterization of two-sided reducibility** (strong Hall failure):
`M.IsTwoSidedReducible` holds iff there exist `R C : Finset ι` with `1 ≤ R.card < Fintype.card ι`,
`R.card + C.card = Fintype.card ι`, and `M r c = 0` for all `r ∈ R` and `c ∈ C`. -/
theorem isTwoSidedReducible_iff_exists_finset_pair {M : Matrix ι ι R₀} :
    M.IsTwoSidedReducible ↔
      ∃ R C : Finset ι, 1 ≤ R.card ∧ R.card < Fintype.card ι ∧
        R.card + C.card = Fintype.card ι ∧ ∀ r ∈ R, ∀ c ∈ C, M r c = 0 := by
  classical
  constructor
  · rintro ⟨r, c, k, hk1, hkn, hzero⟩
    let R : Finset ι := Finset.univ.filter fun x ↦ (r x : ℕ) < k
    let C : Finset ι := Finset.univ.filter fun y ↦ k ≤ (c y : ℕ)
    have hRcard : R.card = k := card_filter_lt_eq r hkn.le
    have hCcard : C.card = Fintype.card ι - k := card_filter_le_eq c hkn.le
    refine ⟨R, C, by omega, by omega, by omega, fun x hx y hy ↦ ?_⟩
    simpa using hzero (r x) (c y) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · rintro ⟨R, C, hR1, hRn, hsum, hzero⟩
    have hCcompl : Cᶜ.card = R.card := by have hcc := Finset.card_compl C; omega
    refine ⟨equivFinOfFinset R, equivFinOfFinset Cᶜ, R.card, hR1, hRn, fun i j hi hj ↦ ?_⟩
    exact hzero _ (mem_of_equivFinOfFinset_symm_lt R hi) _
      (by simpa using notMem_of_le_equivFinOfFinset_symm Cᶜ (hCcompl ▸ hj))

/-- Transposition preserves and reflects two-sided reducibility. -/
@[simp]
theorem isTwoSidedReducible_transpose_iff (M : Matrix ι ι R₀) :
    Mᵀ.IsTwoSidedReducible ↔ M.IsTwoSidedReducible := by
  suffices h : ∀ A : Matrix ι ι R₀, A.IsTwoSidedReducible → Aᵀ.IsTwoSidedReducible from
    ⟨fun ht ↦ by simpa using h Mᵀ ht, h M⟩
  intro A hA
  rw [isTwoSidedReducible_iff_exists_finset_pair] at hA ⊢
  rcases hA with ⟨R, C, hR1, hRn, hsum, hzero⟩
  exact ⟨C, R, by omega, by omega, by omega, fun c hc r hr ↦ hzero r hr c hc⟩

/-- Transposition preserves and reflects two-sided irreducibility. -/
theorem isTwoSidedIrreducible_transpose_iff (M : Matrix ι ι R₀) :
    Mᵀ.IsTwoSidedIrreducible ↔ M.IsTwoSidedIrreducible := by
  rw [isTwoSidedIrreducible_iff, isTwoSidedIrreducible_iff, isTwoSidedReducible_transpose_iff]

private lemma isTwoSidedReducible_of_submatrix_equiv [Fintype κ] {M : Matrix ι ι R₀}
    (e₁ e₂ : κ ≃ ι) (h : (M.submatrix e₁ e₂).IsTwoSidedReducible) : M.IsTwoSidedReducible := by
  classical
  rw [isTwoSidedReducible_iff_exists_finset_pair] at h ⊢
  rcases h with ⟨R, C, hR1, hRn, hsum, hzero⟩
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e₁
  refine ⟨R.map e₁.toEmbedding, C.map e₂.toEmbedding, by simpa using hR1,
    by simpa [hcard] using hRn, by simpa [hcard] using hsum, ?_⟩
  rintro x hx y hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  exact hzero x' hx' y' hy'

/-- Independent row and column reindexing preserves and reflects two-sided reducibility. -/
theorem isTwoSidedReducible_submatrix_equiv_iff [Fintype κ] (M : Matrix ι ι R₀)
    (e₁ e₂ : κ ≃ ι) :
    (M.submatrix e₁ e₂).IsTwoSidedReducible ↔ M.IsTwoSidedReducible :=
  ⟨isTwoSidedReducible_of_submatrix_equiv e₁ e₂, fun h ↦
    isTwoSidedReducible_of_submatrix_equiv e₁.symm e₂.symm (by simpa using h)⟩

/-- Independent row and column reindexing preserves and reflects two-sided irreducibility. -/
theorem isTwoSidedIrreducible_submatrix_equiv_iff [Fintype κ] (M : Matrix ι ι R₀)
    (e₁ e₂ : κ ≃ ι) :
    (M.submatrix e₁ e₂).IsTwoSidedIrreducible ↔ M.IsTwoSidedIrreducible := by
  simp only [isTwoSidedIrreducible_iff, isTwoSidedReducible_submatrix_equiv_iff]

/-- Every cogredient-reducible matrix of order `2 ≤ Fintype.card ι` is two-sided reducible. -/
theorem IsCogredientReducible.isTwoSidedReducible {M : Matrix ι ι R₀}
    (hcard : 2 ≤ Fintype.card ι) (hM : M.IsCogredientReducible) : M.IsTwoSidedReducible := by
  obtain ⟨e, k, hk1, hkn, hzero⟩ := (isCogredientReducible_iff_exists_equiv_fin hcard).mp hM
  exact ⟨e, e, k, hk1, hkn, hzero⟩

/-- When every diagonal entry `M i i` is nonzero, two-sided reducibility coincides with cogredient
reducibility. -/
theorem isTwoSidedReducible_iff_isCogredientReducible_of_diag_ne_zero {M : Matrix ι ι R₀}
    (hdiag : ∀ i, M i i ≠ 0) : M.IsTwoSidedReducible ↔ M.IsCogredientReducible := by
  classical
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | htwo
  · refine iff_of_false (not_isTwoSidedReducible_of_card_le_one (by omega) M) ?_
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h1
    · have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      exact not_isCogredientReducible_of_isEmpty M
    · rw [isCogredientReducible_card_eq_one_iff (by omega)]
      obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp h1
      exact fun hM ↦ hdiag i₀ (congr_fun₂ hM i₀ i₀)
  · refine ⟨fun htwo_red ↦ ?_, IsCogredientReducible.isTwoSidedReducible htwo⟩
    rw [isTwoSidedReducible_iff_exists_finset_pair] at htwo_red
    rcases htwo_red with ⟨R, C, hR1, hRn, hsum, hzero⟩
    have hdisj : Disjoint R C :=
      Finset.disjoint_left.mpr fun x hxR hxC ↦ hdiag x (hzero x hxR x hxC)
    have huniv : R ∪ C = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, hsum])
    have hCeq : C = Rᶜ := by
      ext x
      have hx : x ∈ R ∪ C := huniv ▸ Finset.mem_univ x
      rw [Finset.mem_union] at hx; rw [Finset.mem_compl]
      exact ⟨fun hxC hxR ↦ Finset.disjoint_left.mp hdisj hxR hxC, fun hxR ↦ hx.resolve_left hxR⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hR1
    refine Or.inr ⟨(R : Set ι), ⟨x, hx⟩, fun hset ↦ ?_, fun i hi j hj ↦ hzero i hi j ?_⟩
    · have hRu : R = Finset.univ := Finset.coe_injective (by simpa using hset)
      have hRc : R.card = Fintype.card ι := by simpa using congrArg Finset.card hRu
      omega
    · rwa [hCeq, Finset.mem_compl]

/-- When every diagonal entry `M i i` is nonzero, two-sided irreducibility coincides with
cogredient irreducibility. -/
theorem isTwoSidedIrreducible_iff_isCogredientIrreducible_of_diag_ne_zero {M : Matrix ι ι R₀}
    (hdiag : ∀ i, M i i ≠ 0) : M.IsTwoSidedIrreducible ↔ M.IsCogredientIrreducible := by
  simp only [isTwoSidedIrreducible_iff, isCogredientIrreducible_iff,
    isTwoSidedReducible_iff_isCogredientReducible_of_diag_ne_zero hdiag]

end Basic

section PermMatrix

/-- Two-sided permutation multiplication `p.permMatrix R * M * q.permMatrix R` equals
`M.submatrix p q.symm`. -/
theorem permMatrix_mul_mul_permMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (p q : Equiv.Perm n) (M : Matrix n n R) :
    p.permMatrix R * M * q.permMatrix R = M.submatrix p q.symm := by
  rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j; rfl

/-- On `Fin n`, `M.IsTwoSidedReducible` holds iff permutation matrices `p.permMatrix R` and
`q.permMatrix R` place `p.permMatrix R * M * q.permMatrix R` into nontrivial block lower-triangular
form. -/
theorem isTwoSidedReducible_fin_iff_exists_permMatrix {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {M : Matrix (Fin n) (Fin n) R} :
    M.IsTwoSidedReducible ↔
      ∃ (p q : Equiv.Perm (Fin n)) (k : ℕ), 1 ≤ k ∧ k < n ∧
        ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) →
          (p.permMatrix R * M * q.permMatrix R) i j = 0 := by
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  constructor
  · rintro ⟨r, c₀, k, hk1, hkn, hzero⟩
    let p : Equiv.Perm (Fin n) := (r.trans c).symm
    let q : Equiv.Perm (Fin n) := c₀.trans c
    refine ⟨p, q, k, hk1, by simpa using hkn, fun i j hi hj ↦ ?_⟩
    rw [permMatrix_mul_mul_permMatrix, submatrix_apply]
    exact hzero (c.symm i) (c.symm j) (by simpa [c] using hi) (by simpa [c] using hj)
  · rintro ⟨p, q, k, hk1, hkn, hzero⟩
    let r : Fin n ≃ Fin (Fintype.card (Fin n)) := p.symm.trans c.symm
    let c₀ : Fin n ≃ Fin (Fintype.card (Fin n)) := q.trans c.symm
    refine ⟨r, c₀, k, hk1, by simpa using hkn, fun i j hi hj ↦ ?_⟩
    have h0 := hzero (c i) (c j) (by simpa [c] using hi) (by simpa [c] using hj)
    rw [permMatrix_mul_mul_permMatrix, submatrix_apply] at h0
    simpa [r, c₀] using h0

end PermMatrix

end TwoSidedReducible

/-! ### 5. Block-lower-triangular forward backsolve -/

section BlockLowerBacksolve

private lemma ofSigmaBlocks_mulVec_sigmaUncurry {b : ℕ} {α : Fin b → Type*}
    [∀ i, Fintype (α i)] {R : Type*} [CommRing R]
    (M : ∀ i j : Fin b, Matrix (α i) (α j) R) (f : ∀ j : Fin b, α j → R)
    (i : Fin b) (x : α i) :
    (ofSigmaBlocks M *ᵥ Sigma.uncurry f) ⟨i, x⟩ = ∑ j : Fin b, (M i j *ᵥ f j) x := by
  simp only [mulVec, dotProduct, ofSigmaBlocks_apply, Fintype.sum_sigma]
  rfl

variable {b : ℕ} {α : Fin b → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
variable {R : Type*} [CommRing R]

/-- Recursive forward backsolve for a block-lower-triangular matrix family `M` with invertible
diagonal blocks `M i i` and right-hand side `B`:
`X i = (M i i)⁻¹ *ᵥ (B i - ∑ j : Fin b with j < i, M i j *ᵥ X j)`. -/
noncomputable def blockLowerBacksolve (M : ∀ i j : Fin b, Matrix (α i) (α j) R)
    (B : ∀ i : Fin b, α i → R) : ∀ i : Fin b, α i → R :=
  fun i ↦
    (M i i)⁻¹ *ᵥ (B i - ∑ j : Fin b, if _ : j < i then M i j *ᵥ blockLowerBacksolve M B j else 0)
termination_by i => i.1

/-- Definitional unfolding of `Matrix.blockLowerBacksolve`. -/
theorem blockLowerBacksolve_def (M : ∀ i j : Fin b, Matrix (α i) (α j) R)
    (B : ∀ i : Fin b, α i → R) (i : Fin b) :
    blockLowerBacksolve M B i =
      (M i i)⁻¹ *ᵥ
        (B i - ∑ j : Fin b, if _ : j < i then M i j *ᵥ blockLowerBacksolve M B j else 0) := by
  rw [blockLowerBacksolve]

/-- Recursive backsolve equation at block index `i`:
`X i = (M i i)⁻¹ *ᵥ (B i - ∑ j : Fin b with j < i, M i j *ᵥ X j)`. -/
theorem blockLowerBacksolve_apply (M : ∀ i j : Fin b, Matrix (α i) (α j) R)
    (B : ∀ i : Fin b, α i → R) (i : Fin b) :
    blockLowerBacksolve M B i =
      (M i i)⁻¹ *ᵥ
        (B i - ∑ j ∈ Finset.univ.filter (· < i), M i j *ᵥ blockLowerBacksolve M B j) := by
  classical
  rw [blockLowerBacksolve_def]; congr 2; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> rfl

/-- **Forward backsolve correctness**: for any block-lower-triangular family `M` with unit diagonal
blocks `IsUnit (M i i)`, `blockLowerBacksolve M B` solves
`ofSigmaBlocks M *ᵥ Sigma.uncurry X = Sigma.uncurry B`. -/
theorem ofSigmaBlocks_mulVec_blockLowerBacksolve
    {M : ∀ i j : Fin b, Matrix (α i) (α j) R}
    (hM : ∀ i j : Fin b, i < j → M i j = 0)
    (hdiag : ∀ i : Fin b, IsUnit (M i i))
    (B : ∀ i : Fin b, α i → R) :
    ofSigmaBlocks M *ᵥ Sigma.uncurry (blockLowerBacksolve M B) = Sigma.uncurry B := by
  classical
  ext ⟨i, x⟩
  rw [ofSigmaBlocks_mulVec_sigmaUncurry]
  have hsplit : ∑ j : Fin b, (M i j *ᵥ blockLowerBacksolve M B j) x =
      (M i i *ᵥ blockLowerBacksolve M B i) x +
        (∑ j ∈ Finset.univ.filter (· < i), M i j *ᵥ blockLowerBacksolve M B j) x := by
    rw [Finset.sum_apply, Finset.sum_filter]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    conv_rhs =>
      rhs
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · simp [hlt]
    · simp [not_lt.mpr hgt.le, hM i j hgt]
  rw [hsplit, blockLowerBacksolve_apply]
  have hdet : IsUnit (M i i).det := (isUnit_iff_isUnit_det (M i i)).mp (hdiag i)
  have hcancel : M i i *ᵥ ((M i i)⁻¹ *ᵥ
      (B i - ∑ j ∈ Finset.univ.filter (· < i), M i j *ᵥ blockLowerBacksolve M B j)) =
      B i - ∑ j ∈ Finset.univ.filter (· < i), M i j *ᵥ blockLowerBacksolve M B j := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [hcancel, Pi.sub_apply, sub_add_cancel]; rfl

/-- Any solution `x` to `ofSigmaBlocks M *ᵥ x = Sigma.uncurry B` for a lower block-triangular family
with unit diagonal blocks coincides with `Sigma.uncurry (blockLowerBacksolve M B)`. -/
theorem eq_sigmaUncurry_blockLowerBacksolve_of_mulVec_eq
    {M : ∀ i j : Fin b, Matrix (α i) (α j) R}
    (hM : ∀ i j : Fin b, i < j → M i j = 0)
    (hdiag : ∀ i : Fin b, IsUnit (M i i))
    {B : ∀ i : Fin b, α i → R} {x : (Σ i : Fin b, α i) → R}
    (hx : ofSigmaBlocks M *ᵥ x = Sigma.uncurry B) :
    x = Sigma.uncurry (blockLowerBacksolve M B) := by
  have hunit : IsUnit (ofSigmaBlocks M) := (isUnit_ofSigmaBlocks_iff_of_lower hM).mpr hdiag
  have hdet : IsUnit (ofSigmaBlocks M).det := (isUnit_iff_isUnit_det _).mp hunit
  have heq : ofSigmaBlocks M *ᵥ x =
      ofSigmaBlocks M *ᵥ Sigma.uncurry (blockLowerBacksolve M B) :=
    hx.trans (ofSigmaBlocks_mulVec_blockLowerBacksolve hM hdiag B).symm
  have hmul := congrArg (fun v ↦ (ofSigmaBlocks M)⁻¹ *ᵥ v) heq
  simpa only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] using hmul

/-- **Existence and uniqueness for block-lower-triangular systems (`ofSigmaBlocks`)**: if `M` is
block lower-triangular (`i < j → M i j = 0`) with unit diagonal blocks `IsUnit (M i i)`, then
`ofSigmaBlocks M *ᵥ x = Sigma.uncurry B` has a unique solution, given by `blockLowerBacksolve`. -/
theorem existsUnique_mulVec_of_lowerBlockTriangular
    {M : ∀ i j : Fin b, Matrix (α i) (α j) R}
    (hM : ∀ i j : Fin b, i < j → M i j = 0)
    (hdiag : ∀ i : Fin b, IsUnit (M i i))
    (B : ∀ i : Fin b, α i → R) :
    ∃! x : (Σ i : Fin b, α i) → R, ofSigmaBlocks M *ᵥ x = Sigma.uncurry B :=
  ⟨Sigma.uncurry (blockLowerBacksolve M B),
    ofSigmaBlocks_mulVec_blockLowerBacksolve hM hdiag B,
    fun _ hx ↦ eq_sigmaUncurry_blockLowerBacksolve_of_mulVec_eq hM hdiag hx⟩

end BlockLowerBacksolve

section FiberedBacksolve

/-- **Existence and uniqueness for fibered lower block-triangular systems**: if `M : Matrix ι ι R`
is lower block-triangular with respect to `rGroup : ι → γ` and every diagonal fiber block is a
unit, then `M *ᵥ x = rhs` has a unique solution for every right-hand side `rhs`. -/
theorem IsLowerBlockTriangularBy.existsUnique_mulVec
    {γ ι R : Type*} [Finite γ] [LinearOrder γ] [Fintype ι] [DecidableEq ι] [CommRing R]
    {rGroup : ι → γ} {M : Matrix ι ι R}
    (hM : M.IsLowerBlockTriangularBy rGroup rGroup)
    (hdiag : ∀ a : γ, IsUnit (M.diagFiberBlock rGroup rGroup a))
    (rhs : ι → R) :
    ∃! x : ι → R, M *ᵥ x = rhs := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp (hM.isUnit_iff.mpr hdiag)
  refine ⟨M⁻¹ *ᵥ rhs, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · calc y = M⁻¹ *ᵥ (M *ᵥ y) := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      _ = M⁻¹ *ᵥ rhs := by rw [hy]

end FiberedBacksolve

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness for diagonal nonvanishing: the `2 × 2` swap permutation matrix over `ℚ`
is two-sided reducible yet cogredient irreducible. -/
theorem exists_isTwoSidedReducible_and_isCogredientIrreducible_rat :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ, M.IsTwoSidedReducible ∧ M.IsCogredientIrreducible := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := of fun i j ↦ if i = j then 0 else 1
  have htwo : M.IsTwoSidedReducible := by
    rw [isTwoSidedReducible_iff_exists_finset_pair]
    exact ⟨{0}, {0}, by decide, by decide, by decide, fun r hr c hc ↦ by
      simp only [Finset.mem_singleton] at hr hc; subst hr; subst hc; simp [M]⟩
  have hirr : M.IsCogredientIrreducible := by
    rw [isCogredientIrreducible_iff_isStronglyConnected_nonzeroSupportDigraph (by decide)]
    intro i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (by simp [M])
    · exact .single (by simp [M])
    · exact .refl
  exact ⟨M, htwo, hirr⟩

/-- Sharpness witness for `2 ≤ Fintype.card ι`: the `1 × 1` zero matrix over `ℚ` is cogredient
reducible yet two-sided irreducible. -/
theorem exists_isCogredientReducible_card_one_not_isTwoSidedReducible_rat :
    ∃ M : Matrix (Fin 1) (Fin 1) ℚ, M.IsCogredientReducible ∧ M.IsTwoSidedIrreducible :=
  ⟨0, isCogredientReducible_zero, isTwoSidedIrreducible_of_card_le_one (by decide) 0⟩

/-- Positive witness for two-sided irreducibility: the `2 × 2` all-ones matrix over `ℚ` is
two-sided irreducible (and hence cogredient irreducible). -/
theorem exists_isTwoSidedIrreducible_rat :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ, M.IsTwoSidedIrreducible ∧ M.IsCogredientIrreducible := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := of fun _ _ ↦ 1
  have htwo : M.IsTwoSidedIrreducible := by
    rw [isTwoSidedIrreducible_iff, isTwoSidedReducible_iff_exists_finset_pair]
    rintro ⟨R, C, hR1, hRn, hsum, hzero⟩
    have hC1 : 1 ≤ C.card := by simp at hRn hsum; omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hR1
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hC1
    have h0 := hzero r hr c hc
    fin_cases r <;> fin_cases c <;> simp [M] at h0
  have hcog : M.IsCogredientIrreducible :=
    (isTwoSidedIrreducible_iff_isCogredientIrreducible_of_diag_ne_zero fun i ↦ by
      fin_cases i <;> simp [M]).mp htwo
  exact ⟨M, htwo, hcog⟩

/-- Concrete `2`-block lower-triangular backsolve witness over `ℚ`: verifies that
`ofSigmaBlocks M *ᵥ Sigma.uncurry (blockLowerBacksolve M B) = Sigma.uncurry B` on `Fin 2` with
`1 × 1` diagonal blocks `2` and `3` and off-diagonal block `4`. -/
theorem blockLowerBacksolve_fin_two_witness :
    let α : Fin 2 → Type := fun _ ↦ Unit
    let M : ∀ i j : Fin 2, Matrix (α i) (α j) ℚ :=
      fun i j _ _ ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 0 then 4 else
        if i = 1 ∧ j = 1 then 3 else 0
    let B : ∀ i : Fin 2, α i → ℚ := fun i _ ↦ if i = 0 then 6 else 18
    ofSigmaBlocks M *ᵥ Sigma.uncurry (blockLowerBacksolve M B) = Sigma.uncurry B ∧
      blockLowerBacksolve M B 0 () = 3 ∧
      blockLowerBacksolve M B 1 () = 2 := by
  intro α M B
  have hM : ∀ i j : Fin 2, i < j → M i j = 0 := by
    intro i j hij; ext _ _; fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  have hdiag : ∀ i : Fin 2, IsUnit (M i i) := fun i ↦ by
    rw [isUnit_iff_isUnit_det, det_unique]
    fin_cases i <;> norm_num [M]
  have hsol := ofSigmaBlocks_mulVec_blockLowerBacksolve hM hdiag B
  have h0 : blockLowerBacksolve M B 0 () = 3 := by
    have hrow := congrFun hsol ⟨0, ()⟩
    rw [ofSigmaBlocks_mulVec_sigmaUncurry, Fin.sum_univ_two] at hrow
    simp only [mulVec, dotProduct, Fintype.sum_unique, M] at hrow
    change (2 : ℚ) * blockLowerBacksolve M B 0 () + 0 * blockLowerBacksolve M B 1 () = 6 at hrow
    linarith
  have h1 : blockLowerBacksolve M B 1 () = 2 := by
    have hrow := congrFun hsol ⟨1, ()⟩
    rw [ofSigmaBlocks_mulVec_sigmaUncurry, Fin.sum_univ_two] at hrow
    simp only [mulVec, dotProduct, Fintype.sum_unique, M] at hrow
    change (4 : ℚ) * blockLowerBacksolve M B 0 () + 3 * blockLowerBacksolve M B 1 () = 18 at hrow
    linarith
  exact ⟨hsol, h0, h1⟩

end Witnesses

end Matrix
