module

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalTheorem

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Kruskal's Column-Subset Rank Excess and Asymmetric Uniqueness Theorem

This module develops Kruskal's column-subset rank excess function $H_{AB}(s)$, Kruskal's rank
lemma bounding $\mathrm{rank}(A\,\mathrm{diag}(d)\,B^{\mathsf{T}})$ from below, and Kruskal's
asymmetric uniqueness theorem for $3$-way tensor decompositions over arbitrary fields (Kruskal 1977,
*Linear Algebra Appl.* 18(2), 95–138, Rank Lemma on p. 121 and Theorem 4a on p. 126), together
with rational witnesses separating the asymmetric criterion from the symmetric Kruskal bound
$k_A + k_B + k_C \ge 2R + 2$.

## Main declarations

- `Matrix.kruskalColExcess`, `Matrix.kruskalColExcess_def`, `Matrix.kruskalColExcess_of_card_lt`,
  `Matrix.kruskalColExcess_comm`, `Matrix.kruskalColExcess_zero`,
  `Matrix.kruskalColExcess_le_of_card_eq`, `Matrix.le_kruskalColExcess_iff`:
  Kruskal's column-subset rank excess $H_{AB}(s)$ and its Galois/lattice API.
- `Matrix.kruskalColExcess_ncard_le_rank_mul_diagonal_mul_transpose`,
  `Matrix.kruskalColExcess_le_rank_mul_diagonal_mul_transpose`,
  `Matrix.kruskalColExcess_rank_diagonal_le_rank_mul_diagonal_mul_transpose`:
  Kruskal's rank lemma
  $H_{AB}(\mathrm{wt}(d)) \le \mathrm{rank}(A\,\mathrm{diag}(d)\,B^{\mathsf{T}})$.
- `Matrix.min_kRank_le_rank_submatrix`, `Matrix.rank_le_rank_submatrix_add_card_sub`,
  `Matrix.kruskalColExcess_eq_of_le_kRank`, `Matrix.kruskalColExcess_ge_of_asymmetric`,
  `Matrix.kruskalColExcess_eq_of_asymmetric_le`,
  `Matrix.one_le_kruskalColExcess_of_kRank_add_rank`:
  lower bounds and exact evaluations for $H_{AB}(s)$ from ordinary rank and Kruskal rank.
- `Matrix.kruskal_uniqueness_cpDecomp_asymmetric`, `Matrix.cpRank_eq_of_kruskal_asymmetric`:
  coordinate-matrix form of Kruskal's asymmetric $3$-way CP-decomposition uniqueness theorem.
- `PiTensorProduct.exists_perm_segreScaleEquiv_of_kruskal_asymmetric`,
  `PiTensorProduct.isUniqueTensorRankDecomp_of_kruskal_asymmetric`,
  `PiTensorProduct.tensorRank_eq_of_kruskal_asymmetric`:
  abstract `PiTensorProduct` forms of Kruskal's asymmetric uniqueness theorem over arbitrary
  fields and vector spaces.
- `Matrix.exists_kruskalColExcess_rank_lemma_witness_rat`,
  `Matrix.exists_asymmetric_not_symmetric_kruskal_witness_rat`:
  rational witnesses for Kruskal's rank lemma and for uniqueness at $R = 5$ where
  $k_A + k_B + k_C = 11 < 12 = 2R + 2$ fails the symmetric condition while satisfying the
  asymmetric hypotheses.
-/

public section

open scoped TensorProduct

/-! ### 1. Kruskal's column-subset rank excess and rank lemma -/

namespace Matrix

section ColExcess

/-- **Kruskal's column-subset rank excess** $H_{AB}(s)$ (Kruskal 1977, p. 121): for
`A : Matrix m α K`, `B : Matrix p α K`, and `s ≤ Fintype.card α`, the minimum over all `s`-element
column subsets `S : Finset α` of `(rank(A_S) + rank(B_S) : ℤ) - s`, and `0` when
`Fintype.card α < s`. -/
noncomputable def kruskalColExcess {m p α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) (B : Matrix p α K) (s : ℕ) : ℤ :=
  if s ≤ Fintype.card α then
    ((sInf {r : ℕ | ∃ S : Finset α, S.card = s ∧
      (A.submatrix id (Subtype.val : S → α)).rank +
        (B.submatrix id (Subtype.val : S → α)).rank = r} : ℕ) : ℤ) - (s : ℤ)
  else 0

/-- Unfolding identity for `Matrix.kruskalColExcess`. -/
theorem kruskalColExcess_def {m p α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) (B : Matrix p α K) (s : ℕ) :
    kruskalColExcess A B s =
      if s ≤ Fintype.card α then
        ((sInf {r : ℕ | ∃ S : Finset α, S.card = s ∧
          (A.submatrix id (Subtype.val : S → α)).rank +
            (B.submatrix id (Subtype.val : S → α)).rank = r} : ℕ) : ℤ) - (s : ℤ)
      else 0 := by rfl

/-- Outside the valid cardinality range `s ≤ Fintype.card α`, `Matrix.kruskalColExcess` takes the
default value `0`. -/
theorem kruskalColExcess_of_card_lt {m p α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) (B : Matrix p α K) {s : ℕ} (hs : Fintype.card α < s) :
    kruskalColExcess A B s = 0 := by
  rw [kruskalColExcess_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]

/-- Symmetry of `Matrix.kruskalColExcess` in the factor matrices `A` and `B`. -/
theorem kruskalColExcess_comm {m p α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) (B : Matrix p α K) (s : ℕ) :
    kruskalColExcess A B s = kruskalColExcess B A s := by
  simp only [kruskalColExcess_def, add_comm]

private lemma colRankSumSet_nonempty {m p α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) (B : Matrix p α K) {s : ℕ} (hs : s ≤ Fintype.card α) :
    ({r : ℕ | ∃ S : Finset α, S.card = s ∧
      (A.submatrix id (Subtype.val : S → α)).rank +
        (B.submatrix id (Subtype.val : S → α)).rank = r}).Nonempty := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (by simpa using hs : s ≤ (Finset.univ : Finset α).card)
  exact ⟨_, S, hS, rfl⟩

/-- Upper bound on `Matrix.kruskalColExcess` from any column subset `S : Finset α` of cardinality
`s`. -/
theorem kruskalColExcess_le_of_card_eq {m p α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) (B : Matrix p α K) {S : Finset α} {s : ℕ} (hS : S.card = s) :
    kruskalColExcess A B s ≤
      ((A.submatrix id (Subtype.val : S → α)).rank +
        (B.submatrix id (Subtype.val : S → α)).rank : ℤ) - (s : ℤ) := by
  have hs : s ≤ Fintype.card α := hS ▸ S.card_le_univ
  rw [kruskalColExcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  have hle : sInf {r : ℕ | ∃ T : Finset α, T.card = s ∧
      (A.submatrix id (Subtype.val : T → α)).rank +
        (B.submatrix id (Subtype.val : T → α)).rank = r} ≤
      (A.submatrix id (Subtype.val : S → α)).rank +
        (B.submatrix id (Subtype.val : S → α)).rank :=
    Nat.sInf_le ⟨S, hS, rfl⟩
  omega

/-- Galois characterization of lower bounds on `Matrix.kruskalColExcess` when
`s ≤ Fintype.card α`. -/
theorem le_kruskalColExcess_iff {m p α K : Type*} [Field K] [Fintype α]
    {A : Matrix m α K} {B : Matrix p α K} {s : ℕ} (hs : s ≤ Fintype.card α) {z : ℤ} :
    z ≤ kruskalColExcess A B s ↔
      ∀ S : Finset α, S.card = s →
        z ≤ ((A.submatrix id (Subtype.val : S → α)).rank +
          (B.submatrix id (Subtype.val : S → α)).rank : ℤ) - (s : ℤ) := by
  refine ⟨fun hz S hS ↦ hz.trans (kruskalColExcess_le_of_card_eq A B hS), fun hall ↦ ?_⟩
  rw [kruskalColExcess_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  obtain ⟨S, hScard, hSval⟩ := Nat.sInf_mem (colRankSumSet_nonempty A B hs)
  have hS := hall S hScard
  omega

/-- At `s = 0`, `Matrix.kruskalColExcess A B 0 = 0`. -/
@[simp]
theorem kruskalColExcess_zero {m p α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) (B : Matrix p α K) :
    kruskalColExcess A B 0 = 0 := by
  refine le_antisymm ?_ ?_
  · have h := kruskalColExcess_le_of_card_eq A B (Finset.card_empty : (∅ : Finset α).card = 0)
    have hA : (A.submatrix id (Subtype.val : (∅ : Finset α) → α)).rank = 0 := by
      simpa using (A.submatrix id (Subtype.val : (∅ : Finset α) → α)).rank_le_card_width
    have hB : (B.submatrix id (Subtype.val : (∅ : Finset α) → α)).rank = 0 := by
      simpa using (B.submatrix id (Subtype.val : (∅ : Finset α) → α)).rank_le_card_width
    omega
  · rw [le_kruskalColExcess_iff (Nat.zero_le _)]
    intro S hS
    omega

private lemma rank_mul_diagonal_of_ne_zero {m β K : Type*} [Field K] [Fintype β] [DecidableEq β]
    (M : Matrix m β K) {w : β → K} (hw : ∀ j, w j ≠ 0) :
    (M * diagonal w).rank = M.rank := by
  refine le_antisymm (rank_mul_le_left M (diagonal w)) ?_
  have hinv : (M * diagonal w) * diagonal (fun j ↦ (w j)⁻¹) = M := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    have hd : diagonal (fun j ↦ w j * (w j)⁻¹) = (1 : Matrix β β K) := by
      rw [← diagonal_one]; congr 1; ext j; exact mul_inv_cancel₀ (hw j)
    rw [hd, Matrix.mul_one]
  simpa only [hinv] using rank_mul_le_left (M * diagonal w) (diagonal fun j ↦ (w j)⁻¹)

private lemma mul_diagonal_mul_transpose_apply {m p α R : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype α] [DecidableEq α] (A : Matrix m α R) (B : Matrix p α R) (d : α → R)
    (i : m) (k : p) :
    (A * diagonal d * Bᵀ) i k = ∑ j : α, A i j * d j * B k j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

/-- **Kruskal's rank lemma** (support-cardinality form, Kruskal 1977, p. 121): for any
`A : Matrix m α K`, `B : Matrix p α K`, and `d : α → K`, the column-subset rank excess at the
support size `{j : α | d j ≠ 0}.ncard` lower-bounds the matrix rank of `A * diagonal d * Bᵀ`. -/
theorem kruskalColExcess_ncard_le_rank_mul_diagonal_mul_transpose
    {m p α K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype p]
    (A : Matrix m α K) (B : Matrix p α K) (d : α → K) :
    kruskalColExcess A B {j : α | d j ≠ 0}.ncard ≤ ((A * diagonal d * Bᵀ).rank : ℤ) := by
  classical
  let S : Finset α := Finset.univ.filter fun j ↦ d j ≠ 0
  have hnc : {j : α | d j ≠ 0}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [S]
  rw [hnc]
  let AS : Matrix m S K := A.submatrix id (Subtype.val : S → α)
  let BS : Matrix p S K := B.submatrix id (Subtype.val : S → α)
  let dS : S → K := fun j ↦ d j.1
  have hprod : A * diagonal d * Bᵀ = (AS * diagonal dS) * BSᵀ := by
    ext i k
    rw [mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply]
    simp only [AS, BS, dS, submatrix_apply, id_eq]
    rw [Finset.sum_coe_sort S (fun j : α ↦ A i j * d j * B k j)]
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
    have hdj : d j = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [hdj]
  have hdS_nz : ∀ j : S, dS j ≠ 0 := fun j ↦ (Finset.mem_filter.mp j.2).2
  have hrA : (AS * diagonal dS).rank = AS.rank := rank_mul_diagonal_of_ne_zero AS hdS_nz
  have hrB : BSᵀ.rank = BS.rank := BS.rank_transpose
  have hsylv := rank_add_rank_le_card_add_rank_mul (AS * diagonal dS) BSᵀ
  rw [hrA, hrB, Fintype.card_coe, ← hprod] at hsylv
  have hex := kruskalColExcess_le_of_card_eq A B (rfl : S.card = S.card)
  change kruskalColExcess A B S.card ≤ (AS.rank + BS.rank : ℤ) - (S.card : ℤ) at hex
  omega

/-- **Kruskal's rank lemma** (finset-filter form, Kruskal 1977, p. 121): for `A : Matrix m α K`,
`B : Matrix p α K`, and `d : α → K`, `kruskalColExcess A B` at `(Finset.univ.filter (d · ≠ 0)).card`
is at most `(A * diagonal d * Bᵀ).rank`. -/
theorem kruskalColExcess_le_rank_mul_diagonal_mul_transpose
    {m p α K : Type*} [Field K] [DecidableEq K] [Fintype α] [DecidableEq α] [Fintype p]
    (A : Matrix m α K) (B : Matrix p α K) (d : α → K) :
    kruskalColExcess A B (Finset.univ.filter fun j ↦ d j ≠ 0).card ≤
      ((A * diagonal d * Bᵀ).rank : ℤ) := by
  have hnc : {j : α | d j ≠ 0}.ncard = (Finset.univ.filter fun j ↦ d j ≠ 0).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext j; simp
  simpa only [hnc] using kruskalColExcess_ncard_le_rank_mul_diagonal_mul_transpose A B d

/-- **Kruskal's rank lemma** (diagonal-rank form, Kruskal 1977, p. 121): for `A : Matrix m α K`,
`B : Matrix p α K`, and `d : α → K`, `kruskalColExcess A B (diagonal d).rank` is at most
`(A * diagonal d * Bᵀ).rank`. -/
theorem kruskalColExcess_rank_diagonal_le_rank_mul_diagonal_mul_transpose
    {m p α K : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype p]
    (A : Matrix m α K) (B : Matrix p α K) (d : α → K) :
    kruskalColExcess A B (diagonal d).rank ≤ ((A * diagonal d * Bᵀ).rank : ℤ) := by
  classical
  have hrd : (diagonal d).rank = {j : α | d j ≠ 0}.ncard := by
    rw [rank_diagonal, Set.ncard_def, ← Nat.card_eq_fintype_card]
    rfl
  rw [hrd]
  exact kruskalColExcess_ncard_le_rank_mul_diagonal_mul_transpose A B d

private lemma rank_submatrix_subtype_eq_finrank_span {m α K : Type*} [Field K]
    (A : Matrix m α K) (S : Finset α) :
    (A.submatrix id (Subtype.val : S → α)).rank =
      Module.finrank K (Submodule.span K (A.col '' (S : Set α))) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (A.submatrix id (Subtype.val : S → α)).col =
      A.col '' (S : Set α) := by
    rw [Set.image_eq_range]
    rfl
  rw [hrange]

/-- Any `s`-column submatrix of `A` has rank at least `min A.kRank s`. -/
theorem min_kRank_le_rank_submatrix {m α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) {S : Finset α} {s : ℕ} (hS : S.card = s) :
    min A.kRank s ≤ (A.submatrix id (Subtype.val : S → α)).rank := by
  rw [rank_submatrix_subtype_eq_finrank_span, ← hS, kRank_def]
  exact Module.min_kruskalRank_card_le_finrank_span A.col S

/-- Deleting all columns outside an `s`-element subset `S` decreases `A.rank` by at most
`Fintype.card α - s`. -/
theorem rank_le_rank_submatrix_add_card_sub {m α K : Type*} [Field K] [Fintype α]
    (A : Matrix m α K) {S : Finset α} {s : ℕ} (hS : S.card = s) :
    A.rank ≤ (A.submatrix id (Subtype.val : S → α)).rank + (Fintype.card α - s) := by
  rw [Matrix.rank_eq_finrank_span_cols, rank_submatrix_subtype_eq_finrank_span, ← hS]
  exact Module.finrank_span_range_le_add_card_compl A.col S

/-- When `s ≤ A.kRank` and `s ≤ B.kRank`, every `s`-column submatrix of `A` and of `B` has full
column rank `s`, so `kruskalColExcess A B s = s`. -/
theorem kruskalColExcess_eq_of_le_kRank {m p α K : Type*} [Field K] [Fintype α]
    {A : Matrix m α K} {B : Matrix p α K} {s : ℕ}
    (hsA : s ≤ A.kRank) (hsB : s ≤ B.kRank) :
    kruskalColExcess A B s = (s : ℤ) := by
  have hs : s ≤ Fintype.card α := hsA.trans A.kRank_le_card
  have hrank_eq : ∀ S : Finset α, S.card = s →
      (A.submatrix id (Subtype.val : S → α)).rank = s ∧
        (B.submatrix id (Subtype.val : S → α)).rank = s := fun S hS ↦ by
    have hA1 := min_kRank_le_rank_submatrix A hS
    have hA2 : (A.submatrix id (Subtype.val : S → α)).rank ≤ s := by
      simpa [hS] using (A.submatrix id (Subtype.val : S → α)).rank_le_card_width
    have hB1 := min_kRank_le_rank_submatrix B hS
    have hB2 : (B.submatrix id (Subtype.val : S → α)).rank ≤ s := by
      simpa [hS] using (B.submatrix id (Subtype.val : S → α)).rank_le_card_width
    exact ⟨by omega, by omega⟩
  refine le_antisymm ?_ ?_
  · classical
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (by simpa using hs : s ≤ (Finset.univ : Finset α).card)
    have hex := kruskalColExcess_le_of_card_eq A B hS
    obtain ⟨hA, hB⟩ := hrank_eq S hS
    omega
  · rw [le_kruskalColExcess_iff hs]
    intro S hS
    obtain ⟨hA, hB⟩ := hrank_eq S hS
    omega

/-- Asymmetric lower bound on `Matrix.kruskalColExcess` in the upper regime
`Fintype.card α - rC + 2 ≤ s ≤ Fintype.card α` (Kruskal 1977, p. 126). -/
theorem kruskalColExcess_ge_of_asymmetric {m p α K : Type*} [Field K] [Fintype α]
    {A : Matrix m α K} {B : Matrix p α K} {rC s : ℕ}
    (hmax : 2 * Fintype.card α + 2 ≤ max (A.kRank + B.rank) (A.rank + B.kRank) + rC)
    (hmin : Fintype.card α + 2 ≤ min A.kRank B.kRank + rC)
    (hrC : rC ≤ Fintype.card α)
    (hs_ge : Fintype.card α - rC + 2 ≤ s) (hs_le : s ≤ Fintype.card α) :
    (Fintype.card α - rC + 2 : ℤ) ≤ kruskalColExcess A B s := by
  rw [le_kruskalColExcess_iff hs_le]
  intro S hS
  have hAk := min_kRank_le_rank_submatrix A hS
  have hBk := min_kRank_le_rank_submatrix B hS
  have hAr := rank_le_rank_submatrix_add_card_sub A hS
  have hBr := rank_le_rank_submatrix_add_card_sub B hS
  rcases le_total (A.kRank + B.rank) (A.rank + B.kRank) with hle | hle
  · rw [max_eq_right hle] at hmax; omega
  · rw [max_eq_left hle] at hmax; omega

/-- Exact value `kruskalColExcess A B s = s` in the lower regime
`s ≤ Fintype.card α - rC + 1` under `Fintype.card α + 2 ≤ min A.kRank B.kRank + rC`
(Kruskal 1977, p. 126). -/
theorem kruskalColExcess_eq_of_asymmetric_le {m p α K : Type*} [Field K] [Fintype α]
    {A : Matrix m α K} {B : Matrix p α K} {rC s : ℕ}
    (hmin : Fintype.card α + 2 ≤ min A.kRank B.kRank + rC)
    (hrC : rC ≤ Fintype.card α)
    (hs_le : s ≤ Fintype.card α - rC + 1) :
    kruskalColExcess A B s = (s : ℤ) :=
  kruskalColExcess_eq_of_le_kRank (by omega) (by omega)

/-- Strict positivity `1 ≤ kruskalColExcess A B s` for `1 ≤ s ≤ Fintype.card α` whenever
`Fintype.card α + 1 ≤ A.kRank + B.rank` and `1 ≤ B.kRank`. -/
theorem one_le_kruskalColExcess_of_kRank_add_rank {m p α K : Type*} [Field K] [Fintype α]
    {A : Matrix m α K} {B : Matrix p α K} {s : ℕ}
    (hAB : Fintype.card α + 1 ≤ A.kRank + B.rank) (hBk : 1 ≤ B.kRank)
    (hs1 : 1 ≤ s) (hs : s ≤ Fintype.card α) :
    (1 : ℤ) ≤ kruskalColExcess A B s := by
  rw [le_kruskalColExcess_iff hs]
  intro S hS
  have hAk := min_kRank_le_rank_submatrix A hS
  have hBk' := min_kRank_le_rank_submatrix B hS
  have hBr := rank_le_rank_submatrix_add_card_sub B hS
  omega

end ColExcess

/-! ### 2. Kruskal's asymmetric uniqueness theorem -/

section AsymmetricUniqueness

private def mkIdx3 {n₀ n₁ n₂ : ℕ} (i : Fin n₀) (j : Fin n₁) (l : Fin n₂) :
    (k : Fin 3) → Fin (![n₀, n₁, n₂] k)
  | 0 => i
  | 1 => j
  | 2 => l

private lemma mul_diagonal_dual_col_two_eq {n₀ n₁ n₂ m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin m) K) (B : Matrix (Fin n₁) (Fin m) K)
    (C : Matrix (Fin n₂) (Fin m) K) (f : Module.Dual K (Fin n₂ → K))
    (i : Fin n₀) (j : Fin n₁) :
    (A * diagonal (fun a ↦ f (C.col a)) * Bᵀ) i j =
      f (fun l : Fin n₂ ↦ (∑ a : Fin m, outerProd (tripleCols A B C a)) (mkIdx3 i j l)) := by
  have hvec : (fun l : Fin n₂ ↦ (∑ a : Fin m, outerProd (tripleCols A B C a)) (mkIdx3 i j l)) =
      ∑ a : Fin m, (A i a * B j a) • C.col a := by
    ext l
    simp only [Finset.sum_apply, outerProd_tripleCols_apply, mkIdx3, Pi.smul_apply,
      col_apply, smul_eq_mul]
  rw [hvec, map_sum, mul_diagonal_mul_transpose_apply]
  simp only [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma mul_diagonal_dual_col_one_eq {n₀ n₁ n₂ m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin m) K) (B : Matrix (Fin n₁) (Fin m) K)
    (C : Matrix (Fin n₂) (Fin m) K) (g : Module.Dual K (Fin n₁ → K))
    (i : Fin n₀) (l : Fin n₂) :
    (A * diagonal (fun a ↦ g (B.col a)) * Cᵀ) i l =
      g (fun j : Fin n₁ ↦ (∑ a : Fin m, outerProd (tripleCols A B C a)) (mkIdx3 i j l)) := by
  have hvec : (fun j : Fin n₁ ↦ (∑ a : Fin m, outerProd (tripleCols A B C a)) (mkIdx3 i j l)) =
      ∑ a : Fin m, (A i a * C l a) • B.col a := by
    ext j
    simp only [Finset.sum_apply, outerProd_tripleCols_apply, mkIdx3, Pi.smul_apply,
      col_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hvec, map_sum, mul_diagonal_mul_transpose_apply]
  simp only [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma mul_diagonal_row_zero_eq {n₀ n₁ n₂ m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin m) K) (B : Matrix (Fin n₁) (Fin m) K)
    (C : Matrix (Fin n₂) (Fin m) K) (i : Fin n₀) (j : Fin n₁) (l : Fin n₂) :
    (B * diagonal (fun a ↦ A i a) * Cᵀ) j l =
      (∑ a : Fin m, outerProd (tripleCols A B C a)) (mkIdx3 i j l) := by
  rw [mul_diagonal_mul_transpose_apply]
  simp only [Finset.sum_apply, outerProd_tripleCols_apply, mkIdx3]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma rank_mul_diagonal_mul_transpose_le_ncard {n₀ n₁ m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin m) K) (B : Matrix (Fin n₁) (Fin m) K) (d : Fin m → K) :
    (A * diagonal d * Bᵀ).rank ≤ {b : Fin m | d b ≠ 0}.ncard := by
  have hle : (A * diagonal d * Bᵀ).rank ≤ (diagonal d).rank :=
    (rank_mul_le_left (A * diagonal d) Bᵀ).trans (rank_mul_le_right A (diagonal d))
  classical
  have hrd : (diagonal d).rank = {b : Fin m | d b ≠ 0}.ncard := by
    rw [rank_diagonal, Set.ncard_def, ← Nat.card_eq_fintype_card]
    rfl
  exact hle.trans_eq hrd

private lemma support_le_of_asymmetric_mode_two {n₀ n₁ n₂ R r : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n₀) (Fin R) K} {B : Matrix (Fin n₁) (Fin R) K}
    {C : Matrix (Fin n₂) (Fin R) K}
    {A' : Matrix (Fin n₀) (Fin r) K} {B' : Matrix (Fin n₁) (Fin r) K}
    {C' : Matrix (Fin n₂) (Fin r) K}
    (hAB : min (A.rank - A.kRank) (B.rank - B.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hminAB : R + 2 ≤ min A.kRank B.kRank + C.rank)
    (heq : ∑ b : Fin r, outerProd (tripleCols A' B' C' b) =
      ∑ a : Fin R, outerProd (tripleCols A B C a))
    (f : Module.Dual K (Fin n₂ → K))
    (hf : {b : Fin r | f (C'.col b) ≠ 0}.ncard ≤
      R - Module.finrank K (Submodule.span K (Set.range C.col)) + 1) :
    {a : Fin R | f (C.col a) ≠ 0}.ncard ≤ {b : Fin r | f (C'.col b) ≠ 0}.ncard := by
  have hmat : A * diagonal (fun a ↦ f (C.col a)) * Bᵀ =
      A' * diagonal (fun b ↦ f (C'.col b)) * B'ᵀ := by
    ext i j
    rw [mul_diagonal_dual_col_two_eq, mul_diagonal_dual_col_two_eq, heq]
  have hCr_eq : C.rank = Module.finrank K (Submodule.span K (Set.range C.col)) :=
    Matrix.rank_eq_finrank_span_cols C
  have hCr_le : C.rank ≤ R := by simpa using C.rank_le_card_width
  have hAk_le : A.kRank ≤ A.rank := A.kRank_le_rank
  have hBk_le : B.kRank ≤ B.rank := B.kRank_le_rank
  have hmax :
      2 * Fintype.card (Fin R) + 2 ≤ max (A.kRank + B.rank) (A.rank + B.kRank) + C.rank := by
    rw [Fintype.card_fin]; omega
  have hmin : Fintype.card (Fin R) + 2 ≤ min A.kRank B.kRank + C.rank := by
    simpa using hminAB
  let s := {a : Fin R | f (C.col a) ≠ 0}.ncard
  have hs_le : s ≤ Fintype.card (Fin R) := by
    simpa [s] using Set.ncard_le_ncard (Set.subset_univ {a : Fin R | f (C.col a) ≠ 0})
      Set.finite_univ
  have hex_le : kruskalColExcess A B s ≤ ({b : Fin r | f (C'.col b) ≠ 0}.ncard : ℤ) := by
    have h1 := kruskalColExcess_ncard_le_rank_mul_diagonal_mul_transpose A B (fun a ↦ f (C.col a))
    rw [hmat] at h1
    exact h1.trans (Nat.cast_le.mpr
      (rank_mul_diagonal_mul_transpose_le_ncard A' B' (fun b ↦ f (C'.col b))))
  have hs_small : s ≤ Fintype.card (Fin R) - C.rank + 1 := by
    by_contra! hgt
    have hge := kruskalColExcess_ge_of_asymmetric hmax hmin (by simpa using hCr_le)
      (by omega) hs_le
    rw [Fintype.card_fin] at hge
    rw [← hCr_eq] at hf
    omega
  have hex_eq := kruskalColExcess_eq_of_asymmetric_le hmin (by simpa using hCr_le) hs_small
  omega

private lemma support_le_of_asymmetric_mode_one {n₀ n₁ n₂ R r : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n₀) (Fin R) K} {B : Matrix (Fin n₁) (Fin R) K}
    {C : Matrix (Fin n₂) (Fin R) K}
    {A' : Matrix (Fin n₀) (Fin r) K} {B' : Matrix (Fin n₁) (Fin r) K}
    {C' : Matrix (Fin n₂) (Fin r) K}
    (hAC : min (A.rank - A.kRank) (C.rank - C.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hminAC : R + 2 ≤ min A.kRank C.kRank + B.rank)
    (heq : ∑ b : Fin r, outerProd (tripleCols A' B' C' b) =
      ∑ a : Fin R, outerProd (tripleCols A B C a))
    (g : Module.Dual K (Fin n₁ → K))
    (hg : {b : Fin r | g (B'.col b) ≠ 0}.ncard ≤
      R - Module.finrank K (Submodule.span K (Set.range B.col)) + 1) :
    {a : Fin R | g (B.col a) ≠ 0}.ncard ≤ {b : Fin r | g (B'.col b) ≠ 0}.ncard := by
  have hmat : A * diagonal (fun a ↦ g (B.col a)) * Cᵀ =
      A' * diagonal (fun b ↦ g (B'.col b)) * C'ᵀ := by
    ext i l
    rw [mul_diagonal_dual_col_one_eq, mul_diagonal_dual_col_one_eq, heq]
  have hBr_eq : B.rank = Module.finrank K (Submodule.span K (Set.range B.col)) :=
    Matrix.rank_eq_finrank_span_cols B
  have hBr_le : B.rank ≤ R := by simpa using B.rank_le_card_width
  have hAk_le : A.kRank ≤ A.rank := A.kRank_le_rank
  have hCk_le : C.kRank ≤ C.rank := C.kRank_le_rank
  have hmax :
      2 * Fintype.card (Fin R) + 2 ≤ max (A.kRank + C.rank) (A.rank + C.kRank) + B.rank := by
    rw [Fintype.card_fin]; omega
  have hmin : Fintype.card (Fin R) + 2 ≤ min A.kRank C.kRank + B.rank := by
    simpa using hminAC
  let s := {a : Fin R | g (B.col a) ≠ 0}.ncard
  have hs_le : s ≤ Fintype.card (Fin R) := by
    simpa [s] using Set.ncard_le_ncard (Set.subset_univ {a : Fin R | g (B.col a) ≠ 0})
      Set.finite_univ
  have hex_le : kruskalColExcess A C s ≤ ({b : Fin r | g (B'.col b) ≠ 0}.ncard : ℤ) := by
    have h1 := kruskalColExcess_ncard_le_rank_mul_diagonal_mul_transpose A C (fun a ↦ g (B.col a))
    rw [hmat] at h1
    exact h1.trans (Nat.cast_le.mpr
      (rank_mul_diagonal_mul_transpose_le_ncard A' C' (fun b ↦ g (B'.col b))))
  have hs_small : s ≤ Fintype.card (Fin R) - B.rank + 1 := by
    by_contra! hgt
    have hge := kruskalColExcess_ge_of_asymmetric hmax hmin (by simpa using hBr_le)
      (by omega) hs_le
    rw [Fintype.card_fin] at hge
    rw [← hBr_eq] at hg
    omega
  have hex_eq := kruskalColExcess_eq_of_asymmetric_le hmin (by simpa using hBr_le) hs_small
  omega

private lemma exists_supset_linearIndepOn_card_eq_finrank_span {W K : Type*} [Field K]
    [AddCommGroup W] [Module K W] {R : ℕ} (u : Fin R → W) {S₀ : Finset (Fin R)}
    (hS₀ : LinearIndepOn K u (S₀ : Set (Fin R))) :
    ∃ B : Finset (Fin R), S₀ ⊆ B ∧ LinearIndepOn K u (B : Set (Fin R)) ∧
      B.card = Module.finrank K (Submodule.span K (Set.range u)) := by
  classical
  let ℱ : Finset (Finset (Fin R)) :=
    Finset.univ.filter fun B ↦ S₀ ⊆ B ∧ LinearIndepOn K u (B : Set (Fin R))
  have hmem : S₀ ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hS₀⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨S₀, hmem⟩
  have hB_prop := (Finset.mem_filter.mp hBmem).2
  have hspan : Submodule.span K (u '' (B : Set (Fin R))) = Submodule.span K (Set.range u) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ B
    · exact Submodule.subset_span ⟨a, ha, rfl⟩
    · have hnot : ¬ LinearIndepOn K u ((insert a B : Finset (Fin R)) : Set (Fin R)) := by
        intro hli
        have hlt : B.card < (insert a B).card := by rw [Finset.card_insert_of_notMem ha]; omega
        have := hBmax (insert a B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hB_prop.1.trans (Finset.subset_insert a B), hli⟩)
        omega
      rw [Finset.coe_insert] at hnot
      exact (hB_prop.2.mem_span_iff).mpr (fun hli ↦ absurd hli hnot)
  have hcard : B.card = Module.finrank K (Submodule.span K (u '' (B : Set (Fin R)))) := by
    have hli : LinearIndependent K (fun i : ↥(B : Set (Fin R)) ↦ u i.1) := hB_prop.2
    rw [Set.image_eq_range]
    simpa [Set.finrank] using linearIndependent_iff_card_eq_finrank_span.mp hli
  exact ⟨B, hB_prop.1, hB_prop.2, hspan ▸ hcard⟩

private lemma exists_nonzero_scalar_of_mem_span_singleton {W K : Type*} [Field K]
    [AddCommGroup W] [Module K W] {u v : W} (hu : u ≠ 0) (h : u ∈ Submodule.span K {v}) :
    ∃ c : K, c ≠ 0 ∧ v = c • u := by
  rcases Submodule.mem_span_singleton.mp h with ⟨d, hd⟩
  have hd0 : d ≠ 0 := fun h0 ↦ hu (by rw [← hd, h0, zero_smul])
  exact ⟨d⁻¹, inv_ne_zero hd0, by rw [← hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]⟩

private lemma asymmetric_perm_eq_refl {n₀ n₁ n₂ R : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n₀) (Fin R) K} {B : Matrix (Fin n₁) (Fin R) K}
    {C : Matrix (Fin n₂) (Fin R) K}
    {A'' : Matrix (Fin n₀) (Fin R) K} {B'' : Matrix (Fin n₁) (Fin R) K}
    {C'' : Matrix (Fin n₂) (Fin R) K}
    (hminAB : R + 2 ≤ min A.kRank B.kRank + C.rank)
    (hCk2 : 2 ≤ C.kRank)
    (heq : ∑ b : Fin R, outerProd (tripleCols A'' B'' C'' b) =
      ∑ a : Fin R, outerProd (tripleCols A B C a))
    {τ : Equiv.Perm (Fin R)} {β' γ : Fin R → K}
    (hβ' : ∀ b, B''.col b = β' b • B.col (τ b))
    (hγ : ∀ b, C''.col b = γ b • C.col b) :
    τ = Equiv.refl _ := by
  classical
  apply Equiv.ext
  intro a₀
  by_contra hne
  let b₀ : Fin R := τ a₀
  have hab : a₀ ≠ b₀ := Ne.symm hne
  have hpair_li : LinearIndepOn K C.col (({a₀, b₀} : Finset (Fin R)) : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank ((Finset.card_pair hab).le.trans hCk2)
  obtain ⟨S_C, hsubS, hS_li, hS_card⟩ :=
    exists_supset_linearIndepOn_card_eq_finrank_span C.col hpair_li
  obtain ⟨φ, hφ⟩ := hS_li.linearIndependent.exists_dual_forall_apply_eq_ite
  have ha₀S : a₀ ∈ S_C := hsubS (by simp)
  have hb₀S : b₀ ∈ S_C := hsubS (by simp)
  let f : Module.Dual K (Fin n₂ → K) := φ ⟨a₀, ha₀S⟩
  have hfa₀ : f (C.col a₀) = 1 := by simpa [f] using hφ ⟨a₀, ha₀S⟩ ⟨a₀, ha₀S⟩
  have hfS : ∀ m ∈ S_C, m ≠ a₀ → f (C.col m) = 0 := fun m hm hma ↦ by
    have hne' : (⟨a₀, ha₀S⟩ : S_C) ≠ ⟨m, hm⟩ := fun h ↦ hma (congrArg Subtype.val h).symm
    simpa [f, hne'] using hφ ⟨a₀, ha₀S⟩ ⟨m, hm⟩
  let Tf : Finset (Fin R) := Finset.univ.filter fun a ↦ f (C.col a) ≠ 0
  have ha₀T : a₀ ∈ Tf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfa₀]⟩
  have hb₀T : b₀ ∉ Tf := fun hmem ↦ (Finset.mem_filter.mp hmem).2 (hfS b₀ hb₀S hab.symm)
  have hT_sub : Tf ⊆ Finset.univ \ S_C.erase a₀ := fun a ha ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun haS ↦
      (Finset.mem_filter.mp ha).2
        (hfS a (Finset.mem_of_mem_erase haS) (Finset.ne_of_mem_erase haS))⟩
  have hCr_eq : C.rank = S_C.card := (Matrix.rank_eq_finrank_span_cols C).trans hS_card.symm
  have hCr_le : C.rank ≤ R := by simpa using C.rank_le_card_width
  have hS2 : 2 ≤ S_C.card := (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsubS)
  have hT_card_le : Tf.card ≤ R - C.rank + 1 := by
    have hle := Finset.card_le_card hT_sub
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem ha₀S, ← hCr_eq] at hle
    omega
  have hTA : Tf.card + 1 ≤ A.kRank := by omega
  have hTB : Tf.card + 1 ≤ B.kRank := by omega
  have hmat : A * diagonal (fun a ↦ f (C.col a)) * Bᵀ =
      A'' * diagonal (fun b ↦ f (C''.col b)) * B''ᵀ := by
    ext i j
    rw [mul_diagonal_dual_col_two_eq, mul_diagonal_dual_col_two_eq, heq]
  let U₁ : Submodule K (Fin n₁ → K) := Submodule.span K (B.col '' (Tf : Set (Fin R)))
  let U₂ : Submodule K (Fin n₁ → K) :=
    Submodule.span K ((fun b ↦ B.col (τ b)) '' (Tf : Set (Fin R)))
  have hU₁_le_U₂ : U₁ ≤ U₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨a₁, ha₁, rfl⟩
    have ha₁T : a₁ ∈ Tf := Finset.mem_coe.mp ha₁
    have hfa₁ : f (C.col a₁) ≠ 0 := (Finset.mem_filter.mp ha₁T).2
    have hli_A : LinearIndepOn K A.col (Tf : Set (Fin R)) :=
      Module.linearIndepOn_of_card_le_kruskalRank (by rw [← A.kRank_def]; omega)
    obtain ⟨ψ, hψ⟩ := hli_A.linearIndependent.exists_dual_forall_apply_eq_ite
    let u : Fin n₀ → K := fun i ↦ ψ ⟨a₁, ha₁⟩ (Pi.single i 1)
    have hu_eval : ∀ v : Fin n₀ → K, (∑ i : Fin n₀, u i * v i) = ψ ⟨a₁, ha₁⟩ v := fun v ↦ by
      have hv : v = ∑ i : Fin n₀, v i • Pi.single i 1 := by
        ext i; simp [Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [u, map_smul, smul_eq_mul, mul_comm]
    have hvec_eq := congrArg (fun M : Matrix (Fin n₀) (Fin n₁) K ↦ u ᵥ* M) hmat
    have hlhs : u ᵥ* (A * diagonal (fun a ↦ f (C.col a)) * Bᵀ) = f (C.col a₁) • B.col a₁ := by
      ext j
      simp only [vecMul, dotProduct, col_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_diagonal_mul_transpose_apply]
      have hswap : (∑ i : Fin n₀, u i * ∑ a : Fin R, A i a * f (C.col a) * B j a) =
          ∑ a : Fin R, (∑ i : Fin n₀, u i * A i a) * (f (C.col a) * B j a) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hswap]
      have hu_col : ∀ a : Fin R, (∑ i : Fin n₀, u i * A i a) = ψ ⟨a₁, ha₁⟩ (A.col a) :=
        fun a ↦ hu_eval (A.col a)
      simp_rw [hu_col]
      rw [← Finset.sum_subset (Finset.subset_univ Tf) fun a _ ha ↦ by
        have h0 : f (C.col a) = 0 := by
          by_contra hnz; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnz⟩)
        simp [h0]]
      rw [Finset.sum_eq_single a₁]
      · have h1 : ψ ⟨a₁, ha₁⟩ (A.col a₁) = 1 := by simpa using hψ ⟨a₁, ha₁⟩ ⟨a₁, ha₁⟩
        rw [h1, one_mul]
      · intro a haT hne_a
        have hne_sub : (⟨a₁, ha₁⟩ : ↥(Tf : Set (Fin R))) ≠ ⟨a, haT⟩ :=
          fun h ↦ hne_a (congrArg Subtype.val h).symm
        have h0 : ψ ⟨a₁, ha₁⟩ (A.col a) = 0 := by simpa [hne_sub] using hψ ⟨a₁, ha₁⟩ ⟨a, haT⟩
        simp [h0]
      · intro hnot; exact absurd ha₁T hnot
    have hrhs_mem : u ᵥ* (A'' * diagonal (fun b ↦ f (C''.col b)) * B''ᵀ) ∈ U₂ := by
      have hrhs_sum : u ᵥ* (A'' * diagonal (fun b ↦ f (C''.col b)) * B''ᵀ) =
          ∑ b ∈ Tf, ((∑ i : Fin n₀, u i * A'' i b) * (γ b * f (C.col b)) * β' b) •
            B.col (τ b) := by
        ext j
        simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul]
        simp_rw [mul_diagonal_mul_transpose_apply]
        have hswap : (∑ i : Fin n₀, u i * ∑ b : Fin R, A'' i b * f (C''.col b) * B'' j b) =
            ∑ b : Fin R, (∑ i : Fin n₀, u i * A'' i b) * f (C''.col b) * B'' j b := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hswap]
        have hterm : ∀ b : Fin R, (∑ i : Fin n₀, u i * A'' i b) * f (C''.col b) * B'' j b =
            ((∑ i : Fin n₀, u i * A'' i b) * (γ b * f (C.col b)) * β' b) * B j (τ b) := fun b ↦ by
          have hb_col := congrFun (hβ' b) j
          simp only [col_apply, Pi.smul_apply, smul_eq_mul] at hb_col
          rw [hγ b, map_smul, smul_eq_mul, hb_col]
          ring
        simp_rw [hterm]
        exact (Finset.sum_subset (Finset.subset_univ Tf) fun b _ hb ↦ by
          have h0 : f (C.col b) = 0 := by
            by_contra hnz; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnz⟩)
          simp [h0]).symm
      rw [hrhs_sum]
      exact Submodule.sum_mem _ fun b hb ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
    rw [hlhs] at hvec_eq
    have hsmul_mem : f (C.col a₁) • B.col a₁ ∈ U₂ := hvec_eq ▸ hrhs_mem
    simpa [smul_smul, inv_mul_cancel₀ hfa₁] using U₂.smul_mem (f (C.col a₁))⁻¹ hsmul_mem
  have hli_B : LinearIndepOn K B.col (Tf : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank (by rw [← B.kRank_def]; omega)
  have hdim_U₁ : Module.finrank K U₁ = Tf.card := by
    have hli' : LinearIndependent K (fun x : ↥(Tf : Set (Fin R)) ↦ B.col x.1) := hli_B
    have hU₁_eq : U₁ = Submodule.span K (Set.range fun x : ↥(Tf : Set (Fin R)) ↦ B.col x.1) := by
      simp [U₁, Set.image_eq_range]
    rw [hU₁_eq]
    simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hli').symm
  have hdim_U₂_le : Module.finrank K U₂ ≤ Tf.card := by
    have hU₂_eq : U₂ = Submodule.span K ↑(Tf.image fun b ↦ B.col (τ b)) := by simp [U₂]
    rw [hU₂_eq]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hU₁_eq_U₂ : U₁ = U₂ := Submodule.eq_of_le_of_finrank_eq hU₁_le_U₂ <|
    le_antisymm (Submodule.finrank_mono hU₁_le_U₂) (hdim_U₂_le.trans_eq hdim_U₁.symm)
  have hb₀_mem : B.col b₀ ∈ U₁ :=
    hU₁_eq_U₂.symm ▸ Submodule.subset_span ⟨a₀, ha₀T, rfl⟩
  have hli_ins : LinearIndepOn K B.col ((insert b₀ Tf : Finset (Fin R)) : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank
      ((Finset.card_insert_le _ _).trans (B.kRank_def ▸ hTB))
  exact hb₀T ((hli_B.mem_span_iff).mp hb₀_mem (by simpa [Finset.coe_insert] using hli_ins))

private lemma kruskal_uniqueness_cpDecomp_asymmetric_core {n₀ n₁ n₂ R r : ℕ} {K : Type*}
    [Field K]
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K)
    (hAB : min (A.rank - A.kRank) (B.rank - B.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hAC : min (A.rank - A.kRank) (C.rank - C.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hminAB : R + 2 ≤ min A.kRank B.kRank + C.rank)
    (hminAC : R + 2 ≤ min A.kRank C.kRank + B.rank)
    (hr : r ≤ R)
    (A' : Matrix (Fin n₀) (Fin r) K) (B' : Matrix (Fin n₁) (Fin r) K)
    (C' : Matrix (Fin n₂) (Fin r) K)
    (hB'_nz : ∀ b, B'.col b ≠ 0) (hC'_nz : ∀ b, C'.col b ≠ 0)
    (heq : ∑ b : Fin r, outerProd (tripleCols A' B' C' b) =
      ∑ a : Fin R, outerProd (tripleCols A B C a)) :
    r = R ∧ ∃ (σ : Fin R ≃ Fin r) (α β γ : Fin R → K),
      (∀ a, α a * β a * γ a = 1) ∧
      (∀ a, A'.col (σ a) = α a • A.col a) ∧
      (∀ a, B'.col (σ a) = β a • B.col a) ∧
      (∀ a, C'.col (σ a) = γ a • C.col a) := by
  classical
  have hBr_le : B.rank ≤ R := by simpa using B.rank_le_card_width
  have hCr_le : C.rank ≤ R := by simpa using C.rank_le_card_width
  have hAk_le : A.kRank ≤ R := by simpa using A.kRank_le_card
  have hAk2 : 2 ≤ A.kRank := by omega
  have hBk2 : 2 ≤ B.kRank := by omega
  have hCk2 : 2 ≤ C.kRank := by omega
  have hR2 : 2 ≤ R := by omega
  have hne : Nonempty (Fin R) := ⟨⟨0, by omega⟩⟩
  have hB_nz : ∀ a, B.col a ≠ 0 := (one_le_kRank_iff (A := B)).mp (by omega)
  have hC_nz : ∀ a, C.col a ≠ 0 := (one_le_kRank_iff (A := C)).mp (by omega)
  obtain ⟨hr_eq, σC, hσC⟩ := Module.exists_equiv_mem_span_of_support_le hr hC_nz hC'_nz
    (support_le_of_asymmetric_mode_two hAB hminAB heq)
  subst hr_eq
  obtain ⟨_, σB, hσB⟩ := Module.exists_equiv_mem_span_of_support_le le_rfl hB_nz hB'_nz
    (support_le_of_asymmetric_mode_one hAC hminAC heq)
  let A'' : Matrix (Fin n₀) (Fin r) K := A'.submatrix id σC
  let B'' : Matrix (Fin n₁) (Fin r) K := B'.submatrix id σC
  let C'' : Matrix (Fin n₂) (Fin r) K := C'.submatrix id σC
  have heq'' : ∑ b : Fin r, outerProd (tripleCols A'' B'' C'' b) =
      ∑ a : Fin r, outerProd (tripleCols A B C a) := by
    have htri : ∀ b : Fin r, tripleCols A'' B'' C'' b = tripleCols A' B' C' (σC b) := fun b ↦ by
      ext k p; fin_cases k <;> rfl
    simp_rw [htri]
    exact (σC.sum_comp fun b ↦ outerProd (tripleCols A' B' C' b)).trans heq
  let τ : Equiv.Perm (Fin r) := σC.trans σB.symm
  choose β' hβ'_nz hβ'_eq using fun b ↦ exists_nonzero_scalar_of_mem_span_singleton
    (hB_nz (τ b)) (by simpa [B'', τ] using hσB (τ b))
  choose γ hγ_nz hγ_eq using fun b ↦ exists_nonzero_scalar_of_mem_span_singleton
    (hC_nz b) (by simpa [C''] using hσC b)
  have hτ_refl : τ = Equiv.refl _ :=
    asymmetric_perm_eq_refl hminAB hCk2 heq'' hβ'_eq hγ_eq
  have hB''_col : ∀ a : Fin r, B''.col a = β' a • B.col a := fun a ↦ by
    ext j
    simpa [B'', hτ_refl] using congrFun (hβ'_eq a) j
  have hA''_entry : ∀ (i : Fin n₀) (a : Fin r), A i a = β' a * γ a * A'' i a := fun i a ↦ by
    let di : Fin r → K := fun c ↦ A i c - β' c * γ c * A'' i c
    have hzero_mat : B * diagonal di * Cᵀ = 0 := by
      refine Matrix.ext fun j l ↦ ?_
      have hslice := congrFun (heq''.symm) (mkIdx3 i j l)
      rw [← mul_diagonal_row_zero_eq A B C i j l, ← mul_diagonal_row_zero_eq A'' B'' C'' i j l,
        mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply] at hslice
      rw [mul_diagonal_mul_transpose_apply, Matrix.zero_apply]
      simp only [di]
      have hrhs_simp : (∑ c : Fin r, B'' j c * A'' i c * C'' l c) =
          ∑ c : Fin r, B j c * (β' c * γ c * A'' i c) * C l c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hb := congrFun (hB''_col c) j
        have hc := congrFun (hγ_eq c) l
        simp only [col_apply, Pi.smul_apply, smul_eq_mul] at hb hc
        change C'' l c = γ c * C l c at hc
        rw [hb, hc]; ring
      rw [hrhs_simp] at hslice
      have hdiff : (∑ c : Fin r, B j c * (A i c - β' c * γ c * A'' i c) * C l c) =
          (∑ c : Fin r, B j c * A i c * C l c) -
            ∑ c : Fin r, B j c * (β' c * γ c * A'' i c) * C l c := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hdiff, hslice, sub_self]
    have hdi_zero : {c : Fin r | di c ≠ 0}.ncard = 0 := by
      by_contra hpos
      have hs1 : 1 ≤ {c : Fin r | di c ≠ 0}.ncard := Nat.pos_of_ne_zero hpos
      have hs_le : {c : Fin r | di c ≠ 0}.ncard ≤ Fintype.card (Fin r) := by
        simpa using Set.ncard_le_ncard (Set.subset_univ {c : Fin r | di c ≠ 0}) Set.finite_univ
      have hBC_sum : Fintype.card (Fin r) + 1 ≤ B.kRank + C.rank := by
        rw [Fintype.card_fin]; omega
      have hge1 := one_le_kruskalColExcess_of_kRank_add_rank (A := B) (B := C)
        hBC_sum (by omega) hs1 hs_le
      have hle0 := kruskalColExcess_ncard_le_rank_mul_diagonal_mul_transpose B C di
      rw [hzero_mat, Matrix.rank_zero] at hle0
      omega
    have hdi_c : di a = 0 := by
      by_contra hnz
      have hempty : {c : Fin r | di c ≠ 0} = ∅ :=
        (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hdi_zero
      exact Set.eq_empty_iff_forall_notMem.mp hempty a hnz
    exact sub_eq_zero.mp hdi_c
  let α : Fin r → K := fun a ↦ (β' a * γ a)⁻¹
  refine ⟨rfl, σC, α, β', γ,
    fun a ↦ by rw [mul_assoc]; exact inv_mul_cancel₀ (mul_ne_zero (hβ'_nz a) (hγ_nz a)),
    fun a ↦ ?_, fun a ↦ hB''_col a, fun a ↦ hγ_eq a⟩
  ext i
  simp only [col_apply, Pi.smul_apply, smul_eq_mul, α]
  rw [hA''_entry i a, inv_mul_cancel_left₀ (mul_ne_zero (hβ'_nz a) (hγ_nz a))]
  rfl

/-- **Kruskal's asymmetric uniqueness theorem for $3$-way CP decompositions** (Kruskal 1977,
p. 126): for factor matrices `A`, `B`, `C` of width `R` satisfying the four asymmetric rank and
Kruskal-rank inequalities, the tensor `∑ a, outerProd (tripleCols A B C a)` has CP rank `R`, and
any competing decomposition `(A', B', C')` of width `r ≤ R` satisfies `r = R` and agrees with
`(A, B, C)` up to a column bijection `σ : Fin R ≃ Fin r` and column scalings
`α a * β a * γ a = 1`. -/
theorem kruskal_uniqueness_cpDecomp_asymmetric {n₀ n₁ n₂ R r : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K)
    (hAB : min (A.rank - A.kRank) (B.rank - B.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hAC : min (A.rank - A.kRank) (C.rank - C.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hminAB : R + 2 ≤ min A.kRank B.kRank + C.rank)
    (hminAC : R + 2 ≤ min A.kRank C.kRank + B.rank)
    (hr : r ≤ R)
    (A' : Matrix (Fin n₀) (Fin r) K) (B' : Matrix (Fin n₁) (Fin r) K)
    (C' : Matrix (Fin n₂) (Fin r) K)
    (heq : ∑ b : Fin r, outerProd (tripleCols A' B' C' b) =
      ∑ a : Fin R, outerProd (tripleCols A B C a)) :
    cpRank (∑ a : Fin R, outerProd (tripleCols A B C a)) = R ∧
      r = R ∧ ∃ (σ : Fin R ≃ Fin r) (α β γ : Fin R → K),
        (∀ a, α a * β a * γ a = 1) ∧
        (∀ a, A'.col (σ a) = α a • A.col a) ∧
        (∀ a, B'.col (σ a) = β a • B.col a) ∧
        (∀ a, C'.col (σ a) = γ a • C.col a) := by
  classical
  have huniq_any : ∀ {q : ℕ} (hq : q ≤ R)
      (A₁ : Matrix (Fin n₀) (Fin q) K) (B₁ : Matrix (Fin n₁) (Fin q) K)
      (C₁ : Matrix (Fin n₂) (Fin q) K),
      ∑ b : Fin q, outerProd (tripleCols A₁ B₁ C₁ b) =
        ∑ a : Fin R, outerProd (tripleCols A B C a) →
      q = R ∧ ∃ (σ : Fin R ≃ Fin q) (α β γ : Fin R → K),
        (∀ a, α a * β a * γ a = 1) ∧
        (∀ a, A₁.col (σ a) = α a • A.col a) ∧
        (∀ a, B₁.col (σ a) = β a • B.col a) ∧
        (∀ a, C₁.col (σ a) = γ a • C.col a) := by
    intro q hq A₁ B₁ C₁ heq₁
    let S : Finset (Fin q) := Finset.univ.filter fun b ↦ B₁.col b ≠ 0 ∧ C₁.col b ≠ 0
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let A₀ : Matrix (Fin n₀) (Fin S.card) K := A₁.submatrix id (fun c ↦ (eS c).1)
    let B₀ : Matrix (Fin n₁) (Fin S.card) K := B₁.submatrix id (fun c ↦ (eS c).1)
    let C₀ : Matrix (Fin n₂) (Fin S.card) K := C₁.submatrix id (fun c ↦ (eS c).1)
    have hScard_le : S.card ≤ R := (by simpa using Finset.card_le_univ S : S.card ≤ q).trans hq
    have hB₀ : ∀ c, B₀.col c ≠ 0 := fun c ↦ (Finset.mem_filter.mp (eS c).2).2.1
    have hC₀ : ∀ c, C₀.col c ≠ 0 := fun c ↦ (Finset.mem_filter.mp (eS c).2).2.2
    have heq₀ : ∑ c : Fin S.card, outerProd (tripleCols A₀ B₀ C₀ c) =
        ∑ a : Fin R, outerProd (tripleCols A B C a) := by
      have htri : ∀ c : Fin S.card,
          tripleCols A₀ B₀ C₀ c = tripleCols A₁ B₁ C₁ (eS c).1 := fun c ↦ by
        ext k p; fin_cases k <;> rfl
      simp_rw [htri]
      rw [eS.sum_comp (fun b : S ↦ outerProd (tripleCols A₁ B₁ C₁ b.1)),
        Finset.sum_coe_sort S (fun b : Fin q ↦ outerProd (tripleCols A₁ B₁ C₁ b))]
      refine (Finset.sum_subset (Finset.subset_univ S) fun b _ hb ↦ ?_).trans heq₁
      ext p
      rw [outerProd_tripleCols_apply, Pi.zero_apply]
      by_cases hBb : B₁.col b = 0
      · have h0 : B₁ (p 1) b = 0 := congrFun hBb (p 1)
        simp [h0]
      · have hCb : C₁.col b = 0 := by
          by_contra hnz; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hBb, hnz⟩)
        have h0 : C₁ (p 2) b = 0 := congrFun hCb (p 2)
        simp [h0]
    obtain ⟨hS_eq, -⟩ := kruskal_uniqueness_cpDecomp_asymmetric_core A B C
      hAB hAC hminAB hminAC hScard_le A₀ B₀ C₀ hB₀ hC₀ heq₀
    have hq_le_S : q ≤ S.card := by omega
    have hS_le_q : S.card ≤ q := by simpa using Finset.card_le_univ S
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
    have hB₁_nz : ∀ b, B₁.col b ≠ 0 := fun b ↦
      (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ b)).2.1
    have hC₁_nz : ∀ b, C₁.col b ≠ 0 := fun b ↦
      (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ b)).2.2
    exact kruskal_uniqueness_cpDecomp_asymmetric_core A B C
      hAB hAC hminAB hminAC hq A₁ B₁ C₁ hB₁_nz hC₁_nz heq₁
  have hcp : cpRank (∑ a : Fin R, outerProd (tripleCols A B C a)) = R := by
    let T := ∑ a : Fin R, outerProd (tripleCols A B C a)
    have hle : cpRank T ≤ R := cpRank_le_of_isCPDecomp
      ((isCPDecomp_iff_unweighted (by decide : 0 < 3)).mpr ⟨tripleCols A B C, rfl⟩)
    obtain ⟨u, hu⟩ := (isCPDecomp_iff_unweighted (by decide : 0 < 3)).mp
      ((cpRank_le_iff (A := T)).mp le_rfl)
    let A₂ : Matrix (Fin n₀) (Fin (cpRank T)) K := Matrix.of fun i b ↦ u b 0 i
    let B₂ : Matrix (Fin n₁) (Fin (cpRank T)) K := Matrix.of fun j b ↦ u b 1 j
    let C₂ : Matrix (Fin n₂) (Fin (cpRank T)) K := Matrix.of fun l b ↦ u b 2 l
    have htri : ∀ b, tripleCols A₂ B₂ C₂ b = u b := fun b ↦ by
      ext k p; fin_cases k <;> rfl
    have heq₂ : ∑ b : Fin (cpRank T), outerProd (tripleCols A₂ B₂ C₂ b) = T := by
      simp_rw [htri]; exact hu.symm
    exact (huniq_any hle A₂ B₂ C₂ heq₂).1
  exact ⟨hcp, huniq_any hr A' B' C' heq⟩

/-- Under Kruskal's asymmetric rank and Kruskal-rank hypotheses, the coordinate tensor
`∑ a, outerProd (tripleCols A B C a)` has exact CP rank `R`. -/
theorem cpRank_eq_of_kruskal_asymmetric {n₀ n₁ n₂ R : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K)
    (hAB : min (A.rank - A.kRank) (B.rank - B.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hAC : min (A.rank - A.kRank) (C.rank - C.kRank) + (2 * R + 2) ≤
      A.rank + B.rank + C.rank)
    (hminAB : R + 2 ≤ min A.kRank B.kRank + C.rank)
    (hminAC : R + 2 ≤ min A.kRank C.kRank + B.rank) :
    cpRank (∑ a : Fin R, outerProd (tripleCols A B C a)) = R :=
  (kruskal_uniqueness_cpDecomp_asymmetric A B C hAB hAC hminAB hminAC le_rfl A B C rfl).1

end AsymmetricUniqueness

end Matrix

namespace PiTensorProduct

section AsymmetricUniqueness

variable {K : Type*} [Field K] {V : Fin 3 → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

private lemma finrank_span_range_comp_of_injective {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] {R : ℕ} {f : W₁ →ₗ[K] W₂} (hf : Function.Injective f)
    (u : Fin R → W₁) :
    Module.finrank K (Submodule.span K (Set.range (f ∘ u))) =
      Module.finrank K (Submodule.span K (Set.range u)) := by
  let U : Submodule K W₁ := Submodule.span K (Set.range u)
  have hmap : U.map f = Submodule.span K (Set.range (f ∘ u)) := by
    dsimp only [U]
    rw [LinearMap.map_span, ← Set.range_comp]
  have hrange : LinearMap.range (f.domRestrict U) = U.map f := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists, Submodule.mem_map]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ ⟨a, ha, hfa⟩, fun ⟨a, ha, hfa⟩ ↦ ⟨a, ha, hfa⟩⟩
  have hinj : Function.Injective (f.domRestrict U) :=
    fun x y hxy ↦ Subtype.ext (hf hxy)
  rw [← hmap, ← hrange]
  exact (LinearEquiv.ofInjective (f.domRestrict U) hinj).finrank_eq.symm

/-- Factor-tuple Segre-scaling form of **Kruskal's asymmetric uniqueness theorem**
(Kruskal 1977, p. 126) over arbitrary fields and vector spaces: for `x : Fin R → ∀ j : Fin 3, V j`
satisfying the four asymmetric span-dimension and Kruskal-rank inequalities, any competing family
`y : Fin r → ∀ j : Fin 3, V j` (`r ≤ R`, with no nonzero assumption on `y`) having the same
3-way tensor sum forces `r = R` and matches `x` up to a bijection `σ : Fin R ≃ Fin r` and
Segre scalings `∏ j, μ a j = 1`. -/
theorem exists_perm_segreScaleEquiv_of_kruskal_asymmetric {R r : ℕ} (hr : r ≤ R)
    {x : Fin R → ∀ j : Fin 3, V j} {y : Fin r → ∀ j : Fin 3, V j}
    (hsum : ∑ b : Fin r, (⨂ₜ[K] j, y b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    (h01 : min (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) -
        Module.kruskalRank K (fun a ↦ x a 0))
      (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) -
        Module.kruskalRank K (fun a ↦ x a 1)) + (2 * R + 2) ≤
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (h02 : min (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) -
        Module.kruskalRank K (fun a ↦ x a 0))
      (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) -
        Module.kruskalRank K (fun a ↦ x a 2)) + (2 * R + 2) ≤
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (hmin01 : R + 2 ≤
      min (Module.kruskalRank K (fun a ↦ x a 0))
        (Module.kruskalRank K (fun a ↦ x a 1)) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (hmin02 : R + 2 ≤
      min (Module.kruskalRank K (fun a ↦ x a 0))
        (Module.kruskalRank K (fun a ↦ x a 2)) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1)))) :
    r = R ∧ ∃ (σ : Fin R ≃ Fin r),
      (∀ a : Fin R, SegreScaleEquiv K (y (σ a)) (x a)) ∧
      ∃ (μ : Fin R → Fin 3 → K),
        (∀ a j, μ a j ≠ 0) ∧ (∀ a, ∏ j : Fin 3, μ a j = 1) ∧
          ∀ a j, y (σ a) j = μ a j • x a j := by
  classical
  let U : ∀ j : Fin 3, Submodule K (V j) := fun j ↦
    Submodule.span K (Set.range (fun a ↦ x a j) ∪ Set.range (fun b ↦ y b j))
  have hfinU : ∀ j : Fin 3, Module.Finite K (U j) := fun j ↦
    FiniteDimensional.span_of_finite K
      ((Set.finite_range (fun a ↦ x a j)).union (Set.finite_range (fun b ↦ y b j)))
  let n : Fin 3 → ℕ := fun j ↦ Module.finrank K (U j)
  let bU : ∀ j : Fin 3, Module.Basis (Fin (n j)) K (U j) := fun j ↦ by
    have := hfinU j
    exact Module.finBasis K (U j)
  choose ret hret using fun j : Fin 3 ↦
    LinearMap.exists_leftInverse_of_injective (U j).subtype (Submodule.ker_subtype (U j))
  let π : ∀ j : Fin 3, V j →ₗ[K] (Fin (n j) → K) := fun j ↦
    (bU j).equivFun.toLinearMap.comp (ret j)
  let ι : ∀ j : Fin 3, (Fin (n j) → K) →ₗ[K] V j := fun j ↦
    (U j).subtype.comp (bU j).equivFun.symm.toLinearMap
  have hι_inj : ∀ j : Fin 3, Function.Injective (ι j) := fun j ↦
    (Subtype.val_injective).comp (bU j).equivFun.symm.injective
  have hι_π : ∀ (j : Fin 3) {v : V j}, v ∈ U j → ι j (π j v) = v := fun j {v} hv ↦ by
    have hr : ret j ((U j).subtype ⟨v, hv⟩) = ⟨v, hv⟩ :=
      LinearMap.congr_fun (hret j) ⟨v, hv⟩
    dsimp only [ι, π]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change ((U j).subtype ((bU j).equivFun.symm ((bU j).equivFun (ret j v)))) = v
    rw [show ret j v = ⟨v, hv⟩ from hr, LinearEquiv.symm_apply_apply]
    rfl
  have hx_mem : ∀ (a : Fin R) (j : Fin 3), x a j ∈ U j := fun a j ↦
    Submodule.subset_span (Or.inl ⟨a, rfl⟩)
  have hy_mem : ∀ (b : Fin r) (j : Fin 3), y b j ∈ U j := fun b j ↦
    Submodule.subset_span (Or.inr ⟨b, rfl⟩)
  let nVec : Fin 3 → ℕ := ![n 0, n 1, n 2]
  let A : Matrix (Fin (n 0)) (Fin R) K := Matrix.of fun i a ↦ π 0 (x a 0) i
  let B : Matrix (Fin (n 1)) (Fin R) K := Matrix.of fun i a ↦ π 1 (x a 1) i
  let C : Matrix (Fin (n 2)) (Fin R) K := Matrix.of fun i a ↦ π 2 (x a 2) i
  let A' : Matrix (Fin (n 0)) (Fin r) K := Matrix.of fun i b ↦ π 0 (y b 0) i
  let B' : Matrix (Fin (n 1)) (Fin r) K := Matrix.of fun i b ↦ π 1 (y b 1) i
  let C' : Matrix (Fin (n 2)) (Fin r) K := Matrix.of fun i b ↦ π 2 (y b 2) i
  have hA_comp : ι 0 ∘ A.col = fun a ↦ x a 0 := funext fun a ↦ by
    have hc : A.col a = π 0 (x a 0) := by ext i; rfl
    simpa [hc] using hι_π 0 (hx_mem a 0)
  have hB_comp : ι 1 ∘ B.col = fun a ↦ x a 1 := funext fun a ↦ by
    have hc : B.col a = π 1 (x a 1) := by ext i; rfl
    simpa [hc] using hι_π 1 (hx_mem a 1)
  have hC_comp : ι 2 ∘ C.col = fun a ↦ x a 2 := funext fun a ↦ by
    have hc : C.col a = π 2 (x a 2) := by ext i; rfl
    simpa [hc] using hι_π 2 (hx_mem a 2)
  have hAk : A.kRank = Module.kruskalRank K (fun a ↦ x a 0) := by
    rw [Matrix.kRank_def, ← hA_comp, Module.kruskalRank_comp_of_injective (hι_inj 0)]
  have hBk : B.kRank = Module.kruskalRank K (fun a ↦ x a 1) := by
    rw [Matrix.kRank_def, ← hB_comp, Module.kruskalRank_comp_of_injective (hι_inj 1)]
  have hCk : C.kRank = Module.kruskalRank K (fun a ↦ x a 2) := by
    rw [Matrix.kRank_def, ← hC_comp, Module.kruskalRank_comp_of_injective (hι_inj 2)]
  have hAr : A.rank = Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hA_comp,
      finrank_span_range_comp_of_injective (hι_inj 0)]
  have hBr : B.rank = Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hB_comp,
      finrank_span_range_comp_of_injective (hι_inj 1)]
  have hCr : C.rank = Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hC_comp,
      finrank_span_range_comp_of_injective (hι_inj 2)]
  let eFin : ∀ j : Fin 3, (Fin (n j) → K) →ₗ[K] (Fin (nVec j) → K)
    | 0 => LinearMap.id
    | 1 => LinearMap.id
    | 2 => LinearMap.id
  have hsum_coord : ∑ b : Fin r, Matrix.outerProd (Matrix.tripleCols A' B' C' b) =
      ∑ a : Fin R, Matrix.outerProd (Matrix.tripleCols A B C a) := by
    have hmap := congrArg (PiTensorProduct.map fun j ↦ (eFin j).comp (π j)) hsum
    have heq_tprod : ∑ b : Fin r, (⨂ₜ[K] j : Fin 3, Matrix.tripleCols A' B' C' b j) =
        ∑ a : Fin R, (⨂ₜ[K] j : Fin 3, Matrix.tripleCols A B C a j) := by
      have hL : ∀ b : Fin r, (fun j : Fin 3 ↦ eFin j (π j (y b j))) =
          Matrix.tripleCols A' B' C' b := fun b ↦ by
        ext j i; fin_cases j <;> rfl
      have hR : ∀ a : Fin R, (fun j : Fin 3 ↦ eFin j (π j (x a j))) =
          Matrix.tripleCols A B C a := fun a ↦ by
        ext j i; fin_cases j <;> rfl
      simpa only [map_sum, PiTensorProduct.map_tprod, LinearMap.comp_apply, hL, hR] using hmap
    have heval := congrArg (PiTensorProduct.piFunEquiv (R := K) (fun j : Fin 3 ↦ Fin (nVec j)))
      heq_tprod
    simp only [map_sum, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap] at heval
    have hout : ∀ (u : (j : Fin 3) → Fin (nVec j) → K),
        coordSegreMap K (fun j ↦ Fin (nVec j)) u = Matrix.outerProd u := fun u ↦ by
      ext p; rw [Matrix.outerProd_apply, coordSegreMap_apply]
    simpa only [hout] using heval
  obtain ⟨_, hr_eq, σ, α, β, γ, hprod, hA_eq, hB_eq, hC_eq⟩ :=
    Matrix.kruskal_uniqueness_cpDecomp_asymmetric A B C
      (by rwa [hAr, hAk, hBr, hBk, hCr])
      (by rwa [hAr, hAk, hBr, hCr, hCk])
      (by rwa [hAk, hBk, hCr])
      (by rwa [hAk, hCk, hBr])
      hr A' B' C' hsum_coord
  let μ : Fin R → Fin 3 → K := fun a ↦ ![α a, β a, γ a]
  have hμ_prod : ∀ a : Fin R, ∏ j : Fin 3, μ a j = 1 := fun a ↦ by
    simpa [μ, Fin.prod_univ_three, ← mul_assoc] using hprod a
  have hμ_nz : ∀ (a : Fin R) (j : Fin 3), μ a j ≠ 0 := fun a j h0 ↦
    one_ne_zero ((hμ_prod a).symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) h0))
  have hμ_vec : ∀ (a : Fin R) (j : Fin 3), y (σ a) j = μ a j • x a j := fun a j ↦ by
    fin_cases j
    · have hc := congrArg (ι 0) (hA_eq a)
      have h1 : A'.col (σ a) = π 0 (y (σ a) 0) := by ext i; rfl
      have h2 : A.col a = π 0 (x a 0) := by ext i; rfl
      rw [h1, h2, map_smul, hι_π 0 (hy_mem (σ a) 0), hι_π 0 (hx_mem a 0)] at hc
      exact hc
    · have hc := congrArg (ι 1) (hB_eq a)
      have h1 : B'.col (σ a) = π 1 (y (σ a) 1) := by ext i; rfl
      have h2 : B.col a = π 1 (x a 1) := by ext i; rfl
      rw [h1, h2, map_smul, hι_π 1 (hy_mem (σ a) 1), hι_π 1 (hx_mem a 1)] at hc
      exact hc
    · have hc := congrArg (ι 2) (hC_eq a)
      have h1 : C'.col (σ a) = π 2 (y (σ a) 2) := by ext i; rfl
      have h2 : C.col a = π 2 (x a 2) := by ext i; rfl
      rw [h1, h2, map_smul, hι_π 2 (hy_mem (σ a) 2), hι_π 2 (hx_mem a 2)] at hc
      exact hc
  exact ⟨hr_eq, σ, fun a ↦ ⟨μ a, hμ_prod a, hμ_vec a⟩, μ, hμ_nz, hμ_prod, hμ_vec⟩

/-- **Kruskal's asymmetric uniqueness theorem** (Kruskal 1977, p. 126) on `PiTensorProduct`:
under the four asymmetric span-dimension and Kruskal-rank inequalities, `a ↦ ⨂ₜ[K] j, x a j` is a
unique tensor-rank decomposition of its sum. -/
theorem isUniqueTensorRankDecomp_of_kruskal_asymmetric {R : ℕ}
    {x : Fin R → ∀ j : Fin 3, V j}
    (h01 : min (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) -
        Module.kruskalRank K (fun a ↦ x a 0))
      (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) -
        Module.kruskalRank K (fun a ↦ x a 1)) + (2 * R + 2) ≤
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (h02 : min (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) -
        Module.kruskalRank K (fun a ↦ x a 0))
      (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) -
        Module.kruskalRank K (fun a ↦ x a 2)) + (2 * R + 2) ≤
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (hmin01 : R + 2 ≤
      min (Module.kruskalRank K (fun a ↦ x a 0))
        (Module.kruskalRank K (fun a ↦ x a 1)) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (hmin02 : R + 2 ≤
      min (Module.kruskalRank K (fun a ↦ x a 0))
        (Module.kruskalRank K (fun a ↦ x a 2)) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1)))) :
    IsUniqueTensorRankDecomp K (fun a ↦ ⨂ₜ[K] j, x a j) := by
  classical
  have hr2_le : Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) ≤ R := by
    simpa only [Set.finrank, Fintype.card_fin] using
      finrank_range_le_card (R := K) (fun a : Fin R ↦ x a 2)
  have hr1_le : Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) ≤ R := by
    simpa only [Set.finrank, Fintype.card_fin] using
      finrank_range_le_card (R := K) (fun a : Fin R ↦ x a 1)
  have hk0_le : Module.kruskalRank K (fun a ↦ x a 0) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 0)
  have hk0_ge : 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) := by omega
  have hk1_ge : 2 ≤ Module.kruskalRank K (fun a ↦ x a 1) := by omega
  have hk2_ge : 2 ≤ Module.kruskalRank K (fun a ↦ x a 2) := by omega
  have hne : Nonempty (Fin R) := ⟨⟨0, by omega⟩⟩
  have hx_nz : ∀ a : Fin R, x a ∈ NonzeroFactors V := fun a j ↦ by
    fin_cases j
    · exact (Module.one_le_kruskalRank_iff (K := K) (u := fun b ↦ x b 0)).mp
        (Nat.one_le_of_lt hk0_ge) a
    · exact (Module.one_le_kruskalRank_iff (K := K) (u := fun b ↦ x b 1)).mp
        (Nat.one_le_of_lt hk1_ge) a
    · exact (Module.one_le_kruskalRank_iff (K := K) (u := fun b ↦ x b 2)).mp
        (Nat.one_le_of_lt hk2_ge) a
  refine ⟨fun a ↦ ⟨x a, hx_nz a, rfl⟩, fun r y_ten hr hy_mem hsum ↦ ?_⟩
  have hrR : r ≤ R := by simpa using hr
  choose y _ hy_eq using fun b ↦ mem_puncturedSegreCone_iff.mp (hy_mem b)
  have hsum_y : ∑ b : Fin r, (⨂ₜ[K] j, y b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j) :=
    (Finset.sum_congr rfl fun b _ ↦ hy_eq b).trans hsum
  obtain ⟨hr_eq, σ, hsegre, -⟩ := exists_perm_segreScaleEquiv_of_kruskal_asymmetric
    hrR hsum_y h01 h02 hmin01 hmin02
  subst hr_eq
  refine ⟨σ.symm, fun b ↦ ?_⟩
  rw [← hy_eq b]
  simpa using (hsegre (σ.symm b)).tprod_eq

/-- Under Kruskal's asymmetric span-dimension and Kruskal-rank hypotheses, the tensor rank of
`∑ a : Fin R, ⨂ₜ[K] j, x a j` equals `R`. -/
theorem tensorRank_eq_of_kruskal_asymmetric {R : ℕ}
    {x : Fin R → ∀ j : Fin 3, V j}
    (h01 : min (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) -
        Module.kruskalRank K (fun a ↦ x a 0))
      (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) -
        Module.kruskalRank K (fun a ↦ x a 1)) + (2 * R + 2) ≤
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (h02 : min (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) -
        Module.kruskalRank K (fun a ↦ x a 0))
      (Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) -
        Module.kruskalRank K (fun a ↦ x a 2)) + (2 * R + 2) ≤
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 0))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1))) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (hmin01 : R + 2 ≤
      min (Module.kruskalRank K (fun a ↦ x a 0))
        (Module.kruskalRank K (fun a ↦ x a 1)) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))))
    (hmin02 : R + 2 ≤
      min (Module.kruskalRank K (fun a ↦ x a 0))
        (Module.kruskalRank K (fun a ↦ x a 2)) +
        Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 1)))) :
    tensorRank K V (∑ a : Fin R, ⨂ₜ[K] j, x a j) = R := by
  simpa using
    (isUniqueTensorRankDecomp_of_kruskal_asymmetric h01 h02 hmin01 hmin02).tensorRank_eq_card

end AsymmetricUniqueness

end PiTensorProduct

/-! ### 3. Concrete rational witnesses -/

namespace Matrix

section Witnesses

/-- Concrete rational witness for Kruskal's rank lemma on `Matrix (Fin 2) (Fin 3) ℚ`: for
`A = [e₀, e₁, e₀ + e₁]`, `kruskalColExcess A A 2 = 2` is attained with equality by `d = ![1, 1, 0]`,
while `kruskalColExcess A A 3 = 1 < 2 = (A * diagonal d' * Aᵀ).rank` for `d' = ![1, 1, -1]` shows
strict inequality can hold. -/
theorem exists_kruskalColExcess_rank_lemma_witness_rat :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℚ) (d d' : Fin 3 → ℚ),
      A.rank = 2 ∧ A.kRank = 2 ∧
      (Finset.univ.filter fun j ↦ d j ≠ 0).card = 2 ∧
      kruskalColExcess A A 2 = 2 ∧
      (A * diagonal d * Aᵀ).rank = 2 ∧
      (Finset.univ.filter fun j ↦ d' j ≠ 0).card = 3 ∧
      kruskalColExcess A A 3 = 1 ∧
      (A * diagonal d' * Aᵀ).rank = 2 := by
  let A : Matrix (Fin 2) (Fin 3) ℚ :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then 1 else 0)
      else if j = 1 then (if i = 1 then 1 else 0) else 1
  let d : Fin 3 → ℚ := ![1, 1, 0]
  let d' : Fin 3 → ℚ := ![1, 1, -1]
  have hAr_le : A.rank ≤ 2 := by simpa using A.rank_le_card_height
  have hAk_ge : 2 ≤ A.kRank := by
    rw [two_le_kRank_iff (by simp)]
    refine ⟨fun j h0 ↦ ?_, fun i j hij hmem ↦ ?_⟩
    · fin_cases j
      · have := congrFun h0 0; norm_num [A] at this
      · have := congrFun h0 1; norm_num [A] at this
      · have := congrFun h0 0; norm_num [A] at this
    · rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have h0 := congrFun hc 0; have h1 := congrFun hc 1
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp_all [col_apply, A]
  have hAk_le : A.kRank ≤ A.rank := A.kRank_le_rank
  have hAr : A.rank = 2 := by omega
  have hAk : A.kRank = 2 := by omega
  have hd_card : (Finset.univ.filter fun j ↦ d j ≠ 0).card = 2 := by
    have hf : (Finset.univ.filter fun j ↦ d j ≠ 0) = ({0, 1} : Finset (Fin 3)) := by
      ext j; fin_cases j <;> simp [d]
    rw [hf]; decide
  have hd'_card : (Finset.univ.filter fun j ↦ d' j ≠ 0).card = 3 := by
    have hf : (Finset.univ.filter fun j ↦ d' j ≠ 0) = Finset.univ := by
      ext j; fin_cases j <;> simp [d']
    simp [hf]
  have hex2 : kruskalColExcess A A 2 = 2 :=
    kruskalColExcess_eq_of_le_kRank (by omega) (by omega)
  have hprod_d : A * diagonal d * Aᵀ = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    rw [mul_diagonal_mul_transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [A, d, Fin.sum_univ_three]
  have hr_d : (A * diagonal d * Aᵀ).rank = 2 := by simp [hprod_d]
  have hex3 : kruskalColExcess A A 3 = 1 := by
    have hsub_eq : ∀ S : Finset (Fin 3), S.card = 3 →
        (A.submatrix id (Subtype.val : S → Fin 3)).rank = 2 := fun S hS ↦ by
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
      subst hS_univ
      let eU : ↥(Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
        { toFun := Subtype.val
          invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub : A.submatrix id (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) =
          A.submatrix (Equiv.refl _) eU := rfl
      rw [hsub, rank_submatrix, hAr]
    refine le_antisymm ?_ ?_
    · have hle := kruskalColExcess_le_of_card_eq A A
        (by simp : (Finset.univ : Finset (Fin 3)).card = 3)
      rw [hsub_eq Finset.univ (by simp)] at hle
      omega
    · rw [le_kruskalColExcess_iff (by simp)]
      intro S hS
      rw [hsub_eq S hS]
      omega
  have hr_d' : (A * diagonal d' * Aᵀ).rank = 2 := by
    let P : Matrix (Fin 2) (Fin 2) ℚ := A * diagonal d' * Aᵀ
    have hP_inv : P * (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (-1 : ℚ)) = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      simp_rw [show ∀ k : Fin 2, P i k = ∑ c : Fin 3, A i c * d' c * A k c from
        fun k ↦ mul_diagonal_mul_transpose_apply A A d' i k]
      fin_cases i <;> fin_cases j <;> simp [A, d', Fin.sum_univ_three, Fin.sum_univ_two]
    refine le_antisymm (by simpa using P.rank_le_card_height) ?_
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℚ).rank ≤ P.rank := by
      simpa only [hP_inv] using
        rank_mul_le_left P (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (-1 : ℚ))
    simpa using h2
  exact ⟨A, d, d', hAr, hAk, hd_card, hex2, hr_d, hd'_card, hex3, hr_d'⟩

/-- Rational separation witness at `R = 5` (Kruskal 1977, p. 126): `A` and `C = A` in
`Matrix (Fin 4) (Fin 5) ℚ` have `rank = 4` and `kRank = 3`, while `B = 1` in
`Matrix (Fin 5) (Fin 5) ℚ` has `rank = 5` and `kRank = 5`. The symmetric Kruskal sum
`A.kRank + B.kRank + C.kRank = 11 < 12 = 2 * 5 + 2` strictly fails, whereas all four asymmetric
hypotheses hold, certifying `cpRank = 5` and unique tensor-rank decomposition. -/
theorem exists_asymmetric_not_symmetric_kruskal_witness_rat :
    ∃ (A : Matrix (Fin 4) (Fin 5) ℚ) (B : Matrix (Fin 5) (Fin 5) ℚ)
      (C : Matrix (Fin 4) (Fin 5) ℚ),
      A.rank = 4 ∧ A.kRank = 3 ∧
      B.rank = 5 ∧ B.kRank = 5 ∧
      C.rank = 4 ∧ C.kRank = 3 ∧
      A.kRank + B.kRank + C.kRank < 2 * 5 + 2 ∧
      min (A.rank - A.kRank) (B.rank - B.kRank) + (2 * 5 + 2) ≤ A.rank + B.rank + C.rank ∧
      min (A.rank - A.kRank) (C.rank - C.kRank) + (2 * 5 + 2) ≤ A.rank + B.rank + C.rank ∧
      5 + 2 ≤ min A.kRank B.kRank + C.rank ∧
      5 + 2 ≤ min A.kRank C.kRank + B.rank ∧
      cpRank (∑ a : Fin 5, outerProd (tripleCols A B C a)) = 5 ∧
      PiTensorProduct.IsUniqueTensorRankDecomp ℚ
        (fun a : Fin 5 ↦ ⨂ₜ[ℚ] k : Fin 3, tripleCols A B C a k) := by
  let A : Matrix (Fin 4) (Fin 5) ℚ :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then 1 else 0)
      else if j = 1 then (if i = 1 then 1 else 0)
      else if j = 2 then (if i = 2 then 1 else 0)
      else if j = 3 then (if i = 3 then 0 else 1)
      else (if i = 3 then 1 else 0)
  let B : Matrix (Fin 5) (Fin 5) ℚ := 1
  let C : Matrix (Fin 4) (Fin 5) ℚ := A
  have hAr : A.rank = 4 := by
    refine le_antisymm (by simpa using A.rank_le_card_height) ?_
    have hsub : A.submatrix id ![0, 1, 2, 4] = (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hle := rank_submatrix_le A id ![0, 1, 2, 4]
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hle
    exact hle
  have hAk : A.kRank = 3 := by
    refine le_antisymm (Nat.le_of_not_lt fun hgt ↦ ?_) ?_
    · have h4 : 4 ≤ A.kRank := hgt
      have hli4 := (le_kRank_iff.mp h4).2 ({0, 1, 2, 3} : Finset (Fin 5)) (by decide)
      have hli3 := (le_kRank_iff.mp (by omega : 3 ≤ A.kRank)).2
        ({0, 1, 2} : Finset (Fin 5)) (by decide)
      have hcol3 : A.col 3 = A.col 0 + A.col 1 + A.col 2 := by
        ext i; fin_cases i <;> simp [A, Function.swap]
      have hmem :
          A.col 3 ∈ Submodule.span ℚ (A.col '' (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5))) := by
        rw [hcol3]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.subset_span ⟨0, by simp, rfl⟩)
          (Submodule.subset_span ⟨1, by simp, rfl⟩))
          (Submodule.subset_span ⟨2, by simp, rfl⟩)
      have hins : (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) =
          insert (3 : Fin 5) (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
        ext x; simp; tauto
      rw [hins] at hli4
      exact (by decide : (3 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)))
        ((hli3.mem_span_iff).mp hmem hli4)
    · rw [le_kRank_iff]
      refine ⟨by simp, fun S hS ↦ ?_⟩
      change LinearIndependent ℚ (fun x : S ↦ A.col x.1)
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let c : Fin 5 → ℚ := fun j ↦ if hj : j ∈ S then g ⟨j, hj⟩ else 0
      have hc_sum : ∑ j : Fin 5, c j • A.col j = 0 := by
        have hsub : ∑ j : Fin 5, c j • A.col j = ∑ j ∈ S, c j • A.col j :=
          (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [c, hj]).symm
        rw [hsub, ← Finset.sum_coe_sort S]
        simpa [c] using hg
      have heq0 : c 0 + c 3 = 0 := by
        have h := congrFun hc_sum 0
        simpa [Fin.sum_univ_five, A] using h
      have heq1 : c 1 + c 3 = 0 := by
        have h := congrFun hc_sum 1
        simpa [Fin.sum_univ_five, A] using h
      have heq2 : c 2 + c 3 = 0 := by
        have h := congrFun hc_sum 2
        simpa [Fin.sum_univ_five, A] using h
      have heq3 : c 4 = 0 := by
        have h := congrFun hc_sum 3
        simpa [Fin.sum_univ_five, A] using h
      have hc3 : c 3 = 0 := by
        by_contra hc3_nz
        have hmem_of_nz : ∀ j : Fin 5, c j ≠ 0 → j ∈ S := fun j hj ↦ by
          by_contra hnot; exact hj (by simp [c, hnot])
        have h0S : (0 : Fin 5) ∈ S := hmem_of_nz 0 (by intro h0; apply hc3_nz; linarith)
        have h1S : (1 : Fin 5) ∈ S := hmem_of_nz 1 (by intro h1; apply hc3_nz; linarith)
        have h2S : (2 : Fin 5) ∈ S := hmem_of_nz 2 (by intro h2; apply hc3_nz; linarith)
        have h3S : (3 : Fin 5) ∈ S := hmem_of_nz 3 hc3_nz
        have hsub4 : ({0, 1, 2, 3} : Finset (Fin 5)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have h4le : 4 ≤ S.card :=
          (by decide : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4) ▸ Finset.card_le_card hsub4
        omega
      have hc_all : ∀ j : Fin 5, c j = 0 := fun j ↦ by
        fin_cases j <;> dsimp <;> linarith
      intro x
      simpa [c, x.2] using hc_all x.1
  have hBr : B.rank = 5 := by simp [B]
  have hBk : B.kRank = 5 :=
    (kRank_eq_card_iff_rank_eq_card (A := B)).mpr (by simp [B])
  have hCr : C.rank = 4 := hAr
  have hCk : C.kRank = 3 := hAk
  have hAB_ineq : min (A.rank - A.kRank) (B.rank - B.kRank) + (2 * 5 + 2) ≤
      A.rank + B.rank + C.rank := by omega
  have hAC_ineq : min (A.rank - A.kRank) (C.rank - C.kRank) + (2 * 5 + 2) ≤
      A.rank + B.rank + C.rank := by omega
  have hminAB_ineq : 5 + 2 ≤ min A.kRank B.kRank + C.rank := by omega
  have hminAC_ineq : 5 + 2 ≤ min A.kRank C.kRank + B.rank := by omega
  have hcp := cpRank_eq_of_kruskal_asymmetric A B C hAB_ineq hAC_ineq hminAB_ineq hminAC_ineq
  have hAr_span : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun a ↦ tripleCols A B C a 0))) =
      A.rank := (Matrix.rank_eq_finrank_span_cols A).symm
  have hBr_span : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun a ↦ tripleCols A B C a 1))) =
      B.rank := (Matrix.rank_eq_finrank_span_cols B).symm
  have hCr_span : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun a ↦ tripleCols A B C a 2))) =
      C.rank := (Matrix.rank_eq_finrank_span_cols C).symm
  have huniq := PiTensorProduct.isUniqueTensorRankDecomp_of_kruskal_asymmetric
    (x := tripleCols A B C)
    (by rw [hAr_span, hBr_span, hCr_span]; exact hAB_ineq)
    (by rw [hAr_span, hBr_span, hCr_span]; exact hAC_ineq)
    (by rw [hCr_span]; exact hminAB_ineq)
    (by rw [hBr_span]; exact hminAC_ineq)
  exact ⟨A, B, C, hAr, hAk, hBr, hBk, hCr, hCk, by omega,
    hAB_ineq, hAC_ineq, hminAB_ineq, hminAC_ineq, hcp, huniq⟩

end Witnesses

end Matrix
