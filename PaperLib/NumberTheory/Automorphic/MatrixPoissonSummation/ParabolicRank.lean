/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation.ParabolicSubgroup
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rank Projectors, Orbit Stratification, and Maximal Parabolic Coset Grouping

Linear-algebraic rank stratification and parabolic coset absorption for adelic matrix Poisson
summation and the Godement-Jacquet standard $L$-function entire-continuation integral
(Godement-Jacquet 1972, Lemma 12.5; Bump 1997, Section 3.3), building on the subgroup and Levi
foundations in
`PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation.ParabolicSubgroup`:

1. The canonical diagonal rank-$r$ projector `rankProjector` $E_{n, r} = \mathrm{diag}(I_r, 0)$
   over any commutative ring $R$, its idempotence and transpose symmetry, left unipotent
   absorption $U_{n, r}(B) E_{n, r} = E_{n, r}$, right unipotent parameterization
   $E_{n, r} U_{n, r}(B) = E_{n, r} + N_{n, r}(B)$, and parabolic stability of the top-$r$-row
   subspace $\{M \mid E_{n, r} M = M\}$.
2. Over any field $F$, the complete rank stratification of $\mathrm{Mat}_n(F)$ into $\{0\}$, the
   singular non-zero strata `singularRankStrata` ($0 < \mathrm{rank}(\gamma) < n$), and the
   invertible stratum `invertibleStratum` ($\mathrm{GL}_n(F)$ for $n \ge 1$), together with the
   two-sided $\mathrm{GL}_n(F) \times \mathrm{GL}_n(F)$ normal-form equivalence
   `rank_eq_iff_exists_gl_mul_rankProjector_mul_gl`.
3. Maximal parabolic coset grouping (`existsUnique_parabolicCoset_of_rank_eq` and
   `singular_parabolic_coset_unipotent_absorption`): every singular non-zero matrix
   $\gamma \in \mathrm{Mat}_n(F)$ of rank $r$ ($0 < r < n$) has a positive $(n - r)$-dimensional
   kernel and determines a unique left coset in $\mathrm{GL}_n(F) / P_{r, n-r}(F)$ whose fiber is
   absorbed on the left by the nontrivial proper unipotent radical $U_{r, n-r}(F)$.
4. Concrete $3 \times 3$ rational singular witnesses at $r = 1$ (`rationalRankOneWitness`) and
   $r = 2$ (`rationalRankTwoWitness`), together with the non-field sharpness counterexample
   `zmodFourCounterexample` over $\mathbb{Z} / 4\mathbb{Z}$.

## Main declarations

- `GodementJacquet.ParabolicRank.rankProjector`,
  `GodementJacquet.ParabolicRank.rankProjector_mul_self`,
  `GodementJacquet.ParabolicRank.transpose_rankProjector`,
  `GodementJacquet.ParabolicRank.maximalUnipotentMatrix_mul_rankProjector`,
  `GodementJacquet.ParabolicRank.coe_mem_maximalUnipotent_mul_rankProjector`,
  `GodementJacquet.ParabolicRank.rankProjector_mul_maximalUnipotentMatrix`
- `GodementJacquet.ParabolicRank.rank_eq_zero_iff`,
  `GodementJacquet.ParabolicRank.rank_le`,
  `GodementJacquet.ParabolicRank.rank_rankProjector`,
  `GodementJacquet.ParabolicRank.nonempty_rank_stratum`,
  `GodementJacquet.ParabolicRank.rank_eq_iff_exists_gl_mul_rankProjector_mul_gl`,
  `GodementJacquet.ParabolicRank.rank_eq_iff_exists_gl`,
  `GodementJacquet.ParabolicRank.rank_eq_iff_isUnit_det`,
  `GodementJacquet.ParabolicRank.singularRankStrata`,
  `GodementJacquet.ParabolicRank.invertibleStratum`,
  `GodementJacquet.ParabolicRank.mat_eq_zero_union_singular_union_invertible`
- `GodementJacquet.ParabolicRank.nontrivial_maximalUnipotentSubgroup_field`,
  `GodementJacquet.ParabolicRank.finrank_ker_eq_sub_of_rank_eq`,
  `GodementJacquet.ParabolicRank.existsUnique_parabolicCoset_of_rank_eq`,
  `GodementJacquet.ParabolicRank.singular_parabolic_coset_unipotent_absorption`
- `GodementJacquet.ParabolicRank.rationalRankOneWitness`,
  `GodementJacquet.ParabolicRank.rationalRankOneWitness_properties`,
  `GodementJacquet.ParabolicRank.rationalRankTwoWitness`,
  `GodementJacquet.ParabolicRank.rationalRankTwoWitness_properties`,
  `GodementJacquet.ParabolicRank.zmodFourCounterexample`,
  `GodementJacquet.ParabolicRank.zmodFourCounterexample_not_gl_mul_rankProjector_mul_gl`
-/

public section

namespace PaperLib.GodementJacquet.ParabolicRank

open Finset Matrix

/-! ### Canonical rank-$r$ projector and unipotent radical absorption -/

section RankProjector

/-- Canonical diagonal rank-$r$ projector $E_{n, r} = \mathrm{diag}(I_r, 0)$ in
$\mathrm{Mat}_n(R)$ having $1$ on diagonal entries `i.1 < r` and $0$ elsewhere. -/
@[expose]
def rankProjector (n r : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 < r then 1 else 0

/-- Definitional unfolding of `rankProjector`. -/
lemma rankProjector_def (n r : ℕ) (R : Type*) [CommRing R] :
    rankProjector n r R = Matrix.diagonal fun i : Fin n ↦ if i.1 < r then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `rankProjector`. -/
@[simp, grind =]
lemma rankProjector_apply (n r : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    rankProjector n r R i j = if i = j then (if i.1 < r then 1 else 0) else 0 := by
  rw [rankProjector_def, Matrix.diagonal_apply]

/-- At $r = 0$, `rankProjector n 0 R` is the zero matrix. -/
@[simp, grind =]
theorem rankProjector_zero (n : ℕ) (R : Type*) [CommRing R] :
    rankProjector n 0 R = 0 := by
  ext i j
  simp [rankProjector_apply]

/-- Whenever $n \le r$, `rankProjector n r R` is the identity matrix $I_n$. -/
theorem rankProjector_of_le {n r : ℕ} (hr : n ≤ r) (R : Type*) [CommRing R] :
    rankProjector n r R = 1 := by
  ext i j
  have hi : i.1 < r := lt_of_lt_of_le i.2 hr
  by_cases hij : i = j
  · subst hij
    simp [rankProjector_apply, hi]
  · simp [rankProjector_apply, hij, Matrix.one_apply_ne hij]

/-- At $r = n$, `rankProjector n n R` is the identity matrix $I_n$. -/
@[simp, grind =]
theorem rankProjector_self (n : ℕ) (R : Type*) [CommRing R] :
    rankProjector n n R = 1 :=
  rankProjector_of_le le_rfl R

/-- `rankProjector` is an idempotent matrix ($E_{n, r}^2 = E_{n, r}$). -/
@[simp, grind =]
theorem rankProjector_mul_self (n r : ℕ) (R : Type*) [CommRing R] :
    rankProjector n r R * rankProjector n r R = rankProjector n r R := by
  rw [rankProjector_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : i.1 < r
  · simp [hi]
  · simp [hi]

/-- `rankProjector` is symmetric under transpose ($E_{n, r}^{\mathsf{T}} = E_{n, r}$). -/
@[simp, grind =]
theorem transpose_rankProjector (n r : ℕ) (R : Type*) [CommRing R] :
    (rankProjector n r R)ᵀ = rankProjector n r R := by
  rw [rankProjector_def, Matrix.diagonal_transpose]

/-- Right multiplication of an upper-right nilpotent block by `rankProjector` vanishes:
$N(B) E_{n, r} = 0$. -/
@[simp, grind =]
theorem upperRightEmbed_mul_rankProjector (n r : ℕ) {R : Type*} [CommRing R]
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    upperRightEmbed n r B * rankProjector n r R = 0 := by
  ext i j
  rw [rankProjector_def, Matrix.mul_diagonal, Matrix.zero_apply]
  by_cases hj : j.1 < r
  · have hnj : ¬ r ≤ j.1 := not_le.mpr hj
    simp [upperRightEmbed_apply, hj, hnj]
  · simp [hj]

/-- Left multiplication of an upper-right nilpotent block by `rankProjector` acts as the
identity: $E_{n, r} N(B) = N(B)$. -/
@[simp, grind =]
theorem rankProjector_mul_upperRightEmbed (n r : ℕ) {R : Type*} [CommRing R]
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    rankProjector n r R * upperRightEmbed n r B = upperRightEmbed n r B := by
  ext i j
  rw [rankProjector_def, Matrix.diagonal_mul]
  by_cases hi : i.1 < r
  · simp [upperRightEmbed_apply, hi]
  · simp [upperRightEmbed_apply, hi]

/-- Left unipotent absorption: every upper-right unipotent matrix fixes `rankProjector` under
left multiplication ($U(B) E_{n, r} = E_{n, r}$). -/
@[simp, grind =]
theorem maximalUnipotentMatrix_mul_rankProjector (n r : ℕ) {R : Type*} [CommRing R]
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    maximalUnipotentMatrix n r B * rankProjector n r R = rankProjector n r R := by
  rw [maximalUnipotentMatrix_def, add_mul, one_mul, upperRightEmbed_mul_rankProjector, add_zero]

/-- Subgroup-level left unipotent absorption: every $u \in U_{r, n-r}(R)$ satisfies
$u E_{n, r} = E_{n, r}$. -/
theorem coe_mem_maximalUnipotent_mul_rankProjector {n r : ℕ} {R : Type*} [CommRing R]
    {u : Matrix.GeneralLinearGroup (Fin n) R} (hu : u ∈ maximalUnipotentSubgroup n r R) :
    (u : Matrix (Fin n) (Fin n) R) * rankProjector n r R = rankProjector n r R := by
  obtain ⟨B, rfl⟩ := (mem_maximalUnipotentSubgroup_iff_exists_matrix u).mp hu
  rw [val_maximalUnipotentUnit]
  exact maximalUnipotentMatrix_mul_rankProjector n r B

/-- Right unipotent parameterization: right multiplication of `rankProjector` by $U(B)$
fills the upper-right $r \times (n - r)$ block ($E_{n, r} U(B) = E_{n, r} + N(B)$). -/
theorem rankProjector_mul_maximalUnipotentMatrix (n r : ℕ) {R : Type*} [CommRing R]
    (B : Matrix {i : Fin n // i.1 < r} {j : Fin n // r ≤ j.1} R) :
    rankProjector n r R * maximalUnipotentMatrix n r B =
      rankProjector n r R + upperRightEmbed n r B := by
  rw [maximalUnipotentMatrix_def, mul_add, mul_one, rankProjector_mul_upperRightEmbed]

/-- A matrix $M \in \mathrm{Mat}_n(R)$ satisfies $E_{n, r} M = M$ iff its bottom $n - r$ rows
(`r ≤ i.1`) vanish. -/
theorem rankProjector_mul_eq_self_iff {n r : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    rankProjector n r R * M = M ↔ ∀ i j : Fin n, r ≤ i.1 → M i j = 0 := by
  refine ⟨fun h i j hi ↦ ?_, fun h ↦ ?_⟩
  · have hij := congrArg (fun X : Matrix (Fin n) (Fin n) R ↦ X i j) h
    rw [rankProjector_def, Matrix.diagonal_mul] at hij
    have hni : ¬ i.1 < r := not_lt.mpr hi
    simpa [hni] using hij.symm
  · ext i j
    rw [rankProjector_def, Matrix.diagonal_mul]
    by_cases hi : i.1 < r
    · simp [hi]
    · simp [hi, h i j (not_lt.mp hi)]

/-- Any matrix $M$ supported on the first $r$ rows ($E_{n, r} M = M$) is fixed on the left by
every element $u \in U_{r, n-r}(R)$. -/
theorem coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self {n r : ℕ} {R : Type*}
    [CommRing R] {u : Matrix.GeneralLinearGroup (Fin n) R}
    (hu : u ∈ maximalUnipotentSubgroup n r R) {M : Matrix (Fin n) (Fin n) R}
    (hM : rankProjector n r R * M = M) :
    (u : Matrix (Fin n) (Fin n) R) * M = M := by
  calc
    (u : Matrix (Fin n) (Fin n) R) * M =
        (u : Matrix (Fin n) (Fin n) R) * (rankProjector n r R * M) := by rw [hM]
    _ = ((u : Matrix (Fin n) (Fin n) R) * rankProjector n r R) * M := by rw [Matrix.mul_assoc]
    _ = rankProjector n r R * M := by rw [coe_mem_maximalUnipotent_mul_rankProjector hu]
    _ = M := hM

/-- Left multiplication by $p \in P_{r, n-r}(R)$ preserves the subspace of matrices supported on
the first $r$ rows ($E_{n, r} M = M \implies E_{n, r} (p M) = p M$). -/
theorem rankProjector_mul_parabolic_mul_eq {n r : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin n) R} (hp : p ∈ maximalParabolicSubgroup n r R)
    {M : Matrix (Fin n) (Fin n) R} (hM : rankProjector n r R * M = M) :
    rankProjector n r R * ((p : Matrix (Fin n) (Fin n) R) * M) =
      (p : Matrix (Fin n) (Fin n) R) * M := by
  rw [rankProjector_mul_eq_self_iff] at hM ⊢
  rw [mem_maximalParabolicSubgroup_iff] at hp
  intro i j hi
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 < r
  · rw [hp i k hi hk, zero_mul]
  · rw [hM k j (not_lt.mp hk), mul_zero]

end RankProjector

/-! ### Two-sided $\mathrm{GL}_n(F) \times \mathrm{GL}_n(F)$ rank normal form and stratification -/

section FieldStratification

/-- Equivalence between `{i : Fin n // i.1 < r}` and `Fin (min r n)`. -/
private def subtypeLtEquivFinMin (n r : ℕ) :
    {i : Fin n // i.1 < r} ≃ Fin (min r n) where
  toFun i := ⟨i.1.1, lt_min i.2 i.1.2⟩
  invFun k := ⟨⟨k.1, (lt_min_iff.mp k.2).2⟩, (lt_min_iff.mp k.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over any field $F$, `rankProjector n r F` has rank $\min(r, n)$. -/
@[simp, grind =]
theorem rank_rankProjector (n r : ℕ) (F : Type*) [Field F] :
    (rankProjector n r F).rank = min r n := by
  classical
  rw [rankProjector_def, Matrix.rank_diagonal]
  have hEquiv : {i : Fin n // (if i.1 < r then (1 : F) else 0) ≠ 0} ≃
      {i : Fin n // i.1 < r} :=
    Equiv.subtypeEquivRight fun i ↦ by simp
  rw [Fintype.card_congr (hEquiv.trans (subtypeLtEquivFinMin n r)), Fintype.card_fin]

/-- Whenever $r \le n$, `rankProjector n r F` has exact rank $r$. -/
theorem rank_rankProjector_of_le {n r : ℕ} (hr : r ≤ n) (F : Type*) [Field F] :
    (rankProjector n r F).rank = r := by
  rw [rank_rankProjector, Nat.min_eq_left hr]

/-- Every rank stratum $\{ \gamma \in \mathrm{Mat}_n(F) \mid \mathrm{rank}(\gamma) = r \}$ for
$r \le n$ is nonempty, witnessed by `rankProjector n r F`. -/
theorem nonempty_rank_stratum {n r : ℕ} (hr : r ≤ n) (F : Type*) [Field F] :
    {γ : Matrix (Fin n) (Fin n) F | γ.rank = r}.Nonempty :=
  ⟨rankProjector n r F, rank_rankProjector_of_le hr F⟩

/-- Canonical split equivalence `Fin n ≃ Fin r ⊕ Fin (n - r)` for $r \le n$. -/
private def finSplitEquiv {n r : ℕ} (hr : r ≤ n) :
    Fin n ≃ Fin r ⊕ Fin (n - r) where
  toFun i :=
    if hi : i.1 < r then
      Sum.inl ⟨i.1, hi⟩
    else
      Sum.inr ⟨i.1 - r, by omega⟩
  invFun s :=
    match s with
    | Sum.inl a => ⟨a.1, lt_of_lt_of_le a.2 hr⟩
    | Sum.inr b => ⟨r + b.1, by omega⟩
  left_inv i := by
    by_cases hi : i.1 < r
    · simp [hi]
    · ext
      simp [hi]
      omega
  right_inv s := by
    cases s with
    | inl a =>
      simp [a.2]
    | inr b =>
      have hnot : ¬ r + b.1 < r := by omega
      simp [hnot]

/-- Reindexing `fromBlocks 1 0 0 0` along `finSplitEquiv hr` yields `rankProjector n r F`. -/
private lemma submatrix_fromBlocks_finSplitEquiv {n r : ℕ} (hr : r ≤ n) (F : Type*) [Field F] :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0
      (0 : Matrix (Fin (n - r)) (Fin (n - r)) F)).submatrix
      (finSplitEquiv hr) (finSplitEquiv hr) = rankProjector n r F := by
  ext i j
  rw [Matrix.submatrix_apply, rankProjector_apply]
  by_cases hi : i.1 < r
  · by_cases hj : j.1 < r
    · simp only [finSplitEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₁]
      by_cases hij : i = j
      · subst hij
        simp
      · have hij' : (⟨i.1, hi⟩ : Fin r) ≠ ⟨j.1, hj⟩ := by
          intro hEq
          have hVal : i.1 = j.1 := congrArg (fun x : Fin r ↦ x.1) hEq
          exact hij (Fin.ext hVal)
        simp [hij, Matrix.one_apply_ne hij']
    · have hij : i ≠ j := by
        intro hEq
        exact hj (hEq ▸ hi)
      simp [finSplitEquiv, hi, hj, hij]
  · by_cases hj : j.1 < r
    · have hij : i ≠ j := by
        intro hEq
        exact hi (hEq ▸ hj)
      simp [finSplitEquiv, hi, hj, hij]
    · simp [finSplitEquiv, hi, hj]

/-- Permutation matrix $P_\sigma$ with entry $1$ at $(i, \sigma(i))$ and $0$ elsewhere. -/
private def permMatrix {n : ℕ} (R : Type*) [CommRing R] (σ : Fin n ≃ Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

/-- Product of permutation matrices `permMatrix R σ * permMatrix R σ.symm = 1`. -/
private lemma permMatrix_mul_symm {n : ℕ} (R : Type*) [CommRing R] (σ : Fin n ≃ Fin n) :
    permMatrix R σ * permMatrix R σ.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [permMatrix, σ.symm_apply_eq, eq_comm, Matrix.one_apply]
  · intro k _ hk
    have hne : σ i ≠ k := hk.symm
    simp [permMatrix, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (σ i)))

/-- Permutation unit in $\mathrm{GL}_n(R)$ associated to an index equivalence
`σ : Fin n ≃ Fin n`. -/
private def permGeneralLinear {n : ℕ} (R : Type*) [CommRing R] (σ : Fin n ≃ Fin n) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := permMatrix R σ
  inv := permMatrix R σ.symm
  val_inv := by
    exact permMatrix_mul_symm R σ
  inv_val := by
    simpa using permMatrix_mul_symm R σ.symm

/-- Conjugating a matrix `M` by `permGeneralLinear R σ` reindexes both rows and columns by `σ`. -/
private lemma permGeneralLinear_mul_mul_inv {n : ℕ} {R : Type*} [CommRing R]
    (σ : Fin n ≃ Fin n) (M : Matrix (Fin n) (Fin n) R) :
    (permGeneralLinear R σ : Matrix (Fin n) (Fin n) R) * M *
      ((permGeneralLinear R σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) =
      M.submatrix σ σ := by
  ext i j
  have hLeft : ∀ k : Fin n,
      ((permGeneralLinear R σ : Matrix (Fin n) (Fin n) R) * M) i k = M (σ i) k := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [permGeneralLinear, permMatrix]
    · intro l _ hl
      have hne : σ i ≠ l := hl.symm
      simp [permGeneralLinear, permMatrix, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (σ i)))
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [hLeft (σ j)]
    have hRightDiag : (((permGeneralLinear R σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R) (σ j) j = 1 := by
      change permMatrix R σ.symm (σ j) j = 1
      simp [permMatrix]
    rw [hRightDiag, mul_one, Matrix.submatrix_apply]
  · intro k _ hk
    rw [hLeft k]
    have hRightOff : (((permGeneralLinear R σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R) k j = 0 := by
      change permMatrix R σ.symm k j = 0
      have hne : σ.symm k ≠ j := by
        intro hEq
        apply hk
        calc
          k = σ (σ.symm k) := (σ.apply_symm_apply k).symm
          _ = σ j := congrArg σ hEq
      simp [permMatrix, hne]
    rw [hRightOff, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (σ j)))

/-- Two-sided $\mathrm{GL}_n(F) \times \mathrm{GL}_n(F)$ orbit characterization of matrix rank:
for $r \le n$ over a field $F$, $\mathrm{rank}(\gamma) = r$ if and only if
$\gamma = g_1 E_{n, r} g_2$ for some $g_1, g_2 \in \mathrm{GL}_n(F)$. -/
theorem rank_eq_iff_exists_gl_mul_rankProjector_mul_gl {n r : ℕ} (hr : r ≤ n) {F : Type*}
    [Field F] (γ : Matrix (Fin n) (Fin n) F) :
    γ.rank = r ↔
      ∃ g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) F,
        γ = (g₁ : Matrix (Fin n) (Fin n) F) * rankProjector n r F *
          (g₂ : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun hRank ↦ ?_, ?_⟩
  · obtain ⟨V, U, e, hV, hU, hVMU⟩ := Matrix.exists_rank_normal_form γ
    obtain ⟨vGL, rfl⟩ := hV
    obtain ⟨uGL, rfl⟩ := hU
    let eCard : Fin γ.rank ⊕ Fin (Fintype.card (Fin n) - γ.rank) ≃ Fin r ⊕ Fin (n - r) :=
      Equiv.sumCongr (finCongr hRank) (finCongr (by rw [Fintype.card_fin, hRank]))
    let σ : Fin n ≃ Fin n := (e.trans eCard).trans (finSplitEquiv hr).symm
    have hSub :
        (Matrix.fromBlocks (1 : Matrix (Fin γ.rank) (Fin γ.rank) F) 0 0
          (0 : Matrix (Fin (Fintype.card (Fin n) - γ.rank))
            (Fin (Fintype.card (Fin n) - γ.rank)) F)).submatrix e e =
          (rankProjector n r F).submatrix σ σ := by
      rw [← submatrix_fromBlocks_finSplitEquiv hr F]
      ext i j
      simp only [Matrix.submatrix_apply, σ, Equiv.trans_apply, Equiv.apply_symm_apply]
      cases hEi : e i with
      | inl a =>
        cases hEj : e j with
        | inl b =>
          simp only [eCard, Equiv.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁]
          by_cases hab : a = b
          · subst hab
            simp
          · have hab' : finCongr hRank a ≠ finCongr hRank b :=
              fun hEq ↦ hab ((finCongr hRank).injective hEq)
            simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab']
        | inr b =>
          simp [eCard]
      | inr a =>
        cases hEj : e j with
        | inl b =>
          simp [eCard]
        | inr b =>
          simp [eCard]
    rw [hSub, ← permGeneralLinear_mul_mul_inv σ (rankProjector n r F)] at hVMU
    refine ⟨vGL⁻¹ * permGeneralLinear F σ, (permGeneralLinear F σ)⁻¹ * uGL⁻¹, ?_⟩
    calc
      γ = ((vGL⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          ((vGL : Matrix (Fin n) (Fin n) F) * γ * (uGL : Matrix (Fin n) (Fin n) F)) *
          ((uGL⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
        simp [Matrix.mul_assoc]
      _ = ((vGL⁻¹ * permGeneralLinear F σ : Matrix.GeneralLinearGroup (Fin n) F) :
            Matrix (Fin n) (Fin n) F) * rankProjector n r F *
          (((permGeneralLinear F σ)⁻¹ * uGL⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
            Matrix (Fin n) (Fin n) F) := by
        rw [hVMU]
        simp [Matrix.mul_assoc]
  · rintro ⟨g₁, g₂, rfl⟩
    have hg₁ : IsUnit (g₁ : Matrix (Fin n) (Fin n) F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp g₁.isUnit
    have hg₂ : IsUnit (g₂ : Matrix (Fin n) (Fin n) F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp g₂.isUnit
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hg₂]
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hg₁]
    exact rank_rankProjector_of_le hr F

/-- Over a field $F$, an $n \times n$ matrix has rank $0$ if and only if it is the zero matrix. -/
@[simp, grind =]
theorem rank_eq_zero_iff {n : ℕ} {F : Type*} [Field F] (γ : Matrix (Fin n) (Fin n) F) :
    γ.rank = 0 ↔ γ = 0 := by
  rw [rank_eq_iff_exists_gl_mul_rankProjector_mul_gl (Nat.zero_le n) γ]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g₁, g₂, hEq⟩
    simpa [rankProjector_zero] using hEq
  · rw [h]
    exact ⟨1, 1, by simp [rankProjector_zero]⟩

/-- Over a field $F$, $\mathrm{rank}(\gamma) > 0$ if and only if $\gamma \ne 0$. -/
theorem rank_pos_iff_ne_zero {n : ℕ} {F : Type*} [Field F] (γ : Matrix (Fin n) (Fin n) F) :
    0 < γ.rank ↔ γ ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, rank_eq_zero_iff]

/-- Every $n \times n$ matrix over a field $F$ has rank at most $n$. -/
theorem rank_le {n : ℕ} {F : Type*} [Field F] (γ : Matrix (Fin n) (Fin n) F) :
    γ.rank ≤ n :=
  Matrix.rank_le_width γ

/-- Rank-nullity formula for square matrices over a field:
$\dim_F \ker(\gamma) = n - \mathrm{rank}(\gamma)$. -/
theorem finrank_ker_mulVecLin_eq_sub_rank {n : ℕ} {F : Type*} [Field F]
    (γ : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (LinearMap.ker γ.mulVecLin) = n - γ.rank := by
  have hRN := LinearMap.finrank_range_add_finrank_ker γ.mulVecLin
  rw [Module.finrank_fin_fun] at hRN
  change γ.rank + Module.finrank F (LinearMap.ker γ.mulVecLin) = n at hRN
  omega

/-- Over a field $F$, $\mathrm{rank}(\gamma) = n$ iff $\gamma$ is the underlying matrix of an
element of $\mathrm{GL}_n(F)$. -/
theorem rank_eq_iff_exists_gl {n : ℕ} {F : Type*} [Field F] (γ : Matrix (Fin n) (Fin n) F) :
    γ.rank = n ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin n) F, (g : Matrix (Fin n) (Fin n) F) = γ := by
  rw [rank_eq_iff_exists_gl_mul_rankProjector_mul_gl (le_rfl : n ≤ n) γ]
  refine ⟨?_, ?_⟩
  · rintro ⟨g₁, g₂, hEq⟩
    refine ⟨g₁ * g₂, ?_⟩
    simpa [rankProjector_self, Matrix.mul_assoc] using hEq.symm
  · rintro ⟨g, rfl⟩
    exact ⟨g, 1, by simp [rankProjector_self]⟩

/-- Over a field $F$, an $n \times n$ matrix has full rank $n$ iff its determinant is a unit. -/
theorem rank_eq_iff_isUnit_det {n : ℕ} {F : Type*} [Field F] (γ : Matrix (Fin n) (Fin n) F) :
    γ.rank = n ↔ IsUnit γ.det := by
  rw [rank_eq_iff_exists_gl, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.isUnit, fun h ↦ ⟨h.unit, rfl⟩⟩

/-- Union of all intermediate singular non-zero rank strata
$\bigcup_{0 < r < n} \{\gamma \in \mathrm{Mat}_n(F) \mid \mathrm{rank}(\gamma) = r\}$. -/
@[expose]
def singularRankStrata (n : ℕ) (F : Type*) [Field F] : Set (Matrix (Fin n) (Fin n) F) :=
  ⋃ r ∈ Finset.Ioo 0 n, {γ : Matrix (Fin n) (Fin n) F | γ.rank = r}

/-- Stratum of invertible matrices in $\mathrm{Mat}_n(F)$, defined as the image of
$\mathrm{GL}_n(F) \hookrightarrow \mathrm{Mat}_n(F)$. -/
@[expose]
def invertibleStratum (n : ℕ) (F : Type*) [Field F] : Set (Matrix (Fin n) (Fin n) F) :=
  Set.range fun g : Matrix.GeneralLinearGroup (Fin n) F ↦ (g : Matrix (Fin n) (Fin n) F)

/-- Membership in `singularRankStrata` is equivalent to $0 < \mathrm{rank}(\gamma) < n$. -/
@[simp, grind =]
theorem mem_singularRankStrata_iff {n : ℕ} {F : Type*} [Field F]
    {γ : Matrix (Fin n) (Fin n) F} :
    γ ∈ singularRankStrata n F ↔ 0 < γ.rank ∧ γ.rank < n := by
  simp [singularRankStrata]

/-- A matrix lies in `singularRankStrata n F` iff it is non-zero and singular. -/
theorem mem_singularRankStrata_iff_ne_zero_and_not_isUnit_det {n : ℕ} {F : Type*} [Field F]
    {γ : Matrix (Fin n) (Fin n) F} :
    γ ∈ singularRankStrata n F ↔ γ ≠ 0 ∧ ¬ IsUnit γ.det := by
  rw [mem_singularRankStrata_iff, ← rank_pos_iff_ne_zero, ← rank_eq_iff_isUnit_det]
  have hle : γ.rank ≤ n := rank_le γ
  omega

/-- Membership in `invertibleStratum n F` is equivalent to $\mathrm{rank}(\gamma) = n$. -/
@[simp, grind =]
theorem mem_invertibleStratum_iff {n : ℕ} {F : Type*} [Field F]
    {γ : Matrix (Fin n) (Fin n) F} :
    γ ∈ invertibleStratum n F ↔ γ.rank = n :=
  (rank_eq_iff_exists_gl γ).symm

/-- Disjointness of `{0}` and `singularRankStrata n F`. -/
theorem disjoint_zero_singularRankStrata (n : ℕ) (F : Type*) [Field F] :
    Disjoint ({(0 : Matrix (Fin n) (Fin n) F)} : Set (Matrix (Fin n) (Fin n) F))
      (singularRankStrata n F) := by
  rw [Set.disjoint_singleton_left, mem_singularRankStrata_iff, Matrix.rank_zero]
  omega

/-- For $n \ge 1$, `{0}` and `invertibleStratum n F` are disjoint. -/
theorem disjoint_zero_invertibleStratum {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] :
    Disjoint ({(0 : Matrix (Fin n) (Fin n) F)} : Set (Matrix (Fin n) (Fin n) F))
      (invertibleStratum n F) := by
  rw [Set.disjoint_singleton_left, mem_invertibleStratum_iff, Matrix.rank_zero]
  omega

/-- Disjointness of `singularRankStrata n F` and `invertibleStratum n F`. -/
theorem disjoint_singularRankStrata_invertibleStratum (n : ℕ) (F : Type*) [Field F] :
    Disjoint (singularRankStrata n F) (invertibleStratum n F) := by
  rw [Set.disjoint_left]
  intro γ hSing hInv
  rw [mem_singularRankStrata_iff] at hSing
  rw [mem_invertibleStratum_iff] at hInv
  omega

/-- Pairwise disjointness of the individual rank fibers across all $r \in \{0, \dots, n\}$. -/
theorem pairwiseDisjoint_rank_strata (n : ℕ) (F : Type*) [Field F] :
    Set.PairwiseDisjoint (↑(Finset.Icc 0 n) : Set ℕ)
      (fun r ↦ {γ : Matrix (Fin n) (Fin n) F | γ.rank = r}) := by
  intro r₁ _ r₂ _ hne
  change Disjoint {γ : Matrix (Fin n) (Fin n) F | γ.rank = r₁}
    {γ : Matrix (Fin n) (Fin n) F | γ.rank = r₂}
  rw [Set.disjoint_left]
  intro γ hr₁ hr₂
  exact hne (hr₁.symm.trans hr₂)

/-- Exhaustive decomposition of $\mathrm{Mat}_n(F)$ into the zero matrix, the singular non-zero
rank strata $0 < r < n$, and the invertible matrices $\mathrm{GL}_n(F)$. -/
theorem mat_eq_zero_union_singular_union_invertible (n : ℕ) (F : Type*) [Field F] :
    ({(0 : Matrix (Fin n) (Fin n) F)} : Set (Matrix (Fin n) (Fin n) F)) ∪
      singularRankStrata n F ∪ invertibleStratum n F = Set.univ := by
  ext γ
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_singularRankStrata_iff,
    mem_invertibleStratum_iff, Set.mem_univ, iff_true]
  have hle : γ.rank ≤ n := rank_le γ
  rcases eq_or_ne γ.rank 0 with h0 | hpos
  · exact Or.inl (Or.inl ((rank_eq_zero_iff γ).mp h0))
  · rcases eq_or_ne γ.rank n with hn | hlt
    · exact Or.inr hn
    · exact Or.inl (Or.inr ⟨Nat.pos_of_ne_zero hpos, lt_of_le_of_ne hle hlt⟩)

end FieldStratification

/-! ### Maximal parabolic coset grouping and proper unipotent radical absorption -/

section ParabolicCosetGrouping

/-- Field specialization: for $0 < r < n$ over any field $F$, $U_{r, n-r}(F)$ is nontrivial. -/
theorem nontrivial_maximalUnipotentSubgroup_field {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    (F : Type*) [Field F] :
    Nontrivial (maximalUnipotentSubgroup n r F) :=
  nontrivial_maximalUnipotentSubgroup_of_pos_of_lt hr0 hrn F

/-- Kernel dimension of a rank-$r$ matrix $\gamma \in \mathrm{Mat}_n(F)$ equals $n - r$. -/
theorem finrank_ker_eq_sub_of_rank_eq {n r : ℕ} {F : Type*} [Field F]
    {γ : Matrix (Fin n) (Fin n) F} (hγ : γ.rank = r) :
    Module.finrank F (LinearMap.ker γ.mulVecLin) = n - r := by
  rw [finrank_ker_mulVecLin_eq_sub_rank, hγ]

/-- The image of `rankProjector n r F` under `mulVecLin` is `standardSubmodule n r F`. -/
private lemma range_rankProjector_mulVecLin {n r : ℕ} (F : Type*) [Field F] :
    LinearMap.range (rankProjector n r F).mulVecLin = standardSubmodule n r F := by
  ext v
  rw [LinearMap.mem_range, mem_standardSubmodule_iff]
  refine ⟨?_, fun hv ↦ ⟨v, ?_⟩⟩
  · rintro ⟨w, rfl⟩ i hi
    have hni : ¬ i.1 < r := not_lt.mpr hi
    rw [Matrix.mulVecLin_apply, rankProjector_def, Matrix.mulVec_diagonal]
    simp [hni]
  · ext i
    rw [Matrix.mulVecLin_apply, rankProjector_def, Matrix.mulVec_diagonal]
    by_cases hi : i.1 < r
    · simp [hi]
    · simp [hi, hv i (not_lt.mp hi)]

/-- A matrix $M \in \mathrm{Mat}_n(F)$ satisfies $E_{n, r} M = M$ iff its column space
`LinearMap.range M.mulVecLin` lies in `standardSubmodule n r F`. -/
private lemma rankProjector_mul_eq_self_iff_range_le {n r : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) :
    rankProjector n r F * M = M ↔ LinearMap.range M.mulVecLin ≤ standardSubmodule n r F := by
  rw [rankProjector_mul_eq_self_iff]
  refine ⟨fun h v hv i hi ↦ ?_, fun h i j hi ↦ ?_⟩
  · rcases hv with ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [h i k hi, zero_mul]
  · have hCol : M.mulVecLin (Pi.single j 1) ∈ standardSubmodule n r F :=
      h ⟨Pi.single j 1, rfl⟩
    have hVal := mem_standardSubmodule_iff.mp hCol i hi
    simpa [Matrix.mulVecLin_apply] using hVal

/-- Unique left parabolic coset theorem (Godement-Jacquet Lemma 12.5): every matrix
$\gamma \in \mathrm{Mat}_n(F)$ of rank $r \le n$ determines a unique left coset
$c \in \mathrm{GL}_n(F) / P_{r, n-r}(F)$ such that for every representative $g$ of $c$,
$g^{-1} \gamma$ is supported on the first $r$ rows ($E_{n, r} (g^{-1} \gamma) = g^{-1} \gamma$)
and is fixed on the left by every $u \in U_{r, n-r}(F)$. -/
theorem existsUnique_parabolicCoset_of_rank_eq {n r : ℕ} (hr : r ≤ n) {F : Type*} [Field F]
    {γ : Matrix (Fin n) (Fin n) F} (hγ : γ.rank = r) :
    ∃! c : Matrix.GeneralLinearGroup (Fin n) F ⧸ maximalParabolicSubgroup n r F,
      ∀ g : Matrix.GeneralLinearGroup (Fin n) F,
        QuotientGroup.mk g = c →
          rankProjector n r F *
            (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) =
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ ∧
          ∀ u ∈ maximalUnipotentSubgroup n r F,
            (u : Matrix (Fin n) (Fin n) F) *
              (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) =
              ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ := by
  obtain ⟨g₁, g₂, hDecomp⟩ := (rank_eq_iff_exists_gl_mul_rankProjector_mul_gl hr γ).mp hγ
  have hg₁Row :
      rankProjector n r F *
        (((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) =
        ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ := by
    have hSimp :
        ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ =
          rankProjector n r F * (g₂ : Matrix (Fin n) (Fin n) F) := by
      rw [hDecomp]
      simp [← Matrix.mul_assoc]
    rw [hSimp, ← Matrix.mul_assoc, rankProjector_mul_self]
  refine ⟨QuotientGroup.mk g₁, ?_, ?_⟩
  · intro g hgCoset
    have hMemP : g₁⁻¹ * g ∈ maximalParabolicSubgroup n r F :=
      QuotientGroup.eq.mp hgCoset.symm
    have hRewrite :
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ =
          (((g⁻¹ * g₁ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *
            (((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ)) := by
      simp [Matrix.mul_assoc]
    have hgRow :
        rankProjector n r F *
          (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) =
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ := by
      rw [hRewrite]
      exact rankProjector_mul_parabolic_mul_eq ((maximalParabolicSubgroup n r F).inv_mem hMemP)
        hg₁Row
    refine ⟨hgRow, fun u hu ↦ ?_⟩
    exact coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self hu hgRow
  · intro c hc
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have hgRow :
        rankProjector n r F *
          (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) =
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ :=
      (hc g rfl).1
    have hFinrankStd : Module.finrank F (standardSubmodule n r F) = r := by
      rw [← range_rankProjector_mulVecLin F]
      exact rank_rankProjector_of_le hr F
    have hRangeEq : ∀ h : Matrix.GeneralLinearGroup (Fin n) F,
        rankProjector n r F *
          (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) =
          ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ →
        LinearMap.range
          ((((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
            Matrix (Fin n) (Fin n) F) * γ).mulVecLin) =
          standardSubmodule n r F := by
      intro h hhRow
      have hLe := (rankProjector_mul_eq_self_iff_range_le _).mp hhRow
      apply Submodule.eq_of_le_of_finrank_eq hLe
      have hhDet :
          IsUnit (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (h⁻¹).isUnit
      have hRankMul :
          ((((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ)).rank =
            r := by
        rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hhDet, hγ]
      rw [hFinrankStd]
      exact hRankMul
    have hEqg := hRangeEq g hgRow
    have hEqg₁ := hRangeEq g₁ hg₁Row
    symm
    rw [QuotientGroup.eq]
    rw [mem_maximalParabolicSubgroup_iff_mapsTo_standardSubmodule]
    intro v hv
    rw [← hEqg] at hv
    rw [← hEqg₁]
    rcases hv with ⟨w, rfl⟩
    refine ⟨w, ?_⟩
    simp

/-- Godement-Jacquet Lemma 12.5 / Bump Section 3.3 singular coset absorption package: every
singular non-zero matrix $\gamma \in \mathrm{Mat}_n(F)$ of rank $r$ ($0 < r < n$) has a positive
$(n - r)$-dimensional kernel, a nontrivial unipotent radical $U_{r, n-r}(F)$, and a unique left
parabolic coset in $\mathrm{GL}_n(F) / P_{r, n-r}(F)$ on whose fiber $U_{r, n-r}(F)$ acts
trivially on the left. -/
theorem singular_parabolic_coset_unipotent_absorption {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    {F : Type*} [Field F] {γ : Matrix (Fin n) (Fin n) F} (hγ : γ.rank = r) :
    Module.finrank F (LinearMap.ker γ.mulVecLin) = n - r ∧
      0 < Module.finrank F (LinearMap.ker γ.mulVecLin) ∧
      Nontrivial (maximalUnipotentSubgroup n r F) ∧
      ∃! c : Matrix.GeneralLinearGroup (Fin n) F ⧸ maximalParabolicSubgroup n r F,
        ∀ g : Matrix.GeneralLinearGroup (Fin n) F,
          QuotientGroup.mk g = c →
            rankProjector n r F *
              (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) =
              ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ ∧
            ∀ u ∈ maximalUnipotentSubgroup n r F,
              ((g * u * g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
                Matrix (Fin n) (Fin n) F) * γ = γ := by
  have hKer : Module.finrank F (LinearMap.ker γ.mulVecLin) = n - r :=
    finrank_ker_eq_sub_of_rank_eq hγ
  have hKerPos : 0 < Module.finrank F (LinearMap.ker γ.mulVecLin) := by
    rw [hKer]
    omega
  refine ⟨hKer, hKerPos, nontrivial_maximalUnipotentSubgroup_field hr0 hrn F, ?_⟩
  obtain ⟨c, hcHold, hcUniq⟩ := existsUnique_parabolicCoset_of_rank_eq (le_of_lt hrn) hγ
  refine ⟨c, ?_, ?_⟩
  · intro g hg
    obtain ⟨hgRow, hgAbs⟩ := hcHold g hg
    refine ⟨hgRow, fun u hu ↦ ?_⟩
    have hStep := hgAbs u hu
    calc
      ((g * u * g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ =
          (g : Matrix (Fin n) (Fin n) F) *
            ((u : Matrix (Fin n) (Fin n) F) *
              (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ)) := by
        simp [Matrix.mul_assoc]
      _ = (g : Matrix (Fin n) (Fin n) F) *
            (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) * γ) := by
        rw [hStep]
      _ = γ := by
        simp [← Matrix.mul_assoc]
  · intro c' hc'
    apply hcUniq c'
    intro g hg
    obtain ⟨hgRow, _⟩ := hc' g hg
    exact ⟨hgRow, fun u hu ↦ coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self hu hgRow⟩

end ParabolicCosetGrouping

/-! ### Concrete $3 \times 3$ rational singular witnesses and sharpness counterexamples -/

section ConcreteWitnesses

/-- Unfold $3 \times 3$ matrix multiplication to explicit nine-entry rational equations. -/
private lemma mat3_mul_eq_iff (A B C : Matrix (Fin 3) (Fin 3) ℚ) :
    A * B = C ↔
      (A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0 = C 0 0 ∧
       A 0 0 * B 0 1 + A 0 1 * B 1 1 + A 0 2 * B 2 1 = C 0 1 ∧
       A 0 0 * B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2 = C 0 2) ∧
      (A 1 0 * B 0 0 + A 1 1 * B 1 0 + A 1 2 * B 2 0 = C 1 0 ∧
       A 1 0 * B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1 = C 1 1 ∧
       A 1 0 * B 0 2 + A 1 1 * B 1 2 + A 1 2 * B 2 2 = C 1 2) ∧
      (A 2 0 * B 0 0 + A 2 1 * B 1 0 + A 2 2 * B 2 0 = C 2 0 ∧
       A 2 0 * B 0 1 + A 2 1 * B 1 1 + A 2 2 * B 2 1 = C 2 1 ∧
       A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 = C 2 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · fin_cases j
      · exact h.1.1
      · exact h.1.2.1
      · exact h.1.2.2
    · fin_cases j
      · exact h.2.1.1
      · exact h.2.1.2.1
      · exact h.2.1.2.2
    · fin_cases j
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2

/-- Explicit lower-unitriangular left factor in $\mathrm{GL}_3(\mathbb{Q})$ for the rank-$1$
witness. -/
@[expose]
def rationalRankOneLeftGL : Matrix.GeneralLinearGroup (Fin 3) ℚ where
  val := Matrix.of ![![1, 0, 0], ![2, 1, 0], ![-1, 0, 1]]
  inv := Matrix.of ![![1, 0, 0], ![-2, 1, 0], ![1, 0, 1]]
  val_inv := by
    rw [mat3_mul_eq_iff]
    norm_num
  inv_val := by
    rw [mat3_mul_eq_iff]
    norm_num

/-- Explicit upper-unitriangular right factor in $\mathrm{GL}_3(\mathbb{Q})$ for the rank-$1$
witness. -/
@[expose]
def rationalRankOneRightGL : Matrix.GeneralLinearGroup (Fin 3) ℚ where
  val := Matrix.of ![![1, 3, -2], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![1, -3, 2], ![0, 1, 0], ![0, 0, 1]]
  val_inv := by
    rw [mat3_mul_eq_iff]
    norm_num
  inv_val := by
    rw [mat3_mul_eq_iff]
    norm_num

/-- Concrete $3 \times 3$ rational singular matrix of rank $1$ with all nine entries nonzero:
$\gamma_1 = (1, 2, -1)^{\mathsf{T}} (1, 3, -2)$. -/
@[expose]
def rationalRankOneWitness : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 3, -2], ![2, 6, -4], ![-1, -3, 2]]

/-- Verification of parabolic factorization, rank $1$, $2$-dimensional kernel, and unipotent
radical $U_{1, 2}(\mathbb{Q})$ absorption for `rationalRankOneWitness`. -/
theorem rationalRankOneWitness_properties :
    rationalRankOneWitness =
      (rationalRankOneLeftGL : Matrix (Fin 3) (Fin 3) ℚ) * rankProjector 3 1 ℚ *
        (rationalRankOneRightGL : Matrix (Fin 3) (Fin 3) ℚ) ∧
      rationalRankOneWitness.rank = 1 ∧
      Module.finrank ℚ (LinearMap.ker rationalRankOneWitness.mulVecLin) = 2 ∧
      Nontrivial (maximalUnipotentSubgroup 3 1 ℚ) ∧
      ∀ B : Matrix {i : Fin 3 // i.1 < 1} {j : Fin 3 // 1 ≤ j.1} ℚ,
        maximalUnipotentMatrix 3 1 B *
          (((rationalRankOneLeftGL⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
            Matrix (Fin 3) (Fin 3) ℚ) * rationalRankOneWitness) =
          ((rationalRankOneLeftGL⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
            Matrix (Fin 3) (Fin 3) ℚ) * rationalRankOneWitness := by
  have hMid :
      (rationalRankOneLeftGL : Matrix (Fin 3) (Fin 3) ℚ) * rankProjector 3 1 ℚ =
        Matrix.of ![![1, 0, 0], ![2, 0, 0], ![-1, 0, 0]] := by
    rw [mat3_mul_eq_iff]
    norm_num [rationalRankOneLeftGL, rankProjector_apply]
  have hFact :
      rationalRankOneWitness =
        (rationalRankOneLeftGL : Matrix (Fin 3) (Fin 3) ℚ) * rankProjector 3 1 ℚ *
          (rationalRankOneRightGL : Matrix (Fin 3) (Fin 3) ℚ) := by
    symm
    rw [hMid, mat3_mul_eq_iff]
    norm_num [rationalRankOneRightGL, rationalRankOneWitness]
  have hRank : rationalRankOneWitness.rank = 1 :=
    (rank_eq_iff_exists_gl_mul_rankProjector_mul_gl (by omega : 1 ≤ 3)
      rationalRankOneWitness).mpr ⟨rationalRankOneLeftGL, rationalRankOneRightGL, hFact⟩
  have hKer : Module.finrank ℚ (LinearMap.ker rationalRankOneWitness.mulVecLin) = 2 := by
    rw [finrank_ker_eq_sub_of_rank_eq hRank]
  refine ⟨hFact, hRank, hKer,
    nontrivial_maximalUnipotentSubgroup_field (by omega) (by omega) ℚ, fun B ↦ ?_⟩
  have hCancel :
      ((rationalRankOneLeftGL⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) * rationalRankOneWitness =
        rankProjector 3 1 ℚ * (rationalRankOneRightGL : Matrix (Fin 3) (Fin 3) ℚ) := by
    rw [hFact]
    simp [← Matrix.mul_assoc]
  rw [hCancel, ← Matrix.mul_assoc, maximalUnipotentMatrix_mul_rankProjector]

/-- Explicit lower-unitriangular left factor in $\mathrm{GL}_3(\mathbb{Q})$ for the rank-$2$
witness. -/
@[expose]
def rationalRankTwoLeftGL : Matrix.GeneralLinearGroup (Fin 3) ℚ where
  val := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, -1, 1]]
  inv := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, 1, 1]]
  val_inv := by
    rw [mat3_mul_eq_iff]
    norm_num
  inv_val := by
    rw [mat3_mul_eq_iff]
    norm_num

/-- Explicit upper-unitriangular right factor in $\mathrm{GL}_3(\mathbb{Q})$ for the rank-$2$
witness. -/
@[expose]
def rationalRankTwoRightGL : Matrix.GeneralLinearGroup (Fin 3) ℚ where
  val := Matrix.of ![![1, 0, 2], ![0, 1, 1], ![0, 0, 1]]
  inv := Matrix.of ![![1, 0, -2], ![0, 1, -1], ![0, 0, 1]]
  val_inv := by
    rw [mat3_mul_eq_iff]
    norm_num
  inv_val := by
    rw [mat3_mul_eq_iff]
    norm_num

/-- Concrete $3 \times 3$ rational singular matrix of rank $2$ whose third row equals the
difference of its first two rows. -/
@[expose]
def rationalRankTwoWitness : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 0, 2], ![0, 1, 1], ![1, -1, 1]]

/-- Verification of parabolic factorization, rank $2$, $1$-dimensional kernel, and unipotent
radical $U_{2, 1}(\mathbb{Q})$ absorption for `rationalRankTwoWitness`. -/
theorem rationalRankTwoWitness_properties :
    rationalRankTwoWitness =
      (rationalRankTwoLeftGL : Matrix (Fin 3) (Fin 3) ℚ) * rankProjector 3 2 ℚ *
        (rationalRankTwoRightGL : Matrix (Fin 3) (Fin 3) ℚ) ∧
      rationalRankTwoWitness.rank = 2 ∧
      Module.finrank ℚ (LinearMap.ker rationalRankTwoWitness.mulVecLin) = 1 ∧
      Nontrivial (maximalUnipotentSubgroup 3 2 ℚ) ∧
      ∀ B : Matrix {i : Fin 3 // i.1 < 2} {j : Fin 3 // 2 ≤ j.1} ℚ,
        maximalUnipotentMatrix 3 2 B *
          (((rationalRankTwoLeftGL⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
            Matrix (Fin 3) (Fin 3) ℚ) * rationalRankTwoWitness) =
          ((rationalRankTwoLeftGL⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
            Matrix (Fin 3) (Fin 3) ℚ) * rationalRankTwoWitness := by
  have hMid :
      (rationalRankTwoLeftGL : Matrix (Fin 3) (Fin 3) ℚ) * rankProjector 3 2 ℚ =
        Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, -1, 0]] := by
    rw [mat3_mul_eq_iff]
    norm_num [rationalRankTwoLeftGL, rankProjector_apply]
  have hFact :
      rationalRankTwoWitness =
        (rationalRankTwoLeftGL : Matrix (Fin 3) (Fin 3) ℚ) * rankProjector 3 2 ℚ *
          (rationalRankTwoRightGL : Matrix (Fin 3) (Fin 3) ℚ) := by
    symm
    rw [hMid, mat3_mul_eq_iff]
    norm_num [rationalRankTwoRightGL, rationalRankTwoWitness]
  have hRank : rationalRankTwoWitness.rank = 2 :=
    (rank_eq_iff_exists_gl_mul_rankProjector_mul_gl (by omega : 2 ≤ 3)
      rationalRankTwoWitness).mpr ⟨rationalRankTwoLeftGL, rationalRankTwoRightGL, hFact⟩
  have hKer : Module.finrank ℚ (LinearMap.ker rationalRankTwoWitness.mulVecLin) = 1 := by
    rw [finrank_ker_eq_sub_of_rank_eq hRank]
  refine ⟨hFact, hRank, hKer,
    nontrivial_maximalUnipotentSubgroup_field (by omega) (by omega) ℚ, fun B ↦ ?_⟩
  have hCancel :
      ((rationalRankTwoLeftGL⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) * rationalRankTwoWitness =
        rankProjector 3 2 ℚ * (rationalRankTwoRightGL : Matrix (Fin 3) (Fin 3) ℚ) := by
    rw [hFact]
    simp [← Matrix.mul_assoc]
  rw [hCancel, ← Matrix.mul_assoc, maximalUnipotentMatrix_mul_rankProjector]

/-- Non-field sharpness counterexample $\mathrm{diag}(2, 0)$ in
$\mathrm{Mat}_2(\mathbb{Z}/4\mathbb{Z})$. -/
@[expose]
def zmodFourCounterexample : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  Matrix.diagonal ![2, 0]

/-- Hypothesis sharpness for `[Field F]` in `rank_eq_iff_exists_gl_mul_rankProjector_mul_gl`:
over the non-field commutative ring $\mathbb{Z}/4\mathbb{Z}$, the nonzero zero-divisor matrix
`zmodFourCounterexample` does not lie in ANY two-sided $\mathrm{GL}_2(\mathbb{Z}/4\mathbb{Z})$
orbit of `rankProjector 2 r (ZMod 4)` for any $r \in \mathbb{N}$. -/
theorem zmodFourCounterexample_not_gl_mul_rankProjector_mul_gl :
    zmodFourCounterexample ≠ 0 ∧
      ∀ (r : ℕ) (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)),
        zmodFourCounterexample ≠
          (g₁ : Matrix (Fin 2) (Fin 2) (ZMod 4)) * rankProjector 2 r (ZMod 4) *
            (g₂ : Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
  have hTwoNe : (2 : ZMod 4) ≠ 0 := by
    intro h
    have h' := congrArg ZMod.val h
    rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, ZMod.val_natCast, ZMod.val_zero] at h'
    omega
  refine ⟨?_, fun r g₁ g₂ hEq ↦ ?_⟩
  · intro hZero
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ M 0 0) hZero
    exact hTwoNe (by simpa [zmodFourCounterexample] using hEntry)
  · rcases Nat.eq_zero_or_pos r with rfl | hrPos
    · rw [rankProjector_zero, mul_zero, zero_mul] at hEq
      have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ M 0 0) hEq
      exact hTwoNe (by simpa [zmodFourCounterexample] using hEntry)
    · have hTwoSmulZero : (2 : ZMod 4) • zmodFourCounterexample = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [zmodFourCounterexample]; rfl
      have hProjTwoZero : (2 : ZMod 4) • rankProjector 2 r (ZMod 4) = 0 := by
        calc
          (2 : ZMod 4) • rankProjector 2 r (ZMod 4) =
              ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) :
                Matrix (Fin 2) (Fin 2) (ZMod 4)) *
              ((2 : ZMod 4) • ((g₁ : Matrix (Fin 2) (Fin 2) (ZMod 4)) *
                rankProjector 2 r (ZMod 4) * (g₂ : Matrix (Fin 2) (Fin 2) (ZMod 4)))) *
              ((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) :
                Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
            simp [Matrix.mul_assoc]
          _ = ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) :
                Matrix (Fin 2) (Fin 2) (ZMod 4)) *
              ((2 : ZMod 4) • zmodFourCounterexample) *
              ((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) :
                Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
            rw [← hEq]
          _ = 0 := by
            rw [hTwoSmulZero, mul_zero, zero_mul]
      have hEntry00 :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ M 0 0) hProjTwoZero
      exact hTwoNe (by simpa [rankProjector_apply, hrPos] using hEntry00)

end ConcreteWitnesses

end PaperLib.GodementJacquet.ParabolicRank

end
