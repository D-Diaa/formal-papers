/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.HardThresholding.LeastSquares

/-!
# Donoho–Elad Mutual-Coherence Uniqueness of Sparsest Linear-System Solutions

This module develops $\ell_0$-sparsest and unique $\ell_0$-sparsest solutions of finite-dimensional
real linear systems $A x = y$, establishes the Donoho–Elad mutual-coherence uniqueness theorem under
both $2 K \mu(A) < 1 + \mu(A)$ and $K < \frac{1}{2}(1 + 1 / \mu(A))$, and proves hypothesis
sharpness via nonzero-column counterexamples and the $2 \times 3$ equiangular frame boundary,
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.IsSparsestSol`: `ℓ₀`-minimal (sparsest) solution predicate for `A *ᵥ x = y`.
* `PaperLib.Matrix.IsUniqueSparsestSol`: strictly `ℓ₀`-minimal (unique sparsest) solution
  predicate for `A *ᵥ x = y`.

## Main results

* `PaperLib.Matrix.IsUniqueSparsestSol.isSparsestSol`,
  `PaperLib.Matrix.IsUniqueSparsestSol.eq_of_isSparsestSol`,
  `PaperLib.Matrix.IsUniqueSparsestSol.eq_of_isSparseVec`: basic implications from unique sparsest
  solutions to sparsest solutions and uniqueness among bounded-sparsity solutions.
* `PaperLib.Matrix.eq_of_isSparseVec_of_two_mul_mutualCoherence_lt`,
  `PaperLib.Matrix.isUniqueSparsestSol_of_two_mul_mutualCoherence_lt`,
  `PaperLib.Matrix.isUniqueSparsestSol_of_lt_one_add_inv_mutualCoherence`: Donoho–Elad
  mutual-coherence uniqueness theorem in multiplicative and reciprocal forms.
* `PaperLib.Matrix.exists_isSparsestSol_and_isUniqueSparsestSol_fin2`,
  `PaperLib.Matrix.exists_zero_col_not_isUniqueSparsestSol_fin2`,
  `PaperLib.Matrix.exists_zero_col_pos_mutualCoherence_not_isUniqueSparsestSol`,
  `PaperLib.Matrix.exists_equiangular_fin2_fin3_donoho_elad_sharp`: `Fin 2` separation witnesses,
  necessity of nonzero columns, and integer-threshold sharpness on the $2 \times 3$ equiangular
  frame.

## References

* D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
  dictionaries via $\ell^1$ minimization*, Proc. Natl. Acad. Sci. USA **100** (2003), no. 5,
  2197–2202, doi:10.1073/pnas.0437847100.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser / Springer, New York, 2013, Chapter 5,
  doi:10.1007/978-0-8176-4948-7, ISBN 978-0-8176-4947-0.

## Tags

sparse recovery, mutual coherence, Donoho-Elad uniqueness, sparsest solution, equiangular frame
-/

public section

open Matrix
open scoped InnerProductSpace Matrix

namespace PaperLib.Matrix

section SparsestSolutionDefs

variable {m n : Type*} [Fintype n]

/-- A vector `x : n → ℝ` is a sparsest (`ℓ₀`-minimal) solution of `A *ᵥ x = y` if `A *ᵥ x = y`
and `(sparseSupport x).card ≤ (sparseSupport z).card` for every `z : n → ℝ` with `A *ᵥ z = y`. -/
def IsSparsestSol (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x = y ∧ ∀ z : n → ℝ, A *ᵥ z = y → (sparseSupport x).card ≤ (sparseSupport z).card

/-- Definitional unfolding of `PaperLib.Matrix.IsSparsestSol`. -/
theorem isSparsestSol_def (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    IsSparsestSol A y x ↔
      A *ᵥ x = y ∧ ∀ z : n → ℝ, A *ᵥ z = y → (sparseSupport x).card ≤ (sparseSupport z).card :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsSparsestSol`. -/
theorem isSparsestSol_iff {A : Matrix m n ℝ} {y : m → ℝ} {x : n → ℝ} :
    IsSparsestSol A y x ↔
      A *ᵥ x = y ∧ ∀ z : n → ℝ, A *ᵥ z = y → (sparseSupport x).card ≤ (sparseSupport z).card :=
  Iff.rfl

/-- Every sparsest solution `x` of `(A, y)` satisfies `A *ᵥ x = y`. -/
theorem IsSparsestSol.mulVec_eq {A : Matrix m n ℝ} {y : m → ℝ} {x : n → ℝ}
    (hx : IsSparsestSol A y x) : A *ᵥ x = y := hx.1

/-- A sparsest solution `x` of `(A, y)` has support cardinality at most that of any solution `z`
of `A *ᵥ z = y`. -/
theorem IsSparsestSol.card_sparseSupport_le {A : Matrix m n ℝ} {y : m → ℝ} {x z : n → ℝ}
    (hx : IsSparsestSol A y x) (hz : A *ᵥ z = y) :
    (sparseSupport x).card ≤ (sparseSupport z).card := hx.2 z hz

/-- A vector `x : n → ℝ` is the unique sparsest (`ℓ₀`-minimal) solution of `A *ᵥ x = y` if
`A *ᵥ x = y` and `(sparseSupport x).card < (sparseSupport z).card` for every `z ≠ x` with
`A *ᵥ z = y`. -/
def IsUniqueSparsestSol (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x = y ∧ ∀ z : n → ℝ, A *ᵥ z = y → z ≠ x → (sparseSupport x).card < (sparseSupport z).card

/-- Definitional unfolding of `PaperLib.Matrix.IsUniqueSparsestSol`. -/
theorem isUniqueSparsestSol_def (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    IsUniqueSparsestSol A y x ↔ A *ᵥ x = y ∧
      ∀ z : n → ℝ, A *ᵥ z = y → z ≠ x → (sparseSupport x).card < (sparseSupport z).card :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsUniqueSparsestSol`. -/
theorem isUniqueSparsestSol_iff {A : Matrix m n ℝ} {y : m → ℝ} {x : n → ℝ} :
    IsUniqueSparsestSol A y x ↔ A *ᵥ x = y ∧
      ∀ z : n → ℝ, A *ᵥ z = y → z ≠ x → (sparseSupport x).card < (sparseSupport z).card :=
  Iff.rfl

/-- The unique sparsest solution `x` of `(A, y)` satisfies `A *ᵥ x = y`. -/
theorem IsUniqueSparsestSol.mulVec_eq {A : Matrix m n ℝ} {y : m → ℝ} {x : n → ℝ}
    (hx : IsUniqueSparsestSol A y x) : A *ᵥ x = y := hx.1

/-- The unique sparsest solution `x` of `(A, y)` has strictly smaller support cardinality than
every distinct solution `z ≠ x` of `A *ᵥ z = y`. -/
theorem IsUniqueSparsestSol.card_sparseSupport_lt {A : Matrix m n ℝ} {y : m → ℝ} {x z : n → ℝ}
    (hx : IsUniqueSparsestSol A y x) (hz : A *ᵥ z = y) (hne : z ≠ x) :
    (sparseSupport x).card < (sparseSupport z).card := hx.2 z hz hne

/-- Every unique sparsest solution is a sparsest solution. -/
theorem IsUniqueSparsestSol.isSparsestSol {A : Matrix m n ℝ} {y : m → ℝ} {x : n → ℝ}
    (hx : IsUniqueSparsestSol A y x) : IsSparsestSol A y x :=
  ⟨hx.1, fun z hz ↦ if hzx : z = x then hzx ▸ le_rfl else (hx.2 z hz hzx).le⟩

/-- If `x` is the unique sparsest solution of `A *ᵥ x = y`, then any sparsest solution `z` of
`A *ᵥ z = y` equals `x`. -/
theorem IsUniqueSparsestSol.eq_of_isSparsestSol {A : Matrix m n ℝ} {y : m → ℝ} {x z : n → ℝ}
    (hx : IsUniqueSparsestSol A y x) (hz : IsSparsestSol A y z) : z = x :=
  by_contra fun hne ↦ (hx.2 z hz.1 hne).not_ge (hz.2 x hx.1)

/-- If `x` is the unique sparsest solution of `A *ᵥ x = y`, then any `(sparseSupport x).card`-sparse
solution `z` of `A *ᵥ z = y` equals `x`. -/
theorem IsUniqueSparsestSol.eq_of_isSparseVec {A : Matrix m n ℝ} {y : m → ℝ} {x z : n → ℝ}
    (hx : IsUniqueSparsestSol A y x) (hz_sol : A *ᵥ z = y)
    (hz_sp : IsSparseVec (sparseSupport x).card z) : z = x :=
  by_contra fun hne ↦ (hx.2 z hz_sol hne).not_ge (isSparseVec_iff_card_sparseSupport_le.mp hz_sp)

end SparsestSolutionDefs

section DonohoEladUniqueness

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma ncard_support_eq_card_sparseSupport_sp {v : n → ℝ} :
    (Function.support v).ncard = (sparseSupport v).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext j; simp

private lemma card_sparseSupport_sub_le (u v : n → ℝ) :
    (sparseSupport (u - v)).card ≤ (sparseSupport u).card + (sparseSupport v).card := by
  classical
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
  rw [mem_sparseSupport_iff, Pi.sub_apply, sub_ne_zero] at hj
  rw [Finset.mem_union, mem_sparseSupport_iff, mem_sparseSupport_iff]
  by_contra! h; exact hj (h.1.trans h.2.symm)

/-- Any two `K`-sparse solutions of the same linear system `A *ᵥ z = A *ᵥ x` coincide when all
columns of `A` are nonzero and `2 * (K : ℝ) * A.mutualCoherence < 1 + A.mutualCoherence`. -/
theorem eq_of_isSparseVec_of_two_mul_mutualCoherence_lt {A : Matrix m n ℝ} {x z : n → ℝ} {K : ℕ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hAz : A *ᵥ z = A *ᵥ x) (hx_sp : IsSparseVec K x)
    (hz_sp : IsSparseVec K z) (hcoh : 2 * (K : ℝ) * A.mutualCoherence < 1 + A.mutualCoherence) :
    z = x := by
  by_contra hzx
  have h1 := one_le_mutualCoherence_mul_ncard_support_sub_one hnz (sub_ne_zero.mpr hzx)
    (by rw [mulVec_sub, hAz, sub_self])
  rw [ncard_support_eq_card_sparseSupport_sp] at h1
  have hcard_le : (sparseSupport (z - x)).card ≤ 2 * K := by
    have hx_card := isSparseVec_iff_card_sparseSupport_le.mp hx_sp
    have hz_card := isSparseVec_iff_card_sparseSupport_le.mp hz_sp
    have hsub_card := card_sparseSupport_sub_le z x
    omega
  have hcard_real : ((sparseSupport (z - x)).card : ℝ) - 1 ≤ 2 * (K : ℝ) - 1 := by
    have hle : ((sparseSupport (z - x)).card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hcard_le
    linarith
  linarith [mul_le_mul_of_nonneg_left hcard_real (mutualCoherence_nonneg A)]

/-- **Donoho–Elad mutual-coherence uniqueness theorem (multiplicative form).** If every column of
`A` is nonzero and `x` is a `K`-sparse solution of `A *ᵥ x = y` with
`2 * (K : ℝ) * A.mutualCoherence < 1 + A.mutualCoherence`, then `x` is the unique sparsest
solution of `A *ᵥ x = y`. -/
theorem isUniqueSparsestSol_of_two_mul_mutualCoherence_lt {A : Matrix m n ℝ} {y : m → ℝ}
    {x : n → ℝ} {K : ℕ} (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hx_sol : A *ᵥ x = y)
    (hx_sp : IsSparseVec K x) (hcoh : 2 * (K : ℝ) * A.mutualCoherence < 1 + A.mutualCoherence) :
    IsUniqueSparsestSol A y x :=
  ⟨hx_sol, fun _ hz_sol hzx ↦ by_contra fun hnot ↦ hzx <|
    eq_of_isSparseVec_of_two_mul_mutualCoherence_lt hnz (hz_sol.trans hx_sol.symm) hx_sp
      (isSparseVec_iff_card_sparseSupport_le.mpr
        ((not_lt.mp hnot).trans (isSparseVec_iff_card_sparseSupport_le.mp hx_sp))) hcoh⟩

/-- **Donoho–Elad mutual-coherence uniqueness theorem (reciprocal form).** If every column of `A`
is nonzero, `0 < A.mutualCoherence`, and `x` is a `K`-sparse solution of `A *ᵥ x = y` with
`(K : ℝ) < (1 + 1 / A.mutualCoherence) / 2`, then `x` is the unique sparsest solution of
`A *ᵥ x = y`. -/
theorem isUniqueSparsestSol_of_lt_one_add_inv_mutualCoherence {A : Matrix m n ℝ} {y : m → ℝ}
    {x : n → ℝ} {K : ℕ} (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hpos : 0 < A.mutualCoherence)
    (hx_sol : A *ᵥ x = y) (hx_sp : IsSparseVec K x)
    (hK : (K : ℝ) < (1 + 1 / A.mutualCoherence) / 2) :
    IsUniqueSparsestSol A y x := by
  refine isUniqueSparsestSol_of_two_mul_mutualCoherence_lt hnz hx_sol hx_sp ?_
  have h2K : 2 * (K : ℝ) < 1 + 1 / A.mutualCoherence := by linarith
  have hmul := mul_lt_mul_of_pos_right h2K hpos
  rwa [add_mul, one_mul, div_mul_cancel₀ 1 hpos.ne', add_comm] at hmul

end DonohoEladUniqueness

section SparsestSolutionWitnesses

private lemma not_isSparsestSol_zero_of_ne_zero {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {x : n → ℝ} {j₀ : n} (hj₀ : x j₀ ≠ 0) :
    ¬ IsSparsestSol A 0 x := fun hsp ↦ by
  have hle := hsp.card_sparseSupport_le (z := 0) (mulVec_zero A)
  rw [sparseSupport_zero, Finset.card_empty] at hle
  exact (Finset.card_pos.mpr ⟨j₀, mem_sparseSupport_iff.mpr hj₀⟩).not_ge hle

/-- Separation witnesses on `Fin 2`: a `1`-sparse vector that is a unique sparsest solution for
the identity matrix, and a `1`-sparse vector that is a sparsest solution (`IsSparsestSol`) yet not
a unique sparsest solution (`¬ IsUniqueSparsestSol`) for a rank-`1` matrix with repeated columns. -/
theorem exists_isSparsestSol_and_isUniqueSparsestSol_fin2 :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y x : Fin 2 → ℝ), x ≠ 0 ∧ IsUniqueSparsestSol A y x) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y x : Fin 2 → ℝ),
      IsSparsestSol A y x ∧ ¬ IsUniqueSparsestSol A y x) := by
  refine ⟨⟨1, ![1, 0], ![1, 0], fun h ↦ by have h0 := congrFun h 0; norm_num at h0, ?_⟩, ?_⟩
  · refine isUniqueSparsestSol_of_two_mul_mutualCoherence_lt (K := 1)
      (fun j ↦ colEuclidean_ne_zero_of_sum_sq
        (by fin_cases j <;> simp [Matrix.one_apply]))
      (by simp)
      (isSparseVec_iff.mpr ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all⟩) (by simp)
  · let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0
    have hsup_x : sparseSupport (![1, 0] : Fin 2 → ℝ) = {0} := by ext j; fin_cases j <;> simp
    have hsup_z : sparseSupport (![0, 1] : Fin 2 → ℝ) = {1} := by ext j; fin_cases j <;> simp
    refine ⟨A, ![1, 0], ![1, 0],
      ⟨by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two], fun z hz ↦ ?_⟩,
      fun huniq ↦ ?_⟩
    · rw [hsup_x, Finset.card_singleton, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hz0 : z = 0 := funext fun j ↦ not_not.mp fun hne ↦
        Finset.notMem_empty j (hempty ▸ mem_sparseSupport_iff.mpr hne)
      subst hz0; simpa using congrFun hz 0
    · have hz_sol : A *ᵥ (![0, 1] : Fin 2 → ℝ) = ![1, 0] := by
        ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      have hne : (![0, 1] : Fin 2 → ℝ) ≠ ![1, 0] := fun h ↦ by
        have h0 := congrFun h 0; norm_num at h0
      have hlt := huniq.card_sparseSupport_lt hz_sol hne
      simp [hsup_x, hsup_z] at hlt

/-- **Sharpness of nonzero columns (`A = 0` on `Fin 2`).** For `A = 0 : Matrix (Fin 2) (Fin 2) ℝ`,
`x = ![1, 0]`, and `K = 1`, `A *ᵥ x = 0`, `IsSparseVec 1 x`, and
`2 * (1 : ℝ) * A.mutualCoherence < 1 + A.mutualCoherence` all hold, yet `x` is neither a unique
sparsest solution nor a sparsest solution because `A` has zero columns. -/
theorem exists_zero_col_not_isUniqueSparsestSol_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (y x : Fin 2 → ℝ),
      A *ᵥ x = y ∧ IsSparseVec 1 x ∧ A.mutualCoherence = 0 ∧
        2 * (1 : ℝ) * A.mutualCoherence < 1 + A.mutualCoherence ∧
        ¬ IsUniqueSparsestSol A y x ∧ ¬ IsSparsestSol A y x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0; let x : Fin 2 → ℝ := ![1, 0]
  have hcoh : A.mutualCoherence = 0 :=
    le_antisymm ((mutualCoherence_le_iff A le_rfl).mpr fun i j _ ↦ by
      simp [(colEuclidean_eq_zero_iff A i).mpr rfl]) (mutualCoherence_nonneg A)
  have hnot_sp : ¬ IsSparsestSol A 0 x :=
    not_isSparsestSol_zero_of_ne_zero A (j₀ := 0) (by simp [x])
  exact ⟨A, 0, x, by simp [A],
    isSparseVec_iff.mpr ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [x]⟩,
    hcoh, by rw [hcoh]; norm_num, mt IsUniqueSparsestSol.isSparsestSol hnot_sp, hnot_sp⟩

/-- **Sharpness of nonzero columns with positive mutual coherence (`Fin 2 × Fin 3`).** Dropping
`∀ j, A.colEuclidean j ≠ 0` invalidates
`PaperLib.Matrix.isUniqueSparsestSol_of_lt_one_add_inv_mutualCoherence` even when
`0 < A.mutualCoherence` and `(1 : ℝ) < (1 + 1 / A.mutualCoherence) / 2`. -/
theorem exists_zero_col_pos_mutualCoherence_not_isUniqueSparsestSol :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (x : Fin 3 → ℝ),
      0 < A.mutualCoherence ∧ A *ᵥ x = y ∧ IsSparseVec 1 x ∧
        (1 : ℝ) < (1 + 1 / A.mutualCoherence) / 2 ∧
        ¬ IsUniqueSparsestSol A y x ∧ ¬ IsSparsestSol A y x := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 3 / 5 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 4 / 5 | 1, 2 => 0
  let x : Fin 3 → ℝ := ![0, 0, 1]
  have hn0 := colEuclidean_norm_eq_one_of_sum_sq (A := A) (j := 0) (by simp [A, Fin.sum_univ_two])
  have hn1 := colEuclidean_norm_eq_one_of_sum_sq (A := A) (j := 1)
    (by rw [Fin.sum_univ_two]; dsimp [A]; norm_num)
  have hc2 := (colEuclidean_eq_zero_iff A 2).mpr (by ext i; fin_cases i <;> rfl)
  have hinner01 : |⟪A.colEuclidean 0, A.colEuclidean 1⟫_ℝ| = 3 / 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [A, colEuclidean_apply]; norm_num
  have hcoh_ge : 3 / 5 ≤ A.mutualCoherence := by
    have hle := abs_inner_colEuclidean_le_mutualCoherence A (i := 0) (j := 1) (by decide)
    rwa [hinner01, hn0, hn1, mul_one, mul_one] at hle
  have hcoh_le : A.mutualCoherence ≤ 3 / 5 :=
    (mutualCoherence_le_iff A (by norm_num)).mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> first
        | exact absurd rfl hij
        | rw [hinner01, hn0, hn1, mul_one, div_one]
        | rw [real_inner_comm, hinner01, hn1, hn0, mul_one, div_one]
        | (rw [hc2, norm_zero]; simp only [mul_zero, zero_mul, div_zero]; norm_num)
  have hcoh : A.mutualCoherence = 3 / 5 := le_antisymm hcoh_le hcoh_ge
  have hAx : A *ᵥ x = 0 := by
    ext i; fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_three]
  have hnot_sp : ¬ IsSparsestSol A 0 x :=
    not_isSparsestSol_zero_of_ne_zero A (j₀ := 2) (by simp [x])
  exact ⟨A, 0, x, by rw [hcoh]; norm_num, hAx,
    isSparseVec_iff.mpr ⟨{2}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [x]⟩,
    by rw [hcoh]; norm_num, mt IsUniqueSparsestSol.isSparsestSol hnot_sp, hnot_sp⟩

/-- **Underdetermined equiangular frame boundary witness (`Fin 2 × Fin 3`).** The $2 \times 3$
equiangular frame with unit columns and `mutualCoherence = 1 / 2` satisfies Donoho–Elad uniqueness
for every $1$-sparse vector (`2 * 1 * (1 / 2) < 1 + 1 / 2`) while failing both
`IsUniqueSparsestSol` and `IsSparsestSol` at $K = 2$ via `A *ᵥ ![1, 1, 0] = A *ᵥ ![0, 0, -1]`. -/
theorem exists_equiangular_fin2_fin3_donoho_elad_sharp :
    ∃ A : Matrix (Fin 2) (Fin 3) ℝ,
      (∀ j : Fin 3, ∑ i : Fin 2, (A i j) ^ 2 = 1) ∧ A.mutualCoherence = 1 / 2 ∧
      2 * (1 : ℝ) * A.mutualCoherence < 1 + A.mutualCoherence ∧
      (∀ x : Fin 3 → ℝ, IsSparseVec 1 x → IsUniqueSparsestSol A (A *ᵥ x) x) ∧
      A *ᵥ (![1, 1, 0] : Fin 3 → ℝ) = A *ᵥ (![0, 0, -1] : Fin 3 → ℝ) ∧
      IsSparseVec 2 (![1, 1, 0] : Fin 3 → ℝ) ∧
      ¬ IsUniqueSparsestSol A (A *ᵥ (![1, 1, 0] : Fin 3 → ℝ)) (![1, 1, 0] : Fin 3 → ℝ) ∧
      ¬ IsSparsestSol A (A *ᵥ (![1, 1, 0] : Fin 3 → ℝ)) (![1, 1, 0] : Fin 3 → ℝ) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => -1 / 2 | 0, 2 => -1 / 2
                  | 1, 0 => 0 | 1, 1 => Real.sqrt 3 / 2 | 1, 2 => -Real.sqrt 3 / 2
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hunit : ∀ j : Fin 3, ∑ i : Fin 2, (A i j) ^ 2 = 1 := fun j ↦ by
    fin_cases j
    · simp [A, Fin.sum_univ_two]
    · rw [Fin.sum_univ_two]; dsimp [A]; linear_combination (1 / 4 : ℝ) * hsq3
    · rw [Fin.sum_univ_two]; dsimp [A]; linear_combination (1 / 4 : ℝ) * hsq3
  have hinner : ∀ i j : Fin 3, i ≠ j → |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| = 1 / 2 := by
    intro i j hij
    have hval : ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = -1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      fin_cases i <;> fin_cases j <;> dsimp [A, colEuclidean_apply] at hij ⊢ <;> first
        | exact absurd rfl hij
        | (norm_num; done)
        | (ring_nf; linarith [hsq3])
    rw [hval]; norm_num
  have hcoh_ge : 1 / 2 ≤ A.mutualCoherence := by
    have hle := abs_inner_colEuclidean_le_mutualCoherence A (i := 0) (j := 1) (by decide)
    rwa [hinner 0 1 (by decide), colEuclidean_norm_eq_one_of_sum_sq (hunit 0),
      colEuclidean_norm_eq_one_of_sum_sq (hunit 1), mul_one, mul_one] at hle
  have hcoh_le : A.mutualCoherence ≤ 1 / 2 :=
    (mutualCoherence_le_iff A (by norm_num)).mpr fun i j hij ↦ by
      rw [hinner i j hij, colEuclidean_norm_eq_one_of_sum_sq (hunit i),
        colEuclidean_norm_eq_one_of_sum_sq (hunit j), mul_one, div_one]
  have hcoh : A.mutualCoherence = 1 / 2 := le_antisymm hcoh_le hcoh_ge
  have heq_mul : A *ᵥ (![1, 1, 0] : Fin 3 → ℝ) = A *ᵥ (![0, 0, -1] : Fin 3 → ℝ) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [A, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    dsimp; constructor <;> ring
  have hnot_sp : ¬ IsSparsestSol A (A *ᵥ (![1, 1, 0] : Fin 3 → ℝ)) (![1, 1, 0] : Fin 3 → ℝ) := by
    intro hsp
    have hle := hsp.card_sparseSupport_le heq_mul.symm
    have hsup1 : sparseSupport (![1, 1, 0] : Fin 3 → ℝ) = {0, 1} := by ext j; fin_cases j <;> simp
    have hsup2 : sparseSupport (![0, 0, -1] : Fin 3 → ℝ) = {2} := by ext j; fin_cases j <;> simp
    simp [hsup1, hsup2] at hle
  exact ⟨A, hunit, hcoh, by rw [hcoh]; norm_num,
    fun x hx ↦ isUniqueSparsestSol_of_two_mul_mutualCoherence_lt
      (fun j ↦ colEuclidean_ne_zero_of_sum_sq (hunit j)) rfl hx (by rw [hcoh]; norm_num),
    heq_mul, isSparseVec_iff.mpr ⟨{0, 1}, by simp, fun j hj ↦ by fin_cases j <;> simp_all⟩,
    mt IsUniqueSparsestSol.isSparsestSol hnot_sp, hnot_sp⟩

end SparsestSolutionWitnesses

end PaperLib.Matrix
