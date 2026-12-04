module

public import PaperLib.Algebra.ClusterAlgebra.Generalized
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Wide Extended Exchange Matrices and Modified Matrix Mutation

This module develops Fomin--Zelevinsky mutation and Gekhtman--Shapiro--Vainshtein modified mutation
for wide extended exchange matrices `B : Matrix K (K ⊕ M) ℤ` indexed by mutable rows `K` and
extended columns `K ⊕ M`:

1. **Principal and slack blocks**: `ClusterAlgebra.principalPart` (`Matrix K K ℤ`) and
   `ClusterAlgebra.slackPart` (`Matrix K M ℤ`).
2. **Wide Fomin--Zelevinsky matrix mutation**: `ClusterAlgebra.wideMatrixMutation` and iterated
   left-to-right word mutation `ClusterAlgebra.wideMatrixMutationWord`, involutivity, negation
   equivariance, half-absolute-value identity, zero-coupling commutativity, transpose bridge to
   `TauCeti.matrixMutation`, preservation of `Matrix.IsSkewSymmetrizer` on `principalPart`, and
   frozen-column scaling equivariance `ClusterAlgebra.wideMatrixMutation_mul_slack`.
3. **Row-scaled principal blocks and modified matrix mutation**:
   `ClusterAlgebra.modifiedMatrixMutation`, `ClusterAlgebra.rowScalePrincipal`, involutivity,
   unit-weight specialization, and the intertwining identity
   `ClusterAlgebra.wideMatrixMutation_rowScalePrincipal`.

## Main declarations

- `ClusterAlgebra.principalPart`, `ClusterAlgebra.slackPart`
- `ClusterAlgebra.wideMatrixMutation`, `ClusterAlgebra.wideMatrixMutationWord`,
  `ClusterAlgebra.wideMatrixMutation_apply_of_ne_eq_half_abs`,
  `ClusterAlgebra.wideMatrixMutation_wideMatrixMutation`,
  `ClusterAlgebra.principalPart_wideMatrixMutation`, `ClusterAlgebra.wideMatrixMutation_comm`,
  `ClusterAlgebra.transpose_wideMatrixMutation`, `Matrix.IsSkewSymmetrizer.wideMatrixMutation`,
  `Matrix.IsSkewSymmetrizer.wideMatrixMutationWord`
- `ClusterAlgebra.scaleSlack`, `ClusterAlgebra.wideMatrixMutation_mul_slack`
- `ClusterAlgebra.modifiedMatrixMutation`, `ClusterAlgebra.rowScalePrincipal`,
  `ClusterAlgebra.wideMatrixMutation_rowScalePrincipal`
-/

@[expose] public section

open Matrix TauCeti

namespace ClusterAlgebra

section WideMatrix

variable {K M : Type*}

/-- The square principal mutable block `B.submatrix id Sum.inl : Matrix K K ℤ` of a wide extended
exchange matrix `B : Matrix K (K ⊕ M) ℤ`. -/
def principalPart (B : Matrix K (K ⊕ M) ℤ) : Matrix K K ℤ :=
  B.submatrix id Sum.inl

theorem principalPart_def (B : Matrix K (K ⊕ M) ℤ) :
    principalPart B = B.submatrix id Sum.inl := rfl

@[simp, grind =]
theorem principalPart_apply (B : Matrix K (K ⊕ M) ℤ) (i j : K) :
    principalPart B i j = B i (Sum.inl j) := rfl

@[simp, grind =]
theorem principalPart_zero : principalPart (0 : Matrix K (K ⊕ M) ℤ) = 0 := rfl

@[simp, grind =]
theorem principalPart_neg (B : Matrix K (K ⊕ M) ℤ) :
    principalPart (-B) = -principalPart B := rfl

/-- The frozen (slack) block `B.submatrix id Sum.inr : Matrix K M ℤ` of a wide extended exchange
matrix `B : Matrix K (K ⊕ M) ℤ`. -/
def slackPart (B : Matrix K (K ⊕ M) ℤ) : Matrix K M ℤ :=
  B.submatrix id Sum.inr

theorem slackPart_def (B : Matrix K (K ⊕ M) ℤ) :
    slackPart B = B.submatrix id Sum.inr := rfl

@[simp, grind =]
theorem slackPart_apply (B : Matrix K (K ⊕ M) ℤ) (i : K) (m : M) :
    slackPart B i m = B i (Sum.inr m) := rfl

@[simp, grind =]
theorem slackPart_zero : slackPart (0 : Matrix K (K ⊕ M) ℤ) = 0 := rfl

@[simp, grind =]
theorem slackPart_neg (B : Matrix K (K ⊕ M) ℤ) :
    slackPart (-B) = -slackPart B := rfl

/-- Fomin--Zelevinsky mutation of a wide extended exchange matrix `B : Matrix K (K ⊕ M) ℤ` in
mutable direction `k : K`: row `k` and mutable column `Sum.inl k` negate, while every other entry
`(i, j)` gains `(B i (Sum.inl k))⁺ * (B k j)⁺ - (B i (Sum.inl k))⁻ * (B k j)⁻`. -/
def wideMatrixMutation [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    Matrix K (K ⊕ M) ℤ :=
  Matrix.of fun i j ↦
    if i = k ∨ j.getLeft? = some k then -B i j
    else B i j + (B i (Sum.inl k))⁺ * (B k j)⁺ - (B i (Sum.inl k))⁻ * (B k j)⁻

theorem wideMatrixMutation_def [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    wideMatrixMutation B k =
      Matrix.of fun i j ↦
        if i = k ∨ j.getLeft? = some k then -B i j
        else B i j + (B i (Sum.inl k))⁺ * (B k j)⁺ - (B i (Sum.inl k))⁻ * (B k j)⁻ := rfl

theorem wideMatrixMutation_apply [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k i : K)
    (j : K ⊕ M) :
    wideMatrixMutation B k i j =
      if i = k ∨ j.getLeft? = some k then -B i j
      else B i j + (B i (Sum.inl k))⁺ * (B k j)⁺ - (B i (Sum.inl k))⁻ * (B k j)⁻ := rfl

private lemma getLeft?_eq_some_iff {j : K ⊕ M} {k : K} :
    j.getLeft? = some k ↔ j = Sum.inl k := by
  cases j <;> simp

theorem wideMatrixMutation_apply_inl [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k i j : K) :
    wideMatrixMutation B k i (Sum.inl j) =
      if i = k ∨ j = k then -B i (Sum.inl j)
      else B i (Sum.inl j) +
        (B i (Sum.inl k))⁺ * (B k (Sum.inl j))⁺ - (B i (Sum.inl k))⁻ * (B k (Sum.inl j))⁻ := by
  simp [wideMatrixMutation_apply]

theorem wideMatrixMutation_apply_inr [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k i : K) (m : M) :
    wideMatrixMutation B k i (Sum.inr m) =
      if i = k then -B i (Sum.inr m)
      else B i (Sum.inr m) +
        (B i (Sum.inl k))⁺ * (B k (Sum.inr m))⁺ - (B i (Sum.inl k))⁻ * (B k (Sum.inr m))⁻ := by
  simp [wideMatrixMutation_apply]

@[simp, grind =]
theorem wideMatrixMutation_apply_row [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K)
    (j : K ⊕ M) : wideMatrixMutation B k k j = -B k j := by
  simp [wideMatrixMutation_apply]

@[simp, grind =]
theorem wideMatrixMutation_apply_col [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k i : K) :
    wideMatrixMutation B k i (Sum.inl k) = -B i (Sum.inl k) := by
  simp [wideMatrixMutation_apply]

/-- Away from row `k` and mutable column `Sum.inl k`, `wideMatrixMutation B k i j` adds
`(B i (Sum.inl k))⁺ * (B k j)⁺ - (B i (Sum.inl k))⁻ * (B k j)⁻`. -/
theorem wideMatrixMutation_apply_of_ne [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) {k i : K}
    {j : K ⊕ M} (hi : i ≠ k) (hj : j ≠ Sum.inl k) :
    wideMatrixMutation B k i j =
      B i j + (B i (Sum.inl k))⁺ * (B k j)⁺ - (B i (Sum.inl k))⁻ * (B k j)⁻ := by
  simp [wideMatrixMutation_apply, hi, mt getLeft?_eq_some_iff.mp hj]

/-- Away from row `k` and mutable column `Sum.inl k`, `wideMatrixMutation B k i j` equals the
classical half-absolute-value formula
`B i j + (|B i (Sum.inl k)| * B k j + B i (Sum.inl k) * |B k j|) / 2` in `ℤ`. -/
theorem wideMatrixMutation_apply_of_ne_eq_half_abs [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ)
    {k i : K} {j : K ⊕ M} (hi : i ≠ k) (hj : j ≠ Sum.inl k) :
    wideMatrixMutation B k i j =
      B i j + (|B i (Sum.inl k)| * B k j + B i (Sum.inl k) * |B k j|) / 2 := by
  rw [wideMatrixMutation_apply_of_ne B hi hj]
  set a := B i (Sum.inl k)
  set b := B k j
  have htwo : |a| * b + a * |b| = 2 * (a⁺ * b⁺ - a⁻ * b⁻) := by
    have ha1 := posPart_add_negPart a
    have ha2 := posPart_sub_negPart a
    have hb1 := posPart_add_negPart b
    have hb2 := posPart_sub_negPart b
    linear_combination -b * ha1 - (a⁺ + a⁻) * hb2 - a * hb1 - (b⁺ + b⁻) * ha2
  rw [htwo, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  ring

/-- Mutating a wide extended matrix twice in the same direction `k` recovers `B`. -/
@[simp, grind =]
theorem wideMatrixMutation_wideMatrixMutation [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    wideMatrixMutation (wideMatrixMutation B k) k = B := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  by_cases hj : j = Sum.inl k
  · subst hj; simp
  simp only [wideMatrixMutation_apply_of_ne _ hi hj, wideMatrixMutation_apply_row,
    wideMatrixMutation_apply_col, posPart_neg, negPart_neg]
  ring

/-- Wide matrix mutation in a fixed direction `k` is an involution. -/
theorem wideMatrixMutation_involutive [DecidableEq K] (k : K) :
    Function.Involutive fun B : Matrix K (K ⊕ M) ℤ ↦ wideMatrixMutation B k :=
  fun B ↦ wideMatrixMutation_wideMatrixMutation B k

/-- Wide matrix mutation commutes with matrix negation. -/
@[simp, grind =]
theorem wideMatrixMutation_neg [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    wideMatrixMutation (-B) k = -wideMatrixMutation B k := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  by_cases hj : j = Sum.inl k
  · subst hj; simp
  simp only [wideMatrixMutation_apply_of_ne _ hi hj, Matrix.neg_apply, posPart_neg, negPart_neg]
  ring

/-- Taking `principalPart` intertwines `wideMatrixMutation` with square `matrixMutation`. -/
@[simp, grind =]
theorem principalPart_wideMatrixMutation [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    principalPart (wideMatrixMutation B k) =
      matrixMutation (Function.Embedding.refl K) (principalPart B) k := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  by_cases hj : j = k
  · subst hj; simp
  have hjl : (Sum.inl j : K ⊕ M) ≠ Sum.inl k := fun h ↦ hj (Sum.inl.inj h)
  rw [principalPart_apply, wideMatrixMutation_apply_of_ne B hi hjl,
    matrixMutation_refl_apply_of_ne hi hj]
  rfl

/-- Transposing `wideMatrixMutation B k` yields `matrixMutation Function.Embedding.inl Bᵀ k`. -/
theorem transpose_wideMatrixMutation [DecidableEq K] [DecidableEq M] (B : Matrix K (K ⊕ M) ℤ)
    (k : K) : (wideMatrixMutation B k)ᵀ = matrixMutation Function.Embedding.inl Bᵀ k := by
  ext (j | m) i
  · by_cases hi : i = k
    · subst hi; simp
    by_cases hj : j = k
    · subst hj
      simpa using
        (matrixMutation_apply_row (row := Function.Embedding.inl) (B := Bᵀ) (k := j) i).symm
    simp only [transpose_apply, wideMatrixMutation_apply_inl, hi, hj, or_self, ↓reduceIte,
      matrixMutation_apply, Function.Embedding.inl_apply, Sum.inl.injEq]
    ring
  · by_cases hi : i = k
    · subst hi; simp
    simp only [transpose_apply, wideMatrixMutation_apply_inr, hi, ↓reduceIte,
      matrixMutation_apply, Function.Embedding.inl_apply, reduceCtorEq, false_or]
    ring

private lemma wideMatrixMutation_apply_of_col_zero [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ)
    {k r : K} (hr : r ≠ k) (h0 : B r (Sum.inl k) = 0) (c : K ⊕ M) :
    wideMatrixMutation B k r c = B r c := by
  by_cases hc : c = Sum.inl k
  · subst hc; simp [h0]
  · simp [wideMatrixMutation_apply_of_ne B hr hc, h0]

private lemma wideMatrixMutation_apply_of_row_zero [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ)
    {k : K} {c : K ⊕ M} (hc : c ≠ Sum.inl k) (h0 : B k c = 0) (r : K) :
    wideMatrixMutation B k r c = B r c := by
  by_cases hr : r = k
  · subst hr; simp [h0]
  · simp [wideMatrixMutation_apply_of_ne B hr hc, h0]

/-- Mutations in directions `i` and `j` commute whenever `B i (Sum.inl j) = 0` and
`B j (Sum.inl i) = 0`. -/
theorem wideMatrixMutation_comm [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) {i j : K}
    (hij : B i (Sum.inl j) = 0) (hji : B j (Sum.inl i) = 0) :
    wideMatrixMutation (wideMatrixMutation B i) j =
      wideMatrixMutation (wideMatrixMutation B j) i := by
  by_cases heq : i = j
  · subst heq; rfl
  have hji_ne : j ≠ i := Ne.symm heq
  have hinl_ij : (Sum.inl j : K ⊕ M) ≠ Sum.inl i := fun h ↦ hji_ne (Sum.inl.inj h)
  have hinl_ji : (Sum.inl i : K ⊕ M) ≠ Sum.inl j := fun h ↦ heq (Sum.inl.inj h)
  have hrow_j := wideMatrixMutation_apply_of_col_zero B hji_ne hji
  have hcol_j := wideMatrixMutation_apply_of_row_zero B hinl_ij hij
  have hrow_i := wideMatrixMutation_apply_of_col_zero B heq hij
  have hcol_i := wideMatrixMutation_apply_of_row_zero B hinl_ji hji
  ext r c
  by_cases hri : r = i
  · subst hri
    rw [wideMatrixMutation_apply_row, hrow_i,
      wideMatrixMutation_apply_of_col_zero _ heq (by rw [hcol_j, hij]),
      wideMatrixMutation_apply_row]
  by_cases hrj : r = j
  · subst hrj
    rw [wideMatrixMutation_apply_row, hrow_j,
      wideMatrixMutation_apply_of_col_zero _ hji_ne (by rw [hcol_i, hji]),
      wideMatrixMutation_apply_row]
  by_cases hci : c = Sum.inl i
  · subst hci
    rw [wideMatrixMutation_apply_col, hcol_i,
      wideMatrixMutation_apply_of_row_zero _ hinl_ji (by rw [hrow_j, hji]),
      wideMatrixMutation_apply_col]
  by_cases hcj : c = Sum.inl j
  · subst hcj
    rw [wideMatrixMutation_apply_col, hcol_j,
      wideMatrixMutation_apply_of_row_zero _ hinl_ij (by rw [hrow_i, hij]),
      wideMatrixMutation_apply_col]
  rw [wideMatrixMutation_apply_of_ne _ hrj hcj, wideMatrixMutation_apply_of_ne B hri hci,
    wideMatrixMutation_apply_of_ne _ hri hci, wideMatrixMutation_apply_of_ne B hrj hcj,
    hcol_j, hrow_j, hcol_i, hrow_i]
  ring

/-- Iterated left-to-right wide matrix mutation along a finite word `w : List K`. -/
def wideMatrixMutationWord [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (w : List K) :
    Matrix K (K ⊕ M) ℤ :=
  w.foldl wideMatrixMutation B

theorem wideMatrixMutationWord_def [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (w : List K) :
    wideMatrixMutationWord B w = w.foldl wideMatrixMutation B := by rfl

@[simp, grind =]
theorem wideMatrixMutationWord_nil [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) :
    wideMatrixMutationWord B [] = B := by rfl

@[simp, grind =]
theorem wideMatrixMutationWord_cons [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K)
    (w : List K) :
    wideMatrixMutationWord B (k :: w) = wideMatrixMutationWord (wideMatrixMutation B k) w := by
  rfl

@[grind =]
theorem wideMatrixMutationWord_singleton [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    wideMatrixMutationWord B [k] = wideMatrixMutation B k := by rfl

@[simp, grind =]
theorem wideMatrixMutationWord_append [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ) (w₁ w₂ : List K) :
    wideMatrixMutationWord B (w₁ ++ w₂) =
      wideMatrixMutationWord (wideMatrixMutationWord B w₁) w₂ := by
  exact List.foldl_append

/-- Scale each frozen column `Sum.inr m` of `B : Matrix K (K ⊕ M) ℤ` by `c m : ℤ` while leaving
the principal mutable columns unchanged. -/
def scaleSlack (c : M → ℤ) (B : Matrix K (K ⊕ M) ℤ) : Matrix K (K ⊕ M) ℤ :=
  Matrix.of fun i j ↦
    match j with
    | Sum.inl k => B i (Sum.inl k)
    | Sum.inr m => B i (Sum.inr m) * c m

theorem scaleSlack_def (c : M → ℤ) (B : Matrix K (K ⊕ M) ℤ) :
    scaleSlack c B = Matrix.of fun i j ↦
      match j with
      | Sum.inl k => B i (Sum.inl k)
      | Sum.inr m => B i (Sum.inr m) * c m := by rfl

@[simp, grind =]
theorem scaleSlack_apply_inl (c : M → ℤ) (B : Matrix K (K ⊕ M) ℤ) (i j : K) :
    scaleSlack c B i (Sum.inl j) = B i (Sum.inl j) := by rfl

@[simp, grind =]
theorem scaleSlack_apply_inr (c : M → ℤ) (B : Matrix K (K ⊕ M) ℤ) (i : K) (m : M) :
    scaleSlack c B i (Sum.inr m) = B i (Sum.inr m) * c m := by rfl

@[simp, grind =]
theorem principalPart_scaleSlack (c : M → ℤ) (B : Matrix K (K ⊕ M) ℤ) :
    principalPart (scaleSlack c B) = principalPart B := by rfl

/-- On `M = K`, scaling frozen columns by `r : K → ℕ` transforms `slackPart B` via
`TauCeti.rightCompanion`. -/
theorem slackPart_scaleSlack_natCast (r : K → ℕ) (B : Matrix K (K ⊕ K) ℤ) :
    slackPart (scaleSlack (fun k ↦ (r k : ℤ)) B) = rightCompanion r (slackPart B) := by rfl

/-- Scaling frozen columns by nonnegative integers `c : M → ℤ` (`∀ m, 0 ≤ c m`) commutes with
`wideMatrixMutation`. -/
theorem wideMatrixMutation_mul_slack [DecidableEq K] {c : M → ℤ} (hc : ∀ m, 0 ≤ c m)
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    wideMatrixMutation (scaleSlack c B) k = scaleSlack c (wideMatrixMutation B k) := by
  ext i (j | m)
  · simp [wideMatrixMutation_apply]
  · by_cases hi : i = k
    · subst hi; simp
    · have hm : (Sum.inr m : K ⊕ M) ≠ Sum.inl k := Sum.inr_ne_inl
      simp only [scaleSlack_apply_inr, wideMatrixMutation_apply_of_ne _ hi hm,
        scaleSlack_apply_inl]
      have hp : (B k (Sum.inr m) * c m)⁺ = (B k (Sum.inr m))⁺ * c m := by
        rw [posPart_def, posPart_def, max_mul_of_nonneg _ _ (hc m), zero_mul]
      have hn : (B k (Sum.inr m) * c m)⁻ = (B k (Sum.inr m))⁻ * c m := by
        rw [negPart_def, negPart_def, ← neg_mul, max_mul_of_nonneg _ _ (hc m), zero_mul]
      rw [hp, hn]
      ring

/-- Modified exchange matrix mutation rule on `B : Matrix K (K ⊕ M) ℤ` with node weights
`d : K → ℕ`: off-pivot mutable entries scale by `d k`, off-pivot frozen entries scale by `d i`. -/
def modifiedMatrixMutation [DecidableEq K] (d : K → ℕ) (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    Matrix K (K ⊕ M) ℤ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl j' =>
      if i = k ∨ j' = k then -B i (Sum.inl j')
      else B i (Sum.inl j') +
        (d k : ℤ) * ((B i (Sum.inl k))⁺ * (B k (Sum.inl j'))⁺ -
          (B i (Sum.inl k))⁻ * (B k (Sum.inl j'))⁻)
    | Sum.inr m =>
      if i = k then -B i (Sum.inr m)
      else B i (Sum.inr m) +
        (d i : ℤ) * ((B i (Sum.inl k))⁺ * (B k (Sum.inr m))⁺ -
          (B i (Sum.inl k))⁻ * (B k (Sum.inr m))⁻)

theorem modifiedMatrixMutation_def [DecidableEq K] (d : K → ℕ) (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    modifiedMatrixMutation d B k = Matrix.of fun i j ↦ match j with
      | Sum.inl j' =>
        if i = k ∨ j' = k then -B i (Sum.inl j')
        else B i (Sum.inl j') +
          (d k : ℤ) * ((B i (Sum.inl k))⁺ * (B k (Sum.inl j'))⁺ -
            (B i (Sum.inl k))⁻ * (B k (Sum.inl j'))⁻)
      | Sum.inr m =>
        if i = k then -B i (Sum.inr m)
        else B i (Sum.inr m) +
          (d i : ℤ) * ((B i (Sum.inl k))⁺ * (B k (Sum.inr m))⁺ -
            (B i (Sum.inl k))⁻ * (B k (Sum.inr m))⁻) := by rfl

@[simp, grind =]
theorem modifiedMatrixMutation_apply_inl [DecidableEq K] (d : K → ℕ)
    (B : Matrix K (K ⊕ M) ℤ) (k i j : K) :
    modifiedMatrixMutation d B k i (Sum.inl j) =
      if i = k ∨ j = k then -B i (Sum.inl j)
      else B i (Sum.inl j) +
        (d k : ℤ) * ((B i (Sum.inl k))⁺ * (B k (Sum.inl j))⁺ -
          (B i (Sum.inl k))⁻ * (B k (Sum.inl j))⁻) := by rfl

@[simp, grind =]
theorem modifiedMatrixMutation_apply_inr [DecidableEq K] (d : K → ℕ)
    (B : Matrix K (K ⊕ M) ℤ) (k i : K) (m : M) :
    modifiedMatrixMutation d B k i (Sum.inr m) =
      if i = k then -B i (Sum.inr m)
      else B i (Sum.inr m) +
        (d i : ℤ) * ((B i (Sum.inl k))⁺ * (B k (Sum.inr m))⁺ -
          (B i (Sum.inl k))⁻ * (B k (Sum.inr m))⁻) := by rfl

/-- On principal columns, `modifiedMatrixMutation d` agrees with
`TauCeti.generalizedMatrixMutation d`. -/
@[simp, grind =]
theorem modifiedMatrixMutation_principal [DecidableEq K] (d : K → ℕ)
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    principalPart (modifiedMatrixMutation d B k) =
      generalizedMatrixMutation d (principalPart B) k := by
  ext i j
  simp [generalizedMatrixMutation_apply]

/-- Modified wide matrix mutation in a fixed direction `k` is an involution. -/
@[simp, grind =]
theorem modifiedMatrixMutation_modifiedMatrixMutation [DecidableEq K] (d : K → ℕ)
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    modifiedMatrixMutation d (modifiedMatrixMutation d B k) k = B := by
  ext i (j | m)
  · by_cases hik : i = k
    · subst hik; simp
    by_cases hjk : j = k
    · subst hjk; simp
    simp only [modifiedMatrixMutation_apply_inl, hik, hjk, or_self, ↓reduceIte, or_true, true_or,
      posPart_neg, negPart_neg]
    ring
  · by_cases hik : i = k
    · subst hik; simp
    simp only [modifiedMatrixMutation_apply_inr, modifiedMatrixMutation_apply_inl, hik, ↓reduceIte,
      or_true, posPart_neg, negPart_neg]
    ring

/-- At unit weights `d ≡ 1`, `modifiedMatrixMutation` reduces to `wideMatrixMutation`. -/
@[simp, grind =]
theorem modifiedMatrixMutation_one [DecidableEq K] (B : Matrix K (K ⊕ M) ℤ)
    (k : K) : modifiedMatrixMutation (fun _ ↦ 1) B k = wideMatrixMutation B k := by
  ext i (j | m)
  · by_cases h : i = k ∨ j = k
    · simp [wideMatrixMutation_apply_inl, h]
    · simp [wideMatrixMutation_apply_inl, h]; ring
  · by_cases h : i = k
    · simp [h]
    · simp [wideMatrixMutation_apply_inr, h]; ring

/-- Scale mutable row `i` of the principal part of `B : Matrix K (K ⊕ M) ℤ` by `(d i : ℤ)` while
fixing frozen columns. -/
def rowScalePrincipal (d : K → ℕ) (B : Matrix K (K ⊕ M) ℤ) : Matrix K (K ⊕ M) ℤ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl j' => (d i : ℤ) * B i (Sum.inl j')
    | Sum.inr m => B i (Sum.inr m)

theorem rowScalePrincipal_def (d : K → ℕ) (B : Matrix K (K ⊕ M) ℤ) :
    rowScalePrincipal d B = Matrix.of fun i j ↦ match j with
      | Sum.inl j' => (d i : ℤ) * B i (Sum.inl j')
      | Sum.inr m => B i (Sum.inr m) := by rfl

@[simp, grind =]
theorem rowScalePrincipal_apply_inl (d : K → ℕ) (B : Matrix K (K ⊕ M) ℤ)
    (i j : K) : rowScalePrincipal d B i (Sum.inl j) = (d i : ℤ) * B i (Sum.inl j) := by rfl

@[simp, grind =]
theorem rowScalePrincipal_apply_inr (d : K → ℕ) (B : Matrix K (K ⊕ M) ℤ) (i : K)
    (m : M) : rowScalePrincipal d B i (Sum.inr m) = B i (Sum.inr m) := by rfl

private lemma natCast_mul_posPart (n : ℕ) (a : ℤ) : ((n : ℤ) * a)⁺ = (n : ℤ) * a⁺ := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]

private lemma natCast_mul_negPart (n : ℕ) (a : ℤ) : ((n : ℤ) * a)⁻ = (n : ℤ) * a⁻ := by
  rw [negPart_def, negPart_def, ← mul_neg, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]

/-- `rowScalePrincipal d` intertwines `modifiedMatrixMutation d` with `wideMatrixMutation`. -/
theorem wideMatrixMutation_rowScalePrincipal [DecidableEq K] (d : K → ℕ)
    (B : Matrix K (K ⊕ M) ℤ) (k : K) :
    wideMatrixMutation (rowScalePrincipal d B) k =
      rowScalePrincipal d (modifiedMatrixMutation d B k) := by
  ext i (j | m)
  · by_cases hik : i = k
    · subst hik; simp
    by_cases hjk : j = k
    · subst hjk; simp
    simp only [wideMatrixMutation_apply_inl, rowScalePrincipal_apply_inl,
      modifiedMatrixMutation_apply_inl, hik, hjk, or_self, ↓reduceIte,
      natCast_mul_posPart, natCast_mul_negPart]
    ring
  · by_cases hik : i = k
    · subst hik; simp
    simp only [wideMatrixMutation_apply_inr, rowScalePrincipal_apply_inr,
      rowScalePrincipal_apply_inl, modifiedMatrixMutation_apply_inr, hik, ↓reduceIte,
      natCast_mul_posPart, natCast_mul_negPart]
    ring

/-- If `(d i : ℤ)` divides every entry in row `i` of `principalPart B` for all `i : K`, then the
same row-divisibility property holds after any mutation word `w : List K`. -/
theorem row_dvd_principalPart_wideMatrixMutationWord [DecidableEq K] {d : K → ℕ}
    {B : Matrix K (K ⊕ M) ℤ} (hdvd : ∀ i j : K, (d i : ℤ) ∣ B i (Sum.inl j)) (w : List K) :
    ∀ i j : K, (d i : ℤ) ∣ wideMatrixMutationWord B w i (Sum.inl j) := by
  have step : ∀ {B' : Matrix K (K ⊕ M) ℤ}, (∀ i j : K, (d i : ℤ) ∣ B' i (Sum.inl j)) →
      ∀ (k i j : K), (d i : ℤ) ∣ wideMatrixMutation B' k i (Sum.inl j) := by
    intro B' hB' k i j
    by_cases hik : i = k
    · rw [hik, wideMatrixMutation_apply_row]; exact (hB' k j).neg_right
    by_cases hjk : j = k
    · rw [hjk, wideMatrixMutation_apply_col]; exact (hB' i k).neg_right
    rw [wideMatrixMutation_apply_of_ne B' hik (fun h ↦ hjk (Sum.inl.inj h))]
    obtain ⟨q, hq⟩ := hB' i k
    have hd_pos : (d i : ℤ) ∣ (B' i (Sum.inl k))⁺ := by
      rcases le_or_gt 0 (B' i (Sum.inl k)) with h0 | h0
      · rw [posPart_eq_self.mpr h0]; exact ⟨q, hq⟩
      · rw [posPart_eq_zero.mpr h0.le]; exact dvd_zero _
    have hd_neg : (d i : ℤ) ∣ (B' i (Sum.inl k))⁻ := by
      rcases le_or_gt (B' i (Sum.inl k)) 0 with h0 | h0
      · rw [negPart_eq_neg.mpr h0]; exact ⟨-q, by rw [hq]; ring⟩
      · rw [negPart_eq_zero.mpr h0.le]; exact dvd_zero _
    exact dvd_sub (dvd_add (hB' i j) (dvd_mul_of_dvd_left hd_pos _))
      (dvd_mul_of_dvd_left hd_neg _)
  induction w generalizing B with
  | nil => exact hdvd
  | cons k w ih => exact ih (step hdvd k)

end WideMatrix

end ClusterAlgebra

namespace Matrix

/-- Any skew-symmetrizer of `ClusterAlgebra.principalPart B` also skew-symmetrizes
`ClusterAlgebra.principalPart (ClusterAlgebra.wideMatrixMutation B k)`. -/
protected theorem IsSkewSymmetrizer.wideMatrixMutation {K M : Type*} [DecidableEq K]
    {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ}
    (h : (ClusterAlgebra.principalPart B).IsSkewSymmetrizer d) (k : K) :
    (ClusterAlgebra.principalPart (ClusterAlgebra.wideMatrixMutation B k)).IsSkewSymmetrizer d := by
  rw [ClusterAlgebra.principalPart_wideMatrixMutation]
  exact h.matrixMutation k

/-- Any skew-symmetrizer of `ClusterAlgebra.principalPart B` is preserved along any mutation word
`w : List K`. -/
protected theorem IsSkewSymmetrizer.wideMatrixMutationWord {K M : Type*} [DecidableEq K]
    {B : Matrix K (K ⊕ M) ℤ} {d : K → ℤ}
    (h : (ClusterAlgebra.principalPart B).IsSkewSymmetrizer d) (w : List K) :
    (ClusterAlgebra.principalPart
      (ClusterAlgebra.wideMatrixMutationWord B w)).IsSkewSymmetrizer d := by
  induction w generalizing B with
  | nil => exact h
  | cons k w ih => exact ih (h.wideMatrixMutation k)

end Matrix
