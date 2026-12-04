module

public import PaperLib.Algebra.ClusterAlgebra.Seed
public import PaperLib.Algebra.ClusterAlgebra.Subalgebra
public import PaperLib.Algebra.ClusterScattering.CartanWeyl
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Cluster Algebras, Companion Matrices, and Reciprocal Exchange Polynomials

Formalizes Chekhov--Shapiro / Nakanishi--Rupel coefficient-free generalized cluster algebras with
ground-ring exchange parameters on top of `PaperLib.Algebra.ClusterAlgebra.Seed`,
`PaperLib.Algebra.ClusterAlgebra.Subalgebra`, `PaperLib.Algebra.ClusterScattering.CartanWeyl`,
and `TauCeti.LinearAlgebra.RootSystem.DynkinType`:

1. **Generalized matrix mutation and right companion matrices**: `TauCeti.generalizedMatrixMutation`
   with equivalence to the asymmetric Chekhov--Shapiro formula, agreement with ordinary
   `TauCeti.matrixMutation` at `r k = 1`, involutivity, negation and submatrix equivariance,
   skew-symmetrizer preservation, and the right companion `TauCeti.rightCompanion` intertwining
   generalized and ordinary matrix mutation while transporting skew-symmetrizers.
2. **Reciprocal exchange polynomials and generalized tuple mutation**: `TauCeti.IsReciprocalCoeffs`,
   the homogeneous exchange polynomial `TauCeti.generalizedExchangePoly` with homomorphism
   equivariance, specialization to `clusterExchangeBinomial`, diagonal independence, negation and
   mutation invariance under reciprocity, univariate factorization, and
   `TauCeti.generalizedTupleMutation` with its exchange relation, equivariance, and involutivity.
3. **Bundled generalized cluster seeds and generalized cluster algebras**:
   `TauCeti.GeneralizedClusterSeed` with `mutate`, `mutateWord`, `mutate_mutate`, homomorphism
   pushforward `map`, `clusterVariables`, `clusterAlgebra`, exact image theorems, and the
   specialization bridge `toClusterSeed`.
4. **Rank-two $C_2$ and non-reciprocal witnesses over `ℚ`**: a type-$C_2$ generalized cluster seed
   realizing `(DynkinType.C 2).cartanMatrix` via its right companion's Cartan counterpart, paired
   with a non-reciprocal triple `![1, 2, 3]` and a `Fin 2` seed refuting involutivity without
   reciprocity.

## Main declarations

- `TauCeti.generalizedMatrixMutation`, `TauCeti.generalizedMatrixMutation_apply_of_ne_eq_add`,
  `TauCeti.generalizedMatrixMutation_one`,
  `TauCeti.generalizedMatrixMutation_generalizedMatrixMutation`,
  `TauCeti.generalizedMatrixMutation_involutive`, `TauCeti.generalizedMatrixMutation_neg`,
  `TauCeti.generalizedMatrixMutation_submatrix`,
  `Matrix.IsSkewSymmetrizer.generalizedMatrixMutation`
- `TauCeti.rightCompanion`, `TauCeti.rightCompanion_eq_mul_diagonal`, `TauCeti.rightCompanion_one`,
  `TauCeti.rightCompanion_generalizedMatrixMutation`, `Matrix.IsSkewSymmetrizer.rightCompanion`
- `TauCeti.IsReciprocalCoeffs`, `TauCeti.isReciprocalCoeffs_iff`, `TauCeti.isReciprocalCoeffs_map`,
  `TauCeti.generalizedExchangePoly`, `TauCeti.map_generalizedExchangePoly`,
  `TauCeti.generalizedExchangePoly_eq_clusterExchangeBinomial`,
  `TauCeti.generalizedExchangePoly_congr_of_diag_eq_zero`,
  `TauCeti.generalizedExchangePoly_neg_of_reciprocal`,
  `TauCeti.generalizedExchangePoly_generalizedMatrixMutation_same`,
  `TauCeti.generalizedExchangePoly_eq_mul_eval`
- `TauCeti.generalizedTupleMutation`, `TauCeti.mul_generalizedTupleMutation_same`,
  `TauCeti.map_generalizedTupleMutation`,
  `TauCeti.generalizedTupleMutation_generalizedTupleMutation`
- `TauCeti.GeneralizedClusterSeed`, `TauCeti.GeneralizedClusterSeed.mutate`,
  `TauCeti.GeneralizedClusterSeed.mutateWord`, `TauCeti.GeneralizedClusterSeed.mutate_mutate`,
  `TauCeti.GeneralizedClusterSeed.map`, `TauCeti.GeneralizedClusterSeed.map_mutate`,
  `TauCeti.GeneralizedClusterSeed.map_mutateWord`,
  `TauCeti.GeneralizedClusterSeed.clusterVariables`,
  `TauCeti.GeneralizedClusterSeed.clusterAlgebra`,
  `TauCeti.GeneralizedClusterSeed.map_clusterVariables`,
  `TauCeti.GeneralizedClusterSeed.map_clusterAlgebra`,
  `TauCeti.GeneralizedClusterSeed.map_clusterAlgebra_int`,
  `TauCeti.GeneralizedClusterSeed.toClusterSeed`,
  `TauCeti.GeneralizedClusterSeed.toClusterSeed_mutate`
- `TauCeti.c2GeneralizedMatrix`, `TauCeti.c2Multiplicity`, `TauCeti.c2GeneralizedSeed`,
  `TauCeti.isReciprocalCoeffs_c2GeneralizedSeed`, `TauCeti.mutate_mutate_c2GeneralizedSeed`,
  `TauCeti.cartanCounterpart_rightCompanion_c2GeneralizedMatrix`,
  `TauCeti.not_isReciprocalCoeffs_nonReciprocalTriple`, `TauCeti.nonReciprocalGeneralizedSeed`,
  `TauCeti.mutate_mutate_nonReciprocalGeneralizedSeed_ne_self`,
  `TauCeti.exists_generalizedClusterSeed_mutate_mutate_ne_self`

## Source correspondence

- `subsec:ca-generalized`: entire module.
- `def:ca-generalized-mutation-companion`: `TauCeti.generalizedMatrixMutation`,
  `TauCeti.rightCompanion`.
- `prop:ca-generalized-matrix-companion`: `TauCeti.generalizedMatrixMutation_apply_of_ne_eq_add`,
  `TauCeti.generalizedMatrixMutation_one`,
  `TauCeti.generalizedMatrixMutation_generalizedMatrixMutation`,
  `TauCeti.generalizedMatrixMutation_involutive`, `TauCeti.generalizedMatrixMutation_neg`,
  `TauCeti.generalizedMatrixMutation_submatrix`,
  `Matrix.IsSkewSymmetrizer.generalizedMatrixMutation`,
  `TauCeti.rightCompanion_eq_mul_diagonal`, `TauCeti.rightCompanion_one`,
  `TauCeti.rightCompanion_generalizedMatrixMutation`, `Matrix.IsSkewSymmetrizer.rightCompanion`.
- `def:ca-generalized-seed-algebra`: `TauCeti.IsReciprocalCoeffs`,
  `TauCeti.generalizedExchangePoly`, `TauCeti.generalizedTupleMutation`,
  `TauCeti.GeneralizedClusterSeed`, `TauCeti.GeneralizedClusterSeed.mutate`,
  `TauCeti.GeneralizedClusterSeed.mutateWord`, `TauCeti.GeneralizedClusterSeed.map`,
  `TauCeti.GeneralizedClusterSeed.clusterVariables`,
  `TauCeti.GeneralizedClusterSeed.clusterAlgebra`, `TauCeti.GeneralizedClusterSeed.toClusterSeed`.
- `thm:ca-generalized-seed-involutivity-functoriality`:
  `TauCeti.generalizedExchangePoly_eq_clusterExchangeBinomial`,
  `TauCeti.generalizedExchangePoly_congr_of_diag_eq_zero`,
  `TauCeti.generalizedExchangePoly_neg_of_reciprocal`,
  `TauCeti.generalizedExchangePoly_generalizedMatrixMutation_same`,
  `TauCeti.generalizedExchangePoly_eq_mul_eval`, `TauCeti.mul_generalizedTupleMutation_same`,
  `TauCeti.map_generalizedTupleMutation`,
  `TauCeti.generalizedTupleMutation_generalizedTupleMutation`,
  `TauCeti.GeneralizedClusterSeed.mutate_mutate`, `TauCeti.GeneralizedClusterSeed.map_mutate`,
  `TauCeti.GeneralizedClusterSeed.map_mutateWord`,
  `TauCeti.GeneralizedClusterSeed.map_clusterVariables`,
  `TauCeti.GeneralizedClusterSeed.map_clusterAlgebra`,
  `TauCeti.GeneralizedClusterSeed.map_clusterAlgebra_int`,
  `TauCeti.GeneralizedClusterSeed.toClusterSeed_mutate`.
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Generalized Matrix Mutation and Right Companion Matrices -/

section GeneralizedMatrixMutation

variable {K K' : Type*}

/-- Generalized Chekhov--Shapiro / Nakanishi--Rupel matrix mutation of `B : Matrix K K ℤ` in
direction `k : K` with multiplicity degrees `r : K → ℕ`. -/
def generalizedMatrixMutation [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ) (k : K) :
    Matrix K K ℤ :=
  Matrix.of fun i j ↦
    if i = k ∨ j = k then -B i j
    else B i j + (r k : ℤ) * ((B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻)

theorem generalizedMatrixMutation_def [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ) (k : K) :
    generalizedMatrixMutation r B k =
      Matrix.of fun i j ↦
        if i = k ∨ j = k then -B i j
        else B i j + (r k : ℤ) * ((B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻) := rfl

theorem generalizedMatrixMutation_apply [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ)
    (k i j : K) :
    generalizedMatrixMutation r B k i j =
      if i = k ∨ j = k then -B i j
      else B i j + (r k : ℤ) * ((B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻) := rfl

@[simp, grind =]
theorem generalizedMatrixMutation_apply_row [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ)
    (k j : K) : generalizedMatrixMutation r B k k j = -B k j := by
  simp [generalizedMatrixMutation_apply]

@[simp, grind =]
theorem generalizedMatrixMutation_apply_col [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ)
    (k i : K) : generalizedMatrixMutation r B k i k = -B i k := by
  simp [generalizedMatrixMutation_apply]

theorem generalizedMatrixMutation_apply_of_ne [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ)
    {k i j : K} (hi : i ≠ k) (hj : j ≠ k) :
    generalizedMatrixMutation r B k i j =
      B i j + (r k : ℤ) * ((B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻) := by
  simp [generalizedMatrixMutation_apply, hi, hj]

private lemma posPart_mul_posPart_sub_negPart_mul_negPart (a b : ℤ) :
    a⁺ * b⁺ - a⁻ * b⁻ = a * b⁻ + a⁺ * b := by
  have ha : a = a⁺ - a⁻ := (posPart_sub_negPart a).symm
  have hb : b = b⁺ - b⁻ := (posPart_sub_negPart b).symm
  calc
    a⁺ * b⁺ - a⁻ * b⁻ = (a⁺ - a⁻) * b⁻ + a⁺ * (b⁺ - b⁻) := by ring
    _ = a * b⁻ + a⁺ * b := by rw [← ha, ← hb]

/-- Off row `k` and column `k`, `generalizedMatrixMutation r B k i j` equals the asymmetric
Chekhov--Shapiro / Nakanishi--Rupel expression
`B i j + (r k : ℤ) * (B i k * (B k j)⁻ + (B i k)⁺ * B k j)`. -/
theorem generalizedMatrixMutation_apply_of_ne_eq_add [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ)
    {k i j : K} (hi : i ≠ k) (hj : j ≠ k) :
    generalizedMatrixMutation r B k i j =
      B i j + (r k : ℤ) * (B i k * (B k j)⁻ + (B i k)⁺ * B k j) := by
  rw [generalizedMatrixMutation_apply_of_ne r B hi hj,
    posPart_mul_posPart_sub_negPart_mul_negPart]

/-- When `r k = 1`, `generalizedMatrixMutation r B k` agrees with ordinary
`TauCeti.matrixMutation (Function.Embedding.refl K) B k`. -/
theorem generalizedMatrixMutation_one [DecidableEq K] {r : K → ℕ} (B : Matrix K K ℤ) {k : K}
    (hr : r k = 1) :
    generalizedMatrixMutation r B k = matrixMutation (Function.Embedding.refl K) B k := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  by_cases hj : j = k
  · subst hj; simp
  rw [generalizedMatrixMutation_apply_of_ne r B hi hj, matrixMutation_refl_apply_of_ne hi hj, hr]
  push_cast; ring

/-- Mutating twice in the same direction `k` recovers `B`. -/
@[simp, grind =]
theorem generalizedMatrixMutation_generalizedMatrixMutation [DecidableEq K] (r : K → ℕ)
    (B : Matrix K K ℤ) (k : K) :
    generalizedMatrixMutation r (generalizedMatrixMutation r B k) k = B := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  by_cases hj : j = k
  · subst hj; simp
  simp only [generalizedMatrixMutation_apply_of_ne r _ hi hj, generalizedMatrixMutation_apply_row,
    generalizedMatrixMutation_apply_col, posPart_neg, negPart_neg]
  ring

/-- Generalized matrix mutation in a fixed direction `k` is an involution. -/
theorem generalizedMatrixMutation_involutive [DecidableEq K] (r : K → ℕ) (k : K) :
    Function.Involutive fun B : Matrix K K ℤ ↦ generalizedMatrixMutation r B k :=
  fun B ↦ generalizedMatrixMutation_generalizedMatrixMutation r B k

/-- Generalized matrix mutation commutes with matrix negation. -/
@[simp, grind =]
theorem generalizedMatrixMutation_neg [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ) (k : K) :
    generalizedMatrixMutation r (-B) k = -generalizedMatrixMutation r B k := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  by_cases hj : j = k
  · subst hj; simp
  simp only [generalizedMatrixMutation_apply_of_ne r _ hi hj, Matrix.neg_apply, posPart_neg,
    negPart_neg]
  ring

/-- Generalized matrix mutation commutes with injective principal submatrix restriction. -/
theorem generalizedMatrixMutation_submatrix [DecidableEq K] [DecidableEq K'] {f : K' → K}
    (hf : Function.Injective f) (r : K → ℕ) (B : Matrix K K ℤ) (k : K') :
    generalizedMatrixMutation (r ∘ f) (B.submatrix f f) k =
      (generalizedMatrixMutation r B (f k)).submatrix f f := by
  ext i j
  simp only [generalizedMatrixMutation_apply, submatrix_apply, Function.comp_apply, hf.eq_iff]

/-- A skew-symmetrizer of `B` remains a skew-symmetrizer of `generalizedMatrixMutation r B k`. -/
protected theorem _root_.Matrix.IsSkewSymmetrizer.generalizedMatrixMutation [DecidableEq K]
    {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (r : K → ℕ) (k : K) :
    (generalizedMatrixMutation r B k).IsSkewSymmetrizer s where
  pos := h.pos
  mul_apply i j := by
    obtain rfl | hi := eq_or_ne i k
    · rw [generalizedMatrixMutation_apply_row, generalizedMatrixMutation_apply_col]
      linear_combination -h.mul_apply i j
    obtain rfl | hj := eq_or_ne j k
    · rw [generalizedMatrixMutation_apply_row, generalizedMatrixMutation_apply_col]
      linear_combination -h.mul_apply i j
    rw [generalizedMatrixMutation_apply_of_ne r B hi hj,
      generalizedMatrixMutation_apply_of_ne r B hj hi]
    linear_combination h.mul_apply i j +
      (r k : ℤ) * (B k j)⁺ * h.mul_posPart i k -
      (r k : ℤ) * (B k j)⁻ * h.mul_negPart i k +
      (r k : ℤ) * (B k i)⁻ * h.mul_posPart k j -
      (r k : ℤ) * (B k i)⁺ * h.mul_negPart k j

/-- The *right companion matrix* $B \cdot \mathrm{diag}(r)$ of `B` with multiplicity degrees
`r : K → ℕ`, having entries `B i j * (r j : ℤ)`. -/
def rightCompanion (r : K → ℕ) (B : Matrix K K ℤ) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ B i j * (r j : ℤ)

theorem rightCompanion_def (r : K → ℕ) (B : Matrix K K ℤ) :
    rightCompanion r B = Matrix.of fun i j ↦ B i j * (r j : ℤ) := rfl

@[simp, grind =]
theorem rightCompanion_apply (r : K → ℕ) (B : Matrix K K ℤ) (i j : K) :
    rightCompanion r B i j = B i j * (r j : ℤ) := rfl

/-- Over a finite index set, `rightCompanion r B` equals
`B * Matrix.diagonal (fun j ↦ (r j : ℤ))`. -/
theorem rightCompanion_eq_mul_diagonal [Fintype K] [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ) :
    rightCompanion r B = B * Matrix.diagonal (fun j ↦ (r j : ℤ)) := by
  ext i j; simp [Matrix.mul_diagonal]

@[simp, grind =]
theorem rightCompanion_one (B : Matrix K K ℤ) : rightCompanion (fun _ ↦ 1) B = B := by
  ext i j; simp

private lemma posPart_mul_natCast (a : ℤ) (n : ℕ) : (a * (n : ℤ))⁺ = a⁺ * (n : ℤ) := by
  rw [posPart_def, posPart_def, max_mul_of_nonneg _ _ (Nat.cast_nonneg n), zero_mul]

private lemma negPart_mul_natCast (a : ℤ) (n : ℕ) : (a * (n : ℤ))⁻ = a⁻ * (n : ℤ) := by
  rw [negPart_def, negPart_def, ← neg_mul, max_mul_of_nonneg _ _ (Nat.cast_nonneg n), zero_mul]

/-- The right companion intertwines generalized matrix mutation with ordinary Fomin--Zelevinsky
matrix mutation for any multiplicity family `r : K → ℕ`. -/
theorem rightCompanion_generalizedMatrixMutation [DecidableEq K] (r : K → ℕ) (B : Matrix K K ℤ)
    (k : K) :
    rightCompanion r (generalizedMatrixMutation r B k) =
      matrixMutation (Function.Embedding.refl K) (rightCompanion r B) k := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp
  by_cases hj : j = k
  · subst hj; simp
  rw [rightCompanion_apply, generalizedMatrixMutation_apply_of_ne r B hi hj,
    matrixMutation_refl_apply_of_ne hi hj, rightCompanion_apply, rightCompanion_apply,
    rightCompanion_apply, posPart_mul_natCast, posPart_mul_natCast, negPart_mul_natCast,
    negPart_mul_natCast]
  ring

/-- If `s` skew-symmetrizes `B` and `∀ i, 0 < r i`, then `fun i ↦ s i * (r i : ℤ)`
skew-symmetrizes `rightCompanion r B`. -/
protected theorem _root_.Matrix.IsSkewSymmetrizer.rightCompanion {B : Matrix K K ℤ} {s : K → ℤ}
    (hB : B.IsSkewSymmetrizer s) {r : K → ℕ} (hr : ∀ i, 0 < r i) :
    (rightCompanion r B).IsSkewSymmetrizer (fun i ↦ s i * (r i : ℤ)) where
  pos i := mul_pos (hB.pos i) (Nat.cast_pos.mpr (hr i))
  mul_apply i j := by
    simp only [rightCompanion_apply]
    linear_combination (r i : ℤ) * (r j : ℤ) * hB.mul_apply i j

end GeneralizedMatrixMutation

/-! ### 2. Reciprocal Exchange Polynomials and Generalized Tuple Mutation -/

section ExchangePolynomials

/-- A coefficient tuple `z : Fin (r + 1) → R` is *reciprocal* (palindromic with unit endpoints)
if `z 0 = 1`, `z ⟨r, Nat.lt_succ_self r⟩ = 1`, and `z s.rev = z s` for all `s : Fin (r + 1)`. -/
def IsReciprocalCoeffs {R : Type*} [CommSemiring R] {r : ℕ} (z : Fin (r + 1) → R) : Prop :=
  z 0 = 1 ∧ z ⟨r, Nat.lt_succ_self r⟩ = 1 ∧ ∀ s : Fin (r + 1), z s.rev = z s

theorem isReciprocalCoeffs_def {R : Type*} [CommSemiring R] {r : ℕ} (z : Fin (r + 1) → R) :
    IsReciprocalCoeffs z ↔
      z 0 = 1 ∧ z ⟨r, Nat.lt_succ_self r⟩ = 1 ∧ ∀ s : Fin (r + 1), z s.rev = z s := Iff.rfl

@[simp, grind =]
theorem isReciprocalCoeffs_iff {R : Type*} [CommSemiring R] {r : ℕ} (z : Fin (r + 1) → R) :
    IsReciprocalCoeffs z ↔
      z 0 = 1 ∧ z ⟨r, Nat.lt_succ_self r⟩ = 1 ∧ ∀ s : Fin (r + 1), z s.rev = z s := Iff.rfl

/-- Ring homomorphisms preserve `IsReciprocalCoeffs`. -/
theorem isReciprocalCoeffs_map {R S H : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike H R S] [RingHomClass H R S] {r : ℕ} {z : Fin (r + 1) → R}
    (φ : H) (hz : IsReciprocalCoeffs z) : IsReciprocalCoeffs (φ ∘ z) :=
  ⟨by simp [hz.1], by simp [hz.2.1], fun s ↦ by simp [hz.2.2 s]⟩

variable {K F F' : Type*} [Fintype K] [CommSemiring F]

/-- The homogeneous generalized exchange polynomial
$\sum_{s=0}^{r_k} z_{k, s} M_-(x, B, k)^{r_k - s} M_+(x, B, k)^s$ in direction `k`. -/
def generalizedExchangePoly (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) (k : K) : F :=
  ∑ s : Fin (r k + 1),
    z k s * clusterNegMonomial x B k ^ (r k - s.1) * clusterPosMonomial x B k ^ s.1

theorem generalizedExchangePoly_def (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    generalizedExchangePoly r z x B k =
      ∑ s : Fin (r k + 1),
        z k s * clusterNegMonomial x B k ^ (r k - s.1) * clusterPosMonomial x B k ^ s.1 := rfl

@[simp, grind =]
theorem map_generalizedExchangePoly [CommSemiring F'] {H : Type*} [FunLike H F F']
    [RingHomClass H F F'] (φ : H) (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    φ (generalizedExchangePoly r z x B k) =
      generalizedExchangePoly r (fun j ↦ φ ∘ z j) (φ ∘ x) B k := by
  simp [generalizedExchangePoly_def, map_sum, map_mul, map_pow]

/-- When `r k = 1` and the endpoint coefficients equal `1`, `generalizedExchangePoly` specializes
to `clusterExchangeBinomial`. -/
theorem generalizedExchangePoly_eq_clusterExchangeBinomial {r : K → ℕ}
    {z : (k : K) → Fin (r k + 1) → F} (x : K → F) (B : Matrix K K ℤ) {k : K}
    (hr : r k = 1) (hz0 : z k 0 = 1) (hz1 : z k ⟨r k, Nat.lt_succ_self (r k)⟩ = 1) :
    generalizedExchangePoly r z x B k = clusterExchangeBinomial x B k := by
  rw [generalizedExchangePoly_def, clusterExchangeBinomial_def]
  let e : Fin 2 ≃ Fin (r k + 1) := finCongr (by omega)
  have he0 : e 0 = 0 := Fin.ext rfl
  have he1 : e 1 = ⟨r k, Nat.lt_succ_self (r k)⟩ := Fin.ext (by simp [e, hr])
  rw [← Equiv.sum_comp e, Fin.sum_univ_two, he0, he1, hz0, hz1]
  simp [hr, add_comm]

/-- When `B k k = 0`, `generalizedExchangePoly r z x B k` depends only on `x i` for `i ≠ k`. -/
theorem generalizedExchangePoly_congr_of_diag_eq_zero (r : K → ℕ)
    (z : (k : K) → Fin (r k + 1) → F) {x y : K → F} {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (hxy : ∀ i, i ≠ k → x i = y i) :
    generalizedExchangePoly r z x B k = generalizedExchangePoly r z y B k := by
  simp only [generalizedExchangePoly_def,
    clusterPosMonomial_congr_of_diag_eq_zero hB hxy,
    clusterNegMonomial_congr_of_diag_eq_zero hB hxy]

@[simp, grind =]
theorem generalizedExchangePoly_update_self_of_diag_eq_zero [DecidableEq K] (r : K → ℕ)
    (z : (k : K) → Fin (r k + 1) → F) (x : K → F) {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (v : F) :
    generalizedExchangePoly r z (Function.update x k v) B k =
      generalizedExchangePoly r z x B k :=
  generalizedExchangePoly_congr_of_diag_eq_zero r z hB fun _ hi ↦ Function.update_of_ne hi v x

/-- Negating `B` preserves `generalizedExchangePoly r z x B k` whenever `z k` is reciprocal. -/
theorem generalizedExchangePoly_neg_of_reciprocal (r : K → ℕ)
    {z : (k : K) → Fin (r k + 1) → F} (x : K → F) (B : Matrix K K ℤ) {k : K}
    (hz : IsReciprocalCoeffs (z k)) :
    generalizedExchangePoly r z x (-B) k = generalizedExchangePoly r z x B k := by
  rw [generalizedExchangePoly_def, generalizedExchangePoly_def, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : s.1 ≤ r k := Nat.le_of_lt_succ s.2
  have hrev1 : r k - s.rev.1 = s.1 := by simp only [Fin.val_rev]; omega
  have hrev2 : s.rev.1 = r k - s.1 := by simp only [Fin.val_rev]; omega
  rw [Fin.revPerm_apply, clusterNegMonomial_neg, clusterPosMonomial_neg, hz.2.2 s, hrev1, hrev2,
    mul_right_comm]

@[simp, grind =]
theorem clusterPosMonomial_generalizedMatrixMutation_same [DecidableEq K] (r : K → ℕ) (x : K → F)
    (B : Matrix K K ℤ) (k : K) :
    clusterPosMonomial x (generalizedMatrixMutation r B k) k = clusterNegMonomial x B k := by
  simp [clusterPosMonomial_def, clusterNegMonomial_def]

@[simp, grind =]
theorem clusterNegMonomial_generalizedMatrixMutation_same [DecidableEq K] (r : K → ℕ) (x : K → F)
    (B : Matrix K K ℤ) (k : K) :
    clusterNegMonomial x (generalizedMatrixMutation r B k) k = clusterPosMonomial x B k := by
  simp [clusterPosMonomial_def, clusterNegMonomial_def]

/-- Mutating `B` in direction `k` preserves `generalizedExchangePoly r z x B k` whenever `z k` is
reciprocal. -/
theorem generalizedExchangePoly_generalizedMatrixMutation_same [DecidableEq K] (r : K → ℕ)
    {z : (k : K) → Fin (r k + 1) → F} (x : K → F) (B : Matrix K K ℤ) {k : K}
    (hz : IsReciprocalCoeffs (z k)) :
    generalizedExchangePoly r z x (generalizedMatrixMutation r B k) k =
      generalizedExchangePoly r z x B k := by
  have h1 :
      generalizedExchangePoly r z x (generalizedMatrixMutation r B k) k =
        generalizedExchangePoly r z x (-B) k := by
    simp [generalizedExchangePoly_def]
  rw [h1, generalizedExchangePoly_neg_of_reciprocal r x B hz]

/-- Univariate polynomial form of `generalizedExchangePoly` over a field: when
`clusterNegMonomial x B k ≠ 0`, `generalizedExchangePoly r z x B k` factors as
`M_- ^ r k * ∑ s, z k s * (M_+ / M_-) ^ s.1`. -/
theorem generalizedExchangePoly_eq_mul_eval {F : Type*} [Field F] (r : K → ℕ)
    (z : (k : K) → Fin (r k + 1) → F) (x : K → F) (B : Matrix K K ℤ) (k : K)
    (hM : clusterNegMonomial x B k ≠ 0) :
    generalizedExchangePoly r z x B k =
      clusterNegMonomial x B k ^ r k *
        ∑ s : Fin (r k + 1),
          z k s * (clusterPosMonomial x B k / clusterNegMonomial x B k) ^ s.1 := by
  rw [generalizedExchangePoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : s.1 ≤ r k := Nat.le_of_lt_succ s.2
  have hsplit : clusterNegMonomial x B k ^ r k =
      clusterNegMonomial x B k ^ (r k - s.1) * clusterNegMonomial x B k ^ s.1 := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [div_pow, hsplit]
  have hpow : clusterNegMonomial x B k ^ s.1 ≠ 0 := pow_ne_zero s.1 hM
  field_simp [hpow]

end ExchangePolynomials

section GeneralizedTupleMutation

variable {K F F' : Type*} [Fintype K] [DecidableEq K] [Field F]

/-- Generalized cluster tuple mutation in direction `k : K`, replacing `x k` by
`(x k)⁻¹ * generalizedExchangePoly r z x B k` and fixing all coordinates `i ≠ k`. -/
def generalizedTupleMutation (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) (k : K) : K → F := fun i ↦
  if i = k then (x k)⁻¹ * generalizedExchangePoly r z x B k else x i

theorem generalizedTupleMutation_def (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    generalizedTupleMutation r z x B k =
      fun i ↦ if i = k then (x k)⁻¹ * generalizedExchangePoly r z x B k else x i := rfl

@[simp, grind =]
theorem generalizedTupleMutation_apply (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) (k i : K) :
    generalizedTupleMutation r z x B k i =
      if i = k then (x k)⁻¹ * generalizedExchangePoly r z x B k else x i := rfl

theorem generalizedTupleMutation_apply_same (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    generalizedTupleMutation r z x B k k = (x k)⁻¹ * generalizedExchangePoly r z x B k := by
  simp [generalizedTupleMutation_apply]

theorem generalizedTupleMutation_apply_of_ne (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    (x : K → F) (B : Matrix K K ℤ) {k i : K} (h : i ≠ k) :
    generalizedTupleMutation r z x B k i = x i := by
  simp [generalizedTupleMutation_apply, h]

/-- Generalized exchange relation: when `x k ≠ 0`, `x k * x'_k = generalizedExchangePoly`. -/
theorem mul_generalizedTupleMutation_same (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    {x : K → F} (B : Matrix K K ℤ) {k : K} (hx : x k ≠ 0) :
    x k * generalizedTupleMutation r z x B k k = generalizedExchangePoly r z x B k := by
  rw [generalizedTupleMutation_apply_same, mul_inv_cancel_left₀ hx]

/-- Right-multiplied form of the generalized exchange relation. -/
theorem generalizedTupleMutation_same_mul (r : K → ℕ) (z : (k : K) → Fin (r k + 1) → F)
    {x : K → F} (B : Matrix K K ℤ) {k : K} (hx : x k ≠ 0) :
    generalizedTupleMutation r z x B k k * x k = generalizedExchangePoly r z x B k := by
  rw [mul_comm, mul_generalizedTupleMutation_same r z B hx]

/-- Field homomorphisms commute strictly with `generalizedTupleMutation`. -/
theorem map_generalizedTupleMutation [Field F'] (φ : F →+* F') (r : K → ℕ)
    (z : (k : K) → Fin (r k + 1) → F) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    φ ∘ generalizedTupleMutation r z x B k =
      generalizedTupleMutation r (fun j ↦ φ ∘ z j) (φ ∘ x) B k := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [generalizedTupleMutation_apply, map_mul, map_inv₀]
  · simp [generalizedTupleMutation_apply, hik]

/-- When `B k k = 0` and `z k` is reciprocal, `generalizedExchangePoly` is invariant under
simultaneous tuple and matrix mutation in direction `k`. -/
theorem generalizedExchangePoly_generalizedTupleMutation_same (r : K → ℕ)
    {z : (k : K) → Fin (r k + 1) → F} (x : K → F) {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (hz : IsReciprocalCoeffs (z k)) :
    generalizedExchangePoly r z (generalizedTupleMutation r z x B k)
      (generalizedMatrixMutation r B k) k = generalizedExchangePoly r z x B k := by
  rw [generalizedExchangePoly_generalizedMatrixMutation_same r _ B hz]
  exact generalizedExchangePoly_congr_of_diag_eq_zero r z hB fun _ hi ↦
    generalizedTupleMutation_apply_of_ne r z x B hi

/-- Involutivity of generalized tuple mutation under `B k k = 0`, `x k ≠ 0`,
`generalizedExchangePoly r z x B k ≠ 0`, and `IsReciprocalCoeffs (z k)`. -/
theorem generalizedTupleMutation_generalizedTupleMutation (r : K → ℕ)
    {z : (k : K) → Fin (r k + 1) → F} {x : K → F} {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (hx : x k ≠ 0) (hE : generalizedExchangePoly r z x B k ≠ 0)
    (hz : IsReciprocalCoeffs (z k)) :
    generalizedTupleMutation r z (generalizedTupleMutation r z x B k)
      (generalizedMatrixMutation r B k) k = x := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [generalizedTupleMutation_apply, ↓reduceIte,
      generalizedExchangePoly_generalizedTupleMutation_same r x hB hz]
    have hx' : (x i)⁻¹ * generalizedExchangePoly r z x B i ≠ 0 :=
      mul_ne_zero (inv_ne_zero hx) hE
    rw [inv_mul_eq_iff_eq_mul₀ hx', mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  · simp [hik]

/-- When `r k = 1` and endpoint coefficients at `k` equal `1`, `generalizedTupleMutation` agrees
with `clusterTupleMutation`. -/
theorem generalizedTupleMutation_eq_clusterTupleMutation {r : K → ℕ}
    {z : (k : K) → Fin (r k + 1) → F} (x : K → F) (B : Matrix K K ℤ) {k : K}
    (hr : r k = 1) (hz0 : z k 0 = 1) (hz1 : z k ⟨r k, Nat.lt_succ_self (r k)⟩ = 1) :
    generalizedTupleMutation r z x B k = clusterTupleMutation x B k := by
  ext i
  by_cases hik : i = k
  · subst hik; simp [generalizedExchangePoly_eq_clusterExchangeBinomial x B hr hz0 hz1]
  · simp [hik]

end GeneralizedTupleMutation

/-! ### 3. Bundled Generalized Cluster Seeds and Generalized Cluster Algebras -/

/-- A labeled coefficient-free *generalized cluster seed* on index type `K` with values in `F`,
consisting of a cluster tuple `x : K → F`, a square integer exchange matrix `B : Matrix K K ℤ`,
multiplicity degrees `r : K → ℕ`, and exchange coefficients `z : (k : K) → Fin (r k + 1) → F`. -/
@[ext]
structure GeneralizedClusterSeed (K F : Type*) where
  /-- The tuple of cluster variables indexed by `K`. -/
  x : K → F
  /-- The square integer exchange matrix indexed by `K`. -/
  B : Matrix K K ℤ
  /-- The multiplicity degree $r_k \in \mathbb{N}$ of the exchange polynomial at each index `k`. -/
  r : K → ℕ
  /-- The exchange polynomial coefficients $z_{k, s} \in F$ for $0 \le s \le r_k$. -/
  z : (k : K) → Fin (r k + 1) → F

namespace GeneralizedClusterSeed

variable {K F F' : Type*}

/-- Forget multiplicity degrees and exchange coefficients to obtain a `TauCeti.ClusterSeed`. -/
def toClusterSeed (s : GeneralizedClusterSeed K F) : ClusterSeed K F where
  x := s.x
  B := s.B

theorem toClusterSeed_def (s : GeneralizedClusterSeed K F) : s.toClusterSeed = ⟨s.x, s.B⟩ := rfl

@[simp, grind =]
theorem toClusterSeed_x (s : GeneralizedClusterSeed K F) : s.toClusterSeed.x = s.x := rfl

@[simp, grind =]
theorem toClusterSeed_B (s : GeneralizedClusterSeed K F) : s.toClusterSeed.B = s.B := rfl

/-- Push a `GeneralizedClusterSeed` forward along a ring homomorphism `φ : F →+* F'`. -/
def map [Field F] [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) :
    GeneralizedClusterSeed K F' where
  x := φ ∘ s.x
  B := s.B
  r := s.r
  z := fun k ↦ φ ∘ s.z k

theorem map_def [Field F] [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) :
    s.map φ = ⟨φ ∘ s.x, s.B, s.r, fun k ↦ φ ∘ s.z k⟩ := rfl

@[simp, grind =]
theorem map_x [Field F] [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) :
    (s.map φ).x = φ ∘ s.x := rfl

@[simp, grind =]
theorem map_B [Field F] [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) :
    (s.map φ).B = s.B := rfl

@[simp, grind =]
theorem map_r [Field F] [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) :
    (s.map φ).r = s.r := rfl

@[simp, grind =]
theorem map_z [Field F] [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) (k : K) :
    (s.map φ).z k = φ ∘ s.z k := rfl

section Mutate

variable [Fintype K] [DecidableEq K] [Field F]

/-- Mutate a generalized cluster seed `s = (x, B, r, z)` in direction `k : K`, updating `x` and `B`
while keeping `r` and `z` fixed. -/
def mutate (s : GeneralizedClusterSeed K F) (k : K) : GeneralizedClusterSeed K F where
  x := generalizedTupleMutation s.r s.z s.x s.B k
  B := generalizedMatrixMutation s.r s.B k
  r := s.r
  z := s.z

theorem mutate_def (s : GeneralizedClusterSeed K F) (k : K) :
    s.mutate k = ⟨generalizedTupleMutation s.r s.z s.x s.B k,
      generalizedMatrixMutation s.r s.B k, s.r, s.z⟩ := rfl

@[simp, grind =]
theorem mutate_x (s : GeneralizedClusterSeed K F) (k : K) :
    (s.mutate k).x = generalizedTupleMutation s.r s.z s.x s.B k := rfl

@[simp, grind =]
theorem mutate_B (s : GeneralizedClusterSeed K F) (k : K) :
    (s.mutate k).B = generalizedMatrixMutation s.r s.B k := rfl

@[simp, grind =]
theorem mutate_r (s : GeneralizedClusterSeed K F) (k : K) : (s.mutate k).r = s.r := rfl

@[simp, grind =]
theorem mutate_z (s : GeneralizedClusterSeed K F) (k : K) : (s.mutate k).z = s.z := rfl

theorem mutate_x_same (s : GeneralizedClusterSeed K F) (k : K) :
    (s.mutate k).x k = (s.x k)⁻¹ * generalizedExchangePoly s.r s.z s.x s.B k := by
  simp [mutate_x]

theorem mutate_x_of_ne (s : GeneralizedClusterSeed K F) {k i : K} (h : i ≠ k) :
    (s.mutate k).x i = s.x i := by
  simp [mutate_x, h]

/-- Involutivity of generalized cluster seed mutation under `s.B k k = 0`, `s.x k ≠ 0`,
`generalizedExchangePoly s.r s.z s.x s.B k ≠ 0`, and `IsReciprocalCoeffs (s.z k)`. -/
theorem mutate_mutate {s : GeneralizedClusterSeed K F} {k : K} (hB : s.B k k = 0) (hx : s.x k ≠ 0)
    (hE : generalizedExchangePoly s.r s.z s.x s.B k ≠ 0) (hz : IsReciprocalCoeffs (s.z k)) :
    (s.mutate k).mutate k = s :=
  GeneralizedClusterSeed.ext (generalizedTupleMutation_generalizedTupleMutation s.r hB hx hE hz)
    (generalizedMatrixMutation_generalizedMatrixMutation s.r s.B k) rfl (heq_of_eq rfl)

/-- Iterated left-to-right generalized seed mutation along a finite word `w : List K`. -/
def mutateWord (s : GeneralizedClusterSeed K F) (w : List K) : GeneralizedClusterSeed K F :=
  w.foldl GeneralizedClusterSeed.mutate s

theorem mutateWord_def (s : GeneralizedClusterSeed K F) (w : List K) :
    s.mutateWord w = w.foldl GeneralizedClusterSeed.mutate s := rfl

@[simp, grind =]
theorem mutateWord_nil (s : GeneralizedClusterSeed K F) : s.mutateWord [] = s := rfl

@[simp, grind =]
theorem mutateWord_cons (s : GeneralizedClusterSeed K F) (k : K) (w : List K) :
    s.mutateWord (k :: w) = (s.mutate k).mutateWord w := rfl

@[simp, grind =]
theorem mutateWord_singleton (s : GeneralizedClusterSeed K F) (k : K) :
    s.mutateWord [k] = s.mutate k := rfl

@[simp, grind =]
theorem mutateWord_append (s : GeneralizedClusterSeed K F) (w₁ w₂ : List K) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ := List.foldl_append

theorem mutateWord_concat (s : GeneralizedClusterSeed K F) (w : List K) (k : K) :
    s.mutateWord (w ++ [k]) = (s.mutateWord w).mutate k := by
  rw [mutateWord_append, mutateWord_singleton]

@[simp, grind =]
theorem mutateWord_r (s : GeneralizedClusterSeed K F) (w : List K) :
    (s.mutateWord w).r = s.r := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => simpa [mutateWord_cons] using ih (s.mutate k)

/-- Field homomorphisms commute strictly with `GeneralizedClusterSeed.mutate`. -/
theorem map_mutate [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) (k : K) :
    (s.mutate k).map φ = (s.map φ).mutate k :=
  GeneralizedClusterSeed.ext (map_generalizedTupleMutation φ s.r s.z s.x s.B k) rfl rfl
    (heq_of_eq rfl)

/-- Field homomorphisms commute strictly with `GeneralizedClusterSeed.mutateWord`. -/
theorem map_mutateWord [Field F'] (φ : F →+* F') (s : GeneralizedClusterSeed K F) (w : List K) :
    (s.mutateWord w).map φ = (s.map φ).mutateWord w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => simp only [mutateWord_cons, ih, map_mutate]

/-- When `s.r k = 1` and endpoint coefficients at `k` equal `1`, `toClusterSeed` commutes with
single-step mutation in direction `k`. -/
theorem toClusterSeed_mutate (s : GeneralizedClusterSeed K F) {k : K}
    (hr : s.r k = 1) (hz0 : s.z k 0 = 1) (hz1 : s.z k ⟨s.r k, Nat.lt_succ_self (s.r k)⟩ = 1) :
    (s.mutate k).toClusterSeed = s.toClusterSeed.mutate k :=
  ClusterSeed.ext
    (generalizedTupleMutation_eq_clusterTupleMutation s.x s.B hr hz0 hz1)
    (generalizedMatrixMutation_one s.B hr)

/-- When every multiplicity degree equals `1` and all endpoint coefficients equal `1`,
`toClusterSeed` commutes with word mutation along every `w : List K`. -/
theorem toClusterSeed_mutateWord (s : GeneralizedClusterSeed K F)
    (hr : ∀ k, s.r k = 1) (hz0 : ∀ k, s.z k 0 = 1)
    (hz1 : ∀ k, s.z k ⟨s.r k, Nat.lt_succ_self (s.r k)⟩ = 1) (w : List K) :
    (s.mutateWord w).toClusterSeed = s.toClusterSeed.mutateWord w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    simp only [mutateWord_cons, ClusterSeed.mutateWord_cons]
    rw [ih (s.mutate k) hr hz0 hz1, s.toClusterSeed_mutate (hr k) (hz0 k) (hz1 k)]

/-- All generalized cluster variables `(s₀.mutateWord w).x i` reachable from `s₀`. -/
def clusterVariables (s₀ : GeneralizedClusterSeed K F) : Set F :=
  { y | ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = y }

theorem clusterVariables_def (s₀ : GeneralizedClusterSeed K F) :
    s₀.clusterVariables = { y | ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = y } := rfl

@[simp, grind =]
theorem mem_clusterVariables {s₀ : GeneralizedClusterSeed K F} {y : F} :
    y ∈ s₀.clusterVariables ↔ ∃ (w : List K) (i : K), (s₀.mutateWord w).x i = y := Iff.rfl

/-- The generalized cluster $R$-algebra generated in `F` by `s₀.clusterVariables`. -/
def clusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : GeneralizedClusterSeed K F) : Subalgebra R F :=
  Algebra.adjoin R s₀.clusterVariables

theorem clusterAlgebra_def (R : Type*) [CommSemiring R] [Algebra R F]
    (s₀ : GeneralizedClusterSeed K F) :
    s₀.clusterAlgebra R = Algebra.adjoin R s₀.clusterVariables := rfl

/-- A field homomorphism `φ : F →+* F'` maps `s₀.clusterVariables` onto
`(s₀.map φ).clusterVariables`. -/
theorem map_clusterVariables [Field F'] (φ : F →+* F') (s₀ : GeneralizedClusterSeed K F) :
    φ '' s₀.clusterVariables = (s₀.map φ).clusterVariables := by
  ext y
  constructor
  · rintro ⟨x, ⟨w, i, rfl⟩, rfl⟩
    exact ⟨w, i, by rw [← map_mutateWord]; rfl⟩
  · rintro ⟨w, i, rfl⟩
    exact ⟨(s₀.mutateWord w).x i, ⟨w, i, rfl⟩, by rw [← map_mutateWord]; rfl⟩

/-- An $R$-algebra homomorphism `φ : F →ₐ[R] F'` maps `s₀.clusterAlgebra R` onto
`(s₀.map φ.toRingHom).clusterAlgebra R`. -/
theorem map_clusterAlgebra {R : Type*} [CommSemiring R] [Algebra R F] [Field F'] [Algebra R F']
    (φ : F →ₐ[R] F') (s₀ : GeneralizedClusterSeed K F) :
    (s₀.clusterAlgebra R).map φ = (s₀.map φ.toRingHom).clusterAlgebra R := by
  rw [clusterAlgebra_def, clusterAlgebra_def, AlgHom.map_adjoin]
  exact congrArg (Algebra.adjoin R) (map_clusterVariables φ.toRingHom s₀)

/-- Any ring homomorphism `φ : F →+* F'` maps the integral generalized cluster algebra
`s₀.clusterAlgebra ℤ` onto `(s₀.map φ).clusterAlgebra ℤ`. -/
theorem map_clusterAlgebra_int [Field F'] (φ : F →+* F') (s₀ : GeneralizedClusterSeed K F) :
    (s₀.clusterAlgebra ℤ).map φ.toIntAlgHom = (s₀.map φ).clusterAlgebra ℤ := by
  have hφ : φ.toIntAlgHom.toRingHom = φ := RingHom.ext fun _ ↦ rfl
  rw [map_clusterAlgebra φ.toIntAlgHom s₀, hφ]

end Mutate

end GeneralizedClusterSeed

/-! ### 4. Rank-Two $C_2$ and Non-Reciprocal Witnesses over `ℚ` -/

section Witnesses

/-- Skew-symmetric rank-two matrix
$\bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$ underlying the type-$C_2$
generalized cluster seed. -/
def c2GeneralizedMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

theorem c2GeneralizedMatrix_def :
    c2GeneralizedMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem c2GeneralizedMatrix_apply (i j : Fin 2) :
    c2GeneralizedMatrix i j =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := rfl

/-- `c2GeneralizedMatrix` is skew-symmetrized by `fun _ ↦ 1`. -/
theorem isSkewSymmetrizer_c2GeneralizedMatrix :
    c2GeneralizedMatrix.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := zero_lt_one
  mul_apply i j := by fin_cases i <;> fin_cases j <;> decide

/-- Multiplicity degrees `r = ![2, 1]` for the rank-two type-$C_2$ generalized cluster seed. -/
def c2Multiplicity : Fin 2 → ℕ := ![2, 1]

theorem c2Multiplicity_def : c2Multiplicity = ![2, 1] := rfl

@[simp, grind =] theorem c2Multiplicity_zero : c2Multiplicity 0 = 2 := rfl

@[simp, grind =] theorem c2Multiplicity_one : c2Multiplicity 1 = 1 := rfl

/-- The Cartan counterpart of the right companion of `c2GeneralizedMatrix` with `c2Multiplicity`
realizes `(DynkinType.C 2).cartanMatrix` upon transposition and `Fin.rev` relabeling. -/
theorem cartanCounterpart_rightCompanion_c2GeneralizedMatrix :
    (cartanCounterpart (rightCompanion c2Multiplicity c2GeneralizedMatrix))ᵀ.submatrix
      Fin.rev Fin.rev = (DynkinType.C 2).cartanMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DynkinType.cartanMatrix_C, CartanMatrix.C, c2Multiplicity_def,
      c2GeneralizedMatrix_apply]

/-- Reciprocal coefficient tuple `![1, 1, 1]` on `Fin 3` over `ℚ` (for $r_0 = 2$). -/
def c2CoeffZero : Fin 3 → ℚ := ![1, 1, 1]

/-- Reciprocal coefficient tuple `![1, 1]` on `Fin 2` over `ℚ` (for $r_1 = 1$). -/
def c2CoeffOne : Fin 2 → ℚ := ![1, 1]

/-- Concrete rank-two type-$C_2$ generalized cluster seed over `ℚ` with coordinates `(2, 3)`,
`B = c2GeneralizedMatrix`, `r = ![2, 1]`, `z 0 = ![1, 1, 1]`, and `z 1 = ![1, 1]`. -/
def c2GeneralizedSeed : GeneralizedClusterSeed (Fin 2) ℚ where
  x := ![2, 3]
  B := c2GeneralizedMatrix
  r := c2Multiplicity
  z := fun k ↦ match k with
    | ⟨0, _⟩ => c2CoeffZero
    | ⟨1, _⟩ => c2CoeffOne

theorem c2GeneralizedSeed_def :
    c2GeneralizedSeed = ⟨![2, 3], c2GeneralizedMatrix, c2Multiplicity, fun k ↦ match k with
      | ⟨0, _⟩ => c2CoeffZero
      | ⟨1, _⟩ => c2CoeffOne⟩ := rfl

/-- Every coefficient tuple `c2GeneralizedSeed.z k` satisfies `IsReciprocalCoeffs`. -/
theorem isReciprocalCoeffs_c2GeneralizedSeed (k : Fin 2) :
    IsReciprocalCoeffs (c2GeneralizedSeed.z k) := by
  fin_cases k <;> exact ⟨rfl, rfl, fun s ↦ by fin_cases s <;> rfl⟩

/-- Positive non-vacuity witness for `IsReciprocalCoeffs` on `ℚ`. -/
theorem exists_isReciprocalCoeffs_rat : ∃ z : Fin 3 → ℚ, IsReciprocalCoeffs z :=
  ⟨c2CoeffZero, isReciprocalCoeffs_c2GeneralizedSeed 0⟩

/-- Positive witness: `c2GeneralizedSeed` is involutive under mutation in every direction. -/
theorem mutate_mutate_c2GeneralizedSeed (k : Fin 2) :
    (c2GeneralizedSeed.mutate k).mutate k = c2GeneralizedSeed := by
  refine c2GeneralizedSeed.mutate_mutate (isSkewSymmetrizer_c2GeneralizedMatrix.apply_self k)
    (by fin_cases k <;> norm_num [c2GeneralizedSeed_def]) ?_
    (isReciprocalCoeffs_c2GeneralizedSeed k)
  fin_cases k
  · rw [generalizedExchangePoly_def]
    change (∑ s : Fin 3, c2CoeffZero s *
      clusterNegMonomial c2GeneralizedSeed.x c2GeneralizedSeed.B 0 ^ (2 - s.1) *
      clusterPosMonomial c2GeneralizedSeed.x c2GeneralizedSeed.B 0 ^ s.1) ≠ 0
    rw [Fin.sum_univ_three]
    simp only [c2GeneralizedSeed_def, c2CoeffZero, clusterNegMonomial_def,
      clusterPosMonomial_def, Fin.prod_univ_two, c2GeneralizedMatrix_apply]
    norm_num
  · rw [generalizedExchangePoly_def]
    change (∑ s : Fin 2, c2CoeffOne s *
      clusterNegMonomial c2GeneralizedSeed.x c2GeneralizedSeed.B 1 ^ (1 - s.1) *
      clusterPosMonomial c2GeneralizedSeed.x c2GeneralizedSeed.B 1 ^ s.1) ≠ 0
    rw [Fin.sum_univ_two]
    simp only [c2GeneralizedSeed_def, c2CoeffOne, clusterNegMonomial_def,
      clusterPosMonomial_def, Fin.prod_univ_two, c2GeneralizedMatrix_apply]
    norm_num

/-- Non-reciprocal coefficient tuple `![1, 2, 3]` on `Fin 3` over `ℚ`. -/
def nonReciprocalTriple : Fin 3 → ℚ := ![1, 2, 3]

/-- Negative witness: `![1, 2, 3]` fails `IsReciprocalCoeffs`. -/
theorem not_isReciprocalCoeffs_nonReciprocalTriple :
    ¬ IsReciprocalCoeffs nonReciprocalTriple := by
  intro h
  have h2 : nonReciprocalTriple ⟨2, Nat.lt_succ_self 2⟩ = 1 := h.2.1
  change (3 : ℚ) = 1 at h2
  norm_num at h2

/-- Negative witness: on `Fin 3` over `ℚ`, there exists a tuple failing `IsReciprocalCoeffs`. -/
theorem exists_not_isReciprocalCoeffs_rat : ∃ z : Fin 3 → ℚ, ¬ IsReciprocalCoeffs z :=
  ⟨nonReciprocalTriple, not_isReciprocalCoeffs_nonReciprocalTriple⟩

/-- A `Fin 2` generalized cluster seed over `ℚ` with zero-diagonal skew-symmetric matrix
`c2GeneralizedMatrix`, positive initial variables `(2, 3)`, multiplicity `r = ![2, 1]`, and
non-reciprocal coefficient tuple `z 0 = ![1, 2, 3]`. -/
def nonReciprocalGeneralizedSeed : GeneralizedClusterSeed (Fin 2) ℚ where
  x := ![2, 3]
  B := c2GeneralizedMatrix
  r := c2Multiplicity
  z := fun k ↦ match k with
    | ⟨0, _⟩ => nonReciprocalTriple
    | ⟨1, _⟩ => c2CoeffOne

theorem nonReciprocalGeneralizedSeed_def :
    nonReciprocalGeneralizedSeed =
      ⟨![2, 3], c2GeneralizedMatrix, c2Multiplicity, fun k ↦ match k with
        | ⟨0, _⟩ => nonReciprocalTriple
        | ⟨1, _⟩ => c2CoeffOne⟩ := rfl

/-- At `nonReciprocalGeneralizedSeed`, the first mutation in direction `0` sends `x 0 = 2` to
`17` (since $M_- = 1$, $M_+ = 3$, and $1 \cdot 1^2 + 2 \cdot 1 \cdot 3 + 3 \cdot 3^2 = 34$). -/
theorem mutate_nonReciprocalGeneralizedSeed_x_zero :
    (nonReciprocalGeneralizedSeed.mutate 0).x 0 = 17 := by
  rw [GeneralizedClusterSeed.mutate_x_same, generalizedExchangePoly_def]
  change (2 : ℚ)⁻¹ * ∑ s : Fin 3, nonReciprocalTriple s *
    clusterNegMonomial nonReciprocalGeneralizedSeed.x nonReciprocalGeneralizedSeed.B 0 ^ (2 - s.1) *
    clusterPosMonomial nonReciprocalGeneralizedSeed.x nonReciprocalGeneralizedSeed.B 0 ^ s.1 = 17
  rw [Fin.sum_univ_three]
  simp only [nonReciprocalGeneralizedSeed_def, nonReciprocalTriple, clusterNegMonomial_def,
    clusterPosMonomial_def, Fin.prod_univ_two, c2GeneralizedMatrix_apply]
  norm_num

/-- At `nonReciprocalGeneralizedSeed`, mutating twice in direction `0` sends `x 0 = 2` to
`18 / 17 ≠ 2`. -/
theorem mutate_mutate_nonReciprocalGeneralizedSeed_x_zero :
    ((nonReciprocalGeneralizedSeed.mutate 0).mutate 0).x 0 = 18 / 17 := by
  have hB00 : (nonReciprocalGeneralizedSeed.mutate 0).B 0 0 = 0 := by
    simp [nonReciprocalGeneralizedSeed_def]
  have hB10 : (nonReciprocalGeneralizedSeed.mutate 0).B 1 0 = -1 := by
    simp [nonReciprocalGeneralizedSeed_def]
  have hx1 : (nonReciprocalGeneralizedSeed.mutate 0).x 1 = 3 := by
    rw [GeneralizedClusterSeed.mutate_x_of_ne _ (by decide)]; rfl
  rw [GeneralizedClusterSeed.mutate_x_same, mutate_nonReciprocalGeneralizedSeed_x_zero,
    generalizedExchangePoly_def]
  change (17 : ℚ)⁻¹ *
    ∑ s : Fin 3, nonReciprocalTriple s *
      clusterNegMonomial (nonReciprocalGeneralizedSeed.mutate 0).x
        (nonReciprocalGeneralizedSeed.mutate 0).B 0 ^ (2 - s.1) *
      clusterPosMonomial (nonReciprocalGeneralizedSeed.mutate 0).x
        (nonReciprocalGeneralizedSeed.mutate 0).B 0 ^ s.1 = 18 / 17
  rw [Fin.sum_univ_three]
  simp only [nonReciprocalTriple, clusterNegMonomial_def, clusterPosMonomial_def,
    Fin.prod_univ_two, hB00, hB10, hx1]
  norm_num

/-- Sharpness of reciprocity: `nonReciprocalGeneralizedSeed` satisfies `B 0 0 = 0`, `x 0 ≠ 0`,
and `generalizedExchangePoly ≠ 0`, yet mutating twice in direction `0` fails to equal itself. -/
theorem mutate_mutate_nonReciprocalGeneralizedSeed_ne_self :
    (nonReciprocalGeneralizedSeed.mutate 0).mutate 0 ≠ nonReciprocalGeneralizedSeed := by
  intro h
  have hx0 : ((nonReciprocalGeneralizedSeed.mutate 0).mutate 0).x 0 =
      nonReciprocalGeneralizedSeed.x 0 :=
    congr_fun (congr_arg GeneralizedClusterSeed.x h) 0
  rw [mutate_mutate_nonReciprocalGeneralizedSeed_x_zero] at hx0
  change (18 / 17 : ℚ) = 2 at hx0
  norm_num at hx0

/-- Sharpness witness for `GeneralizedClusterSeed.mutate_mutate`: on `Fin 2` over `ℚ`, there
exists a generalized cluster seed with `s.B k k = 0`, `s.x k ≠ 0`,
`generalizedExchangePoly s.r s.z s.x s.B k ≠ 0`, `¬ IsReciprocalCoeffs (s.z k)`, and
`(s.mutate k).mutate k ≠ s`. -/
theorem exists_generalizedClusterSeed_mutate_mutate_ne_self :
    ∃ (s : GeneralizedClusterSeed (Fin 2) ℚ) (k : Fin 2),
      s.B k k = 0 ∧ s.x k ≠ 0 ∧ generalizedExchangePoly s.r s.z s.x s.B k ≠ 0 ∧
      ¬ IsReciprocalCoeffs (s.z k) ∧ (s.mutate k).mutate k ≠ s := by
  refine ⟨nonReciprocalGeneralizedSeed, 0, by decide,
    by norm_num [nonReciprocalGeneralizedSeed_def], ?_,
    not_isReciprocalCoeffs_nonReciprocalTriple,
    mutate_mutate_nonReciprocalGeneralizedSeed_ne_self⟩
  rw [generalizedExchangePoly_def]
  change (∑ s : Fin 3, nonReciprocalTriple s *
    clusterNegMonomial nonReciprocalGeneralizedSeed.x nonReciprocalGeneralizedSeed.B 0 ^ (2 - s.1) *
    clusterPosMonomial nonReciprocalGeneralizedSeed.x nonReciprocalGeneralizedSeed.B 0 ^ s.1) ≠ 0
  rw [Fin.sum_univ_three]
  simp only [nonReciprocalGeneralizedSeed_def, nonReciprocalTriple, clusterNegMonomial_def,
    clusterPosMonomial_def, Fin.prod_univ_two, c2GeneralizedMatrix_apply]
  norm_num

end Witnesses

end TauCeti
