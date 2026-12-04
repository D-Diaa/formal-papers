module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# Ring-Diagonalizable Matrices, Noncommutative Sylvester Equations, and Companion Matrices

This module develops matrix diagonalizability over arbitrary associative rings
(`Matrix.IsRingDiagonalizable`), solves the Sylvester matrix equation over noncommutative rings and
algebras (`Matrix.existsUnique_mul_sub_mul_eq_of_aeval_eq_zero_of_isUnit`), establishes block
diagonalization of upper and lower block-triangular matrices under coprime polynomial annihilators
(including `Fin 1` scalar blocks with arbitrary non-central entries `a : D`), introduces the
ring-general subdiagonal companion matrix `Matrix.subdiagCompanion`, and verifies concrete positive
and negative witnesses under standard Lean axioms:

1. **Ring-diagonalizability (`Matrix.IsRingDiagonalizable`)**: definition over `[Ring R]`,
   similarity invariance, equivalence with `Matrix.IsDiagonalizable` over commutative rings,
   closure under negation, natural powers, index bijections, ring homomorphisms, `fromBlocks`,
   `blockDiagonal'`, `blockDiagonal`, and `sigmaBlockDiag`.
2. **Noncommutative Sylvester equation and block-triangular diagonalization**: unique solvability of
   `A * X - X * B = C` via commuting left/right multiplication operators in `Module.End K _` and
   polynomial divided-difference telescoping, together with similarity of `fromBlocks B α 0 C` and
   `fromBlocks B 0 α C` to `fromBlocks B 0 0 C`, plus `Fin 1` scalar specializations both for
   central scalars `algebraMap K D μ` and for arbitrary ring elements `a : D`.
3. **Subdiagonal companion matrices (`Matrix.subdiagCompanion`)**: definition over `[Ring R]`,
   columnwise shift and final-column evaluation formulas, equivalence with `Matrix.companion`, and
   standard-basis `mulVec` action.
4. **Concrete witnesses and sharpness checks**: ring-diagonalizability of the `2 × 2` swap
   involution over the noncommutative division ring `ℍ[ℚ]`, non-diagonalizability of the nonzero
   nilpotent matrix `E₀₁` over `ℍ[ℚ]`, and non-diagonalizability of the `2 × 2` swap involution
   over `ZMod 2`.

## Main declarations

* `Matrix.IsRingDiagonalizable`, `Matrix.isRingDiagonalizable_def`,
  `Matrix.isRingDiagonalizable_iff`, `Matrix.isRingDiagonalizable_iff_exists_isSimilar_diagonal`,
  `Matrix.isRingDiagonalizable_iff_isDiagonalizable`, `Matrix.isRingDiagonalizable_diagonal`,
  `Matrix.IsRingDiagonalizable.of_isSimilar`, `Matrix.IsRingDiagonalizable.reindex`,
  `Matrix.IsRingDiagonalizable.map`, `Matrix.IsRingDiagonalizable.fromBlocks_zero`,
  `Matrix.IsRingDiagonalizable.blockDiagonal'`, `Matrix.IsRingDiagonalizable.sigmaBlockDiag`.
* `Matrix.existsUnique_mul_sub_mul_eq_of_aeval_eq_zero_of_isUnit`,
  `Matrix.existsUnique_mul_sub_mul_eq_of_isUnit_of_aeval_eq_zero`,
  `Matrix.isSimilar_fromBlocks_zero_of_aeval_eq_zero_of_isUnit`,
  `Matrix.isSimilar_fromBlocks_zero_lower_of_aeval_eq_zero_of_isUnit`,
  `Matrix.aeval_scalar_finOne_eq_eval₂`, `Matrix.aeval_scalar_finOne_eq_eval`,
  `Matrix.isSimilar_fromBlocks_zero_scalar_finOne_of_aeval_eq_zero_eval₂`,
  `Matrix.isSimilar_fromBlocks_scalar_finOne_zero_of_aeval_eq_zero_eval₂`,
  `Matrix.isSimilar_fromBlocks_zero_scalar_finOne_lower_of_aeval_eq_zero_eval₂`,
  `Matrix.isSimilar_fromBlocks_scalar_finOne_zero_lower_of_aeval_eq_zero_eval₂`,
  `Matrix.isSimilar_fromBlocks_scalar_finOne_zero_of_isUnit`,
  `Matrix.isSimilar_fromBlocks_scalar_finOne_zero_of_aeval_eq_zero`.
* `Matrix.subdiagCompanion`, `Matrix.subdiagCompanion_def`, `Matrix.subdiagCompanion_apply`,
  `Matrix.subdiagCompanion_castSucc_apply`, `Matrix.subdiagCompanion_last_apply`,
  `Matrix.subdiagCompanion_eq_companion`, `Matrix.subdiagCompanion_mulVec_single_castSucc`,
  `Matrix.subdiagCompanion_mulVec_single_last`.
* `Matrix.isRingDiagonalizable_swap_fin2_quaternion`,
  `Matrix.not_isRingDiagonalizable_single_zero_one_quaternion`,
  `Matrix.not_isRingDiagonalizable_swap_fin2_zmod2`.
-/

public section


open PaperLib PaperLib.Matrix
open scoped Matrix Polynomial Quaternion

namespace Matrix

/-! ### 1. Ring-diagonalizability and ring-general closure API -/

section RingDiagonalizable

variable {m n R S : Type*} [Fintype m] [DecidableEq m]

section Ring

variable [Ring R] [Ring S]

/-- A square matrix `A : Matrix m m R` over a ring `R` is **ring-diagonalizable** if there exist
`P : Matrix.GeneralLinearGroup m R` and `d : m → R` such that `P⁻¹ * A * P = Matrix.diagonal d`. -/
def IsRingDiagonalizable (A : Matrix m m R) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup m R) (d : m → R),
    ((P⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) * A *
      (P : Matrix.GeneralLinearGroup m R) = Matrix.diagonal d

/-- Definitional expansion of `Matrix.IsRingDiagonalizable`. -/
theorem isRingDiagonalizable_def (A : Matrix m m R) :
    A.IsRingDiagonalizable ↔
      ∃ (P : Matrix.GeneralLinearGroup m R) (d : m → R),
        ((P⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) * A *
          (P : Matrix.GeneralLinearGroup m R) = Matrix.diagonal d :=
  Iff.rfl

/-- Characterization of `Matrix.IsRingDiagonalizable`. -/
@[grind =]
theorem isRingDiagonalizable_iff {A : Matrix m m R} :
    A.IsRingDiagonalizable ↔
      ∃ (P : Matrix.GeneralLinearGroup m R) (d : m → R),
        ((P⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) * A *
          (P : Matrix.GeneralLinearGroup m R) = Matrix.diagonal d :=
  Iff.rfl

/-- `A` is ring-diagonalizable if and only if `A` is similar (`Matrix.IsSimilar`) to a diagonal
matrix `Matrix.diagonal d`. -/
theorem isRingDiagonalizable_iff_exists_isSimilar_diagonal {A : Matrix m m R} :
    A.IsRingDiagonalizable ↔ ∃ d : m → R, IsSimilar A (Matrix.diagonal d) := by
  constructor
  · rintro ⟨P, d, hP⟩
    exact ⟨d, P⁻¹, hP⟩
  · rintro ⟨d, P, hP⟩
    exact ⟨P⁻¹, d, by simpa [inv_inv] using hP⟩

/-- Every diagonal matrix `Matrix.diagonal d` is ring-diagonalizable. -/
@[simp]
theorem isRingDiagonalizable_diagonal (d : m → R) :
    (Matrix.diagonal d).IsRingDiagonalizable :=
  ⟨1, d, by simp⟩

/-- Every matrix satisfying `Matrix.IsDiag` is ring-diagonalizable. -/
theorem IsDiag.isRingDiagonalizable {A : Matrix m m R} (hA : A.IsDiag) :
    A.IsRingDiagonalizable := by
  rw [← hA.diagonal_diag]
  exact isRingDiagonalizable_diagonal _

/-- The zero matrix is ring-diagonalizable over any ring. -/
@[simp]
theorem isRingDiagonalizable_zero : (0 : Matrix m m R).IsRingDiagonalizable := by
  rw [← Matrix.diagonal_zero]
  exact isRingDiagonalizable_diagonal 0

/-- The identity matrix is ring-diagonalizable over any ring. -/
@[simp]
theorem isRingDiagonalizable_one : (1 : Matrix m m R).IsRingDiagonalizable := by
  rw [← Matrix.diagonal_one]
  exact isRingDiagonalizable_diagonal 1

/-- Every scalar matrix `Matrix.scalar m r` is ring-diagonalizable over any ring. -/
theorem isRingDiagonalizable_scalar (r : R) : (Matrix.scalar m r).IsRingDiagonalizable := by
  rw [Matrix.scalar_apply]
  exact isRingDiagonalizable_diagonal _

/-- Similarity preserves ring-diagonalizability. -/
theorem IsRingDiagonalizable.of_isSimilar {A B : Matrix m m R} (hAB : IsSimilar A B)
    (hA : A.IsRingDiagonalizable) : B.IsRingDiagonalizable := by
  obtain ⟨d, hd⟩ := isRingDiagonalizable_iff_exists_isSimilar_diagonal.mp hA
  exact isRingDiagonalizable_iff_exists_isSimilar_diagonal.mpr ⟨d, hAB.symm.trans hd⟩

/-- Similarity invariance of `Matrix.IsRingDiagonalizable`. -/
theorem isRingDiagonalizable_of_isSimilar_iff {A B : Matrix m m R} (hAB : IsSimilar A B) :
    A.IsRingDiagonalizable ↔ B.IsRingDiagonalizable :=
  ⟨IsRingDiagonalizable.of_isSimilar hAB, IsRingDiagonalizable.of_isSimilar hAB.symm⟩

/-- Conjugating by `G : GL m R` as `G⁻¹ * A * G` preserves ring-diagonalizability. -/
theorem IsRingDiagonalizable.conj {A : Matrix m m R} (hA : A.IsRingDiagonalizable)
    (G : Matrix.GeneralLinearGroup m R) :
    (((G⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) * A *
      (G : Matrix.GeneralLinearGroup m R)).IsRingDiagonalizable :=
  hA.of_isSimilar ⟨G⁻¹, rfl⟩

/-- Negation preserves ring-diagonalizability. -/
theorem IsRingDiagonalizable.neg {A : Matrix m m R} (hA : A.IsRingDiagonalizable) :
    (-A).IsRingDiagonalizable := by
  obtain ⟨P, d, hP⟩ := hA
  refine ⟨P, -d, ?_⟩
  rw [Matrix.mul_neg, Matrix.neg_mul, hP]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Negation invariance of `Matrix.IsRingDiagonalizable`. -/
@[simp]
theorem isRingDiagonalizable_neg_iff {A : Matrix m m R} :
    (-A).IsRingDiagonalizable ↔ A.IsRingDiagonalizable :=
  ⟨fun h ↦ by simpa using h.neg, IsRingDiagonalizable.neg⟩

/-- Natural powers preserve ring-diagonalizability over any ring. -/
theorem IsRingDiagonalizable.pow {A : Matrix m m R} (hA : A.IsRingDiagonalizable) (k : ℕ) :
    (A ^ k).IsRingDiagonalizable := by
  obtain ⟨d, hd⟩ := isRingDiagonalizable_iff_exists_isSimilar_diagonal.mp hA
  refine isRingDiagonalizable_iff_exists_isSimilar_diagonal.mpr ⟨d ^ k, ?_⟩
  rw [← Matrix.diagonal_pow]
  exact hd.pow k

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` preserves
ring-diagonalizability. -/
theorem IsRingDiagonalizable.reindex [Fintype n] [DecidableEq n] (e : m ≃ n)
    {A : Matrix m m R} (hA : A.IsRingDiagonalizable) :
    (Matrix.reindex e e A).IsRingDiagonalizable := by
  obtain ⟨P, d, hP⟩ := hA
  refine ⟨Equiv.reindexGL e R P, d ∘ e.symm, ?_⟩
  have hre1 : (((Equiv.reindexGL e R P)⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
      Matrix.reindex e e ((P⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) := by
    rw [← map_inv, Equiv.coe_reindexGL]
    rfl
  have hre2 : ((Equiv.reindexGL e R P : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
      Matrix.reindex e e (P : Matrix.GeneralLinearGroup m R) := by
    rw [Equiv.coe_reindexGL]
    rfl
  rw [hre1, hre2]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv ((P⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) A
      e.symm e.symm e.symm,
    Matrix.submatrix_mul_equiv (((P⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) * A)
      (P : Matrix.GeneralLinearGroup m R) e.symm e.symm e.symm, hP]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Function.comp_apply]
  split_ifs with h1 h2 h2
  · simp [h1]
  · exact False.elim (h2 (e.symm.injective h1))
  · exact False.elim (h1 (congrArg e.symm h2))
  · rfl

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` preserves ring-diagonalizability
in both directions. -/
theorem isRingDiagonalizable_reindex_iff [Fintype n] [DecidableEq n] (e : m ≃ n)
    {A : Matrix m m R} :
    (Matrix.reindex e e A).IsRingDiagonalizable ↔ A.IsRingDiagonalizable :=
  ⟨fun h ↦ by simpa using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Ring homomorphisms `f : R →+* S` preserve ring-diagonalizability via `Matrix.map`. -/
theorem IsRingDiagonalizable.map (f : R →+* S) {A : Matrix m m R} (hA : A.IsRingDiagonalizable) :
    (A.map f).IsRingDiagonalizable := by
  obtain ⟨P, d, hP⟩ := hA
  let Pf : Matrix.GeneralLinearGroup m S := Units.map f.mapMatrix.toMonoidHom P
  refine ⟨Pf, f ∘ d, ?_⟩
  have h1 : ((Pf⁻¹ : Matrix.GeneralLinearGroup m S) : Matrix m m S) =
      ((P⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R).map f := by
    rw [← map_inv]
    rfl
  have h2 : (Pf : Matrix m m S) = (P : Matrix.GeneralLinearGroup m R).val.map f := rfl
  rw [h1, h2, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← map_mul, ← map_mul, RingHom.mapMatrix_apply, hP, Matrix.diagonal_map (map_zero f)]
  rfl

/-- Over any ring `R`, the `2 × 2` block-diagonal matrix `Matrix.fromBlocks A 0 0 D` is
ring-diagonalizable whenever `A` and `D` are ring-diagonalizable. -/
theorem IsRingDiagonalizable.fromBlocks_zero [Fintype n] [DecidableEq n]
    {A : Matrix m m R} {D : Matrix n n R}
    (hA : A.IsRingDiagonalizable) (hD : D.IsRingDiagonalizable) :
    (Matrix.fromBlocks A 0 0 D).IsRingDiagonalizable := by
  obtain ⟨u, d₁, hu⟩ := hA
  obtain ⟨v, d₂, hv⟩ := hD
  let w : Matrix.GeneralLinearGroup (m ⊕ n) R :=
    ⟨Matrix.fromBlocks (u : Matrix m m R) 0 0 (v : Matrix n n R),
      Matrix.fromBlocks ((u⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) 0 0
        ((v⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R),
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  refine ⟨w, Sum.elim d₁ d₂, ?_⟩
  have hw : ((w⁻¹ : Matrix.GeneralLinearGroup (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) =
      Matrix.fromBlocks ((u⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R) 0 0
        ((v⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) := rfl
  have hw' : (w : Matrix (m ⊕ n) (m ⊕ n) R) =
      Matrix.fromBlocks (u : Matrix m m R) 0 0 (v : Matrix n n R) := rfl
  rw [hw, hw', Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hu, hv,
    Matrix.fromBlocks_diagonal]

/-- Over any ring `R`, the heterogeneously-sized block-diagonal matrix `Matrix.blockDiagonal' M`
is ring-diagonalizable whenever every diagonal block `M i` is ring-diagonalizable. -/
theorem IsRingDiagonalizable.blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m' : o → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    {M : ∀ i, Matrix (m' i) (m' i) R} (h : ∀ i, (M i).IsRingDiagonalizable) :
    (Matrix.blockDiagonal' M).IsRingDiagonalizable := by
  choose u d hu using h
  let U : (∀ i, Matrix (m' i) (m' i) R)ˣ :=
    ⟨fun i ↦ (u i : Matrix (m' i) (m' i) R),
      fun i ↦ (((u i)⁻¹ : Matrix.GeneralLinearGroup (m' i) R) : Matrix (m' i) (m' i) R),
      funext fun i ↦ Units.mul_inv (u i), funext fun i ↦ Units.inv_mul (u i)⟩
  let W : Matrix.GeneralLinearGroup (Σ i, m' i) R :=
    Units.map (Matrix.blockDiagonal'RingHom m' R).toMonoidHom U
  refine ⟨W, fun ik ↦ d ik.1 ik.2, ?_⟩
  have hW : (W : Matrix (Σ i, m' i) (Σ i, m' i) R) =
      Matrix.blockDiagonal' (fun i ↦ (u i : Matrix (m' i) (m' i) R)) := rfl
  have hWinv : ((W⁻¹ : Matrix.GeneralLinearGroup (Σ i, m' i) R) :
        Matrix (Σ i, m' i) (Σ i, m' i) R) =
      Matrix.blockDiagonal' (fun i ↦
        (((u i)⁻¹ : Matrix.GeneralLinearGroup (m' i) R) : Matrix (m' i) (m' i) R)) := rfl
  rw [hWinv, hW, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  simp_rw [hu, Matrix.blockDiagonal'_diagonal]

/-- Over any ring `R`, the homogeneously-sized block-diagonal matrix `Matrix.blockDiagonal M` is
ring-diagonalizable whenever every diagonal block `M i` is ring-diagonalizable. -/
theorem IsRingDiagonalizable.blockDiagonal {o : Type*} [Fintype o] [DecidableEq o]
    {M : o → Matrix m m R} (h : ∀ i, (M i).IsRingDiagonalizable) :
    (Matrix.blockDiagonal M).IsRingDiagonalizable := by
  choose u d hu using h
  let U : (o → Matrix m m R)ˣ :=
    ⟨fun i ↦ (u i : Matrix m m R),
      fun i ↦ (((u i)⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R),
      funext fun i ↦ Units.mul_inv (u i), funext fun i ↦ Units.inv_mul (u i)⟩
  let W : Matrix.GeneralLinearGroup (m × o) R :=
    Units.map (Matrix.blockDiagonalRingHom m o R).toMonoidHom U
  refine ⟨W, fun ik ↦ d ik.2 ik.1, ?_⟩
  have hW : (W : Matrix (m × o) (m × o) R) =
      Matrix.blockDiagonal (fun i ↦ (u i : Matrix m m R)) := rfl
  have hWinv : ((W⁻¹ : Matrix.GeneralLinearGroup (m × o) R) : Matrix (m × o) (m × o) R) =
      Matrix.blockDiagonal (fun i ↦
        (((u i)⁻¹ : Matrix.GeneralLinearGroup m R) : Matrix m m R)) := rfl
  rw [hWinv, hW, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  simp_rw [hu, Matrix.blockDiagonal_diagonal]

/-- Over any ring `R`, the flattened block-diagonal matrix `Matrix.sigmaBlockDiag r hsum M` is
ring-diagonalizable whenever every diagonal block `M i` is ring-diagonalizable. -/
theorem IsRingDiagonalizable.sigmaBlockDiag {p k : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = k)
    {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (h : ∀ i, (M i).IsRingDiagonalizable) :
    (sigmaBlockDiag r hsum M).IsRingDiagonalizable := by
  rw [sigmaBlockDiag_def]
  exact (IsRingDiagonalizable.blockDiagonal' h).reindex _

end Ring

section CommRing

variable [CommRing R]

/-- Over a commutative ring `R`, `Matrix.IsRingDiagonalizable` coincides with
`Matrix.IsDiagonalizable`. -/
theorem isRingDiagonalizable_iff_isDiagonalizable {A : Matrix m m R} :
    A.IsRingDiagonalizable ↔ A.IsDiagonalizable :=
  Iff.rfl

end CommRing

end RingDiagonalizable

/-! ### 2. Noncommutative Sylvester equations and block-triangular similarity -/

section NoncommutativeSylvester

section Endomorphisms

variable (K : Type*) {D l m n : Type*} [CommRing K] [Ring D] [Algebra K D]

private def mulLeftEnd [Fintype m] (A : Matrix l m D) : Matrix m n D →ₗ[K] Matrix l n D where
  toFun X := A * X
  map_add' := Matrix.mul_add A
  map_smul' c X := by
    ext i j
    simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.mul_sum,
      Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Algebra.commutes c (A i k), mul_assoc]

private def mulRightEnd [Fintype m] (B : Matrix m n D) : Matrix l m D →ₗ[K] Matrix l n D where
  toFun X := X * B
  map_add' X Y := Matrix.add_mul X Y B
  map_smul' c X := by
    ext i j
    simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.mul_sum,
      Algebra.smul_def, mul_assoc]

private lemma commute_mulLeftEnd_mulRightEnd [Fintype m] [Fintype n]
    (A : Matrix m m D) (B : Matrix n n D) :
    Commute (mulLeftEnd K (n := n) A) (mulRightEnd K (l := m) B) := by
  apply LinearMap.ext; intro X
  change A * (X * B) = (A * X) * B
  rw [Matrix.mul_assoc]

private lemma mulLeftEnd_pow [Fintype m] [DecidableEq m]
    (A : Matrix m m D) (k : ℕ) :
    mulLeftEnd K (n := n) A ^ k = mulLeftEnd K (n := n) (A ^ k) := by
  induction k with
  | zero => apply LinearMap.ext; intro X; simp [mulLeftEnd]
  | succ k ih =>
    apply LinearMap.ext; intro X
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
    change A * (A ^ k * X) = (A * A ^ k) * X
    rw [Matrix.mul_assoc]

private lemma mulRightEnd_pow [Fintype n] [DecidableEq n]
    (B : Matrix n n D) (k : ℕ) :
    mulRightEnd K (l := m) B ^ k = mulRightEnd K (l := m) (B ^ k) := by
  induction k with
  | zero => apply LinearMap.ext; intro X; simp [mulRightEnd]
  | succ k ih =>
    apply LinearMap.ext; intro X
    rw [pow_succ', pow_succ, mul_apply_eq_comp, ih]
    change (X * B ^ k) * B = X * (B ^ k * B)
    rw [Matrix.mul_assoc]

private noncomputable def sylvesterDivDiffNC [Fintype m] [Fintype n]
    (p : K[X]) (A : Matrix m m D) (B : Matrix n n D) :
    Matrix m n D →ₗ[K] Matrix m n D :=
  ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k,
    (mulLeftEnd K (n := n) A ^ j) ∘ₗ (mulRightEnd K (l := m) B ^ (k - 1 - j))

private lemma sum_support_coeff_smul_pow_eq_aeval_nc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : K[X]) (M : Matrix ι ι D) :
    ∑ k ∈ p.support, p.coeff k • M ^ k = Polynomial.aeval M p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

private lemma smul_matrix_apply_eq_algebraMap {α β : Type*} (c : K) (M : Matrix α β D)
    (i : α) (j : β) : (c • M) i j = algebraMap K D c * M i j :=
  Algebra.smul_def c (M i j)

private lemma sum_support_end_sub_eq_nc [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : K[X]) (A : Matrix m m D) (B : Matrix n n D) :
    (∑ k ∈ p.support,
        p.coeff k • (mulLeftEnd K (n := n) A ^ k - mulRightEnd K (l := m) B ^ k)) =
      mulLeftEnd K (n := n) (Polynomial.aeval A p) -
        mulRightEnd K (l := m) (Polynomial.aeval B p) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    mulLeftEnd_pow, mulRightEnd_pow]
  change ∑ k ∈ p.support, p.coeff k • (A ^ k * X - X * B ^ k) =
    Polynomial.aeval A p * X - X * Polynomial.aeval B p
  simp only [smul_sub, Finset.sum_sub_distrib]
  have hL : ∑ k ∈ p.support, p.coeff k • (A ^ k * X) = Polynomial.aeval A p * X := by
    have h1 : ∀ k, p.coeff k • (A ^ k * X) = (p.coeff k • A ^ k) * X := by
      intro k
      ext i j
      simp only [smul_matrix_apply_eq_algebraMap K, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_assoc]
    simp_rw [h1, ← Matrix.sum_mul, sum_support_coeff_smul_pow_eq_aeval_nc]
  have hR : ∑ k ∈ p.support, p.coeff k • (X * B ^ k) = X * Polynomial.aeval B p := by
    have h1 : ∀ k, p.coeff k • (X * B ^ k) = X * (p.coeff k • B ^ k) := by
      intro k
      ext i j
      simp only [smul_matrix_apply_eq_algebraMap K, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← mul_assoc, Algebra.commutes (p.coeff k) (X i l), mul_assoc]
    simp_rw [h1, ← Matrix.mul_sum, sum_support_coeff_smul_pow_eq_aeval_nc]
  rw [hL, hR]

private lemma sub_mul_sylvesterDivDiffNC [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : K[X]) (A : Matrix m m D) (B : Matrix n n D) :
    (mulLeftEnd K (n := n) A - mulRightEnd K (l := m) B) ∘ₗ sylvesterDivDiffNC K p A B =
      mulLeftEnd K (n := n) (Polynomial.aeval A p) -
        mulRightEnd K (l := m) (Polynomial.aeval B p) := by
  have hcomm := commute_mulLeftEnd_mulRightEnd K A B
  change (mulLeftEnd K (n := n) A - mulRightEnd K (l := m) B) *
      sylvesterDivDiffNC K p A B = _
  rw [sylvesterDivDiffNC, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_support_end_sub_eq_nc K p A B)
  rw [mul_smul_comm]
  exact congrArg (p.coeff k • ·) (hcomm.mul_geom_sum₂ k)

private lemma sylvesterDivDiffNC_mul_sub [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : K[X]) (A : Matrix m m D) (B : Matrix n n D) :
    sylvesterDivDiffNC K p A B ∘ₗ (mulLeftEnd K (n := n) A - mulRightEnd K (l := m) B) =
      mulLeftEnd K (n := n) (Polynomial.aeval A p) -
        mulRightEnd K (l := m) (Polynomial.aeval B p) := by
  have hcomm := commute_mulLeftEnd_mulRightEnd K A B
  change sylvesterDivDiffNC K p A B *
      (mulLeftEnd K (n := n) A - mulRightEnd K (l := m) B) = _
  rw [sylvesterDivDiffNC, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_support_end_sub_eq_nc K p A B)
  rw [smul_mul_assoc]
  exact congrArg (p.coeff k • ·) (hcomm.geom_sum₂_mul k)

end Endomorphisms

section SylvesterTheorems

variable {K D m n : Type*} [CommRing K] [Ring D] [Algebra K D]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma commute_self_aeval_nc (p : K[X]) (M : Matrix m m D) :
    Commute M (Polynomial.aeval M p) := by
  rw [Commute, SemiconjBy, ← sum_support_coeff_smul_pow_eq_aeval_nc, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hL : M * (p.coeff k • M ^ k) = p.coeff k • (M * M ^ k) := by
    ext i j
    simp only [smul_matrix_apply_eq_algebraMap K, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_assoc, ← Algebra.commutes (p.coeff k) (M i l), mul_assoc]
  have hR : (p.coeff k • M ^ k) * M = p.coeff k • (M ^ k * M) := by
    ext i j
    simp only [smul_matrix_apply_eq_algebraMap K, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc]
  rw [hL, hR, ((Commute.refl M).pow_right k).eq]

private lemma commute_self_units_inv_of_eq_aeval {p : K[X]} {M : Matrix m m D}
    {u : (Matrix m m D)ˣ} (hu : u.val = Polynomial.aeval M p) :
    Commute M u.inv := by
  have hcomm : M * u.val = u.val * M := by rw [hu]; exact (commute_self_aeval_nc p M).eq
  rw [Commute, SemiconjBy]
  calc
    M * u.inv = (u.inv * u.val) * (M * u.inv) := by rw [u.inv_val, Matrix.one_mul]
    _ = u.inv * (u.val * M) * u.inv := by simp only [Matrix.mul_assoc]
    _ = u.inv * M * (u.val * u.inv) := by rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = u.inv * M := by rw [u.val_inv, Matrix.mul_one]

/-- **Noncommutative Sylvester Equation Theorem**: over any `K`-algebra `D` (with `K`
commutative), if `p : K[X]` satisfies `Polynomial.aeval A p = 0` and
`IsUnit (Polynomial.aeval B p)`, then for every `C : Matrix m n D`, the Sylvester equation
`A * X - X * B = C` has a unique solution `X : Matrix m n D`. -/
theorem existsUnique_mul_sub_mul_eq_of_aeval_eq_zero_of_isUnit
    (A : Matrix m m D) (B : Matrix n n D) (p : K[X])
    (hA : Polynomial.aeval A p = 0) (hB : IsUnit (Polynomial.aeval B p))
    (C : Matrix m n D) :
    ∃! X : Matrix m n D, A * X - X * B = C := by
  obtain ⟨u, hu⟩ := hB
  have hu' : Polynomial.aeval B p = u.val := hu.symm
  have hBu : B * u.inv = u.inv * B := (commute_self_units_inv_of_eq_aeval hu).eq
  let T : Matrix m n D →ₗ[K] Matrix m n D :=
    mulLeftEnd K (n := n) A - mulRightEnd K (l := m) B
  let S : Matrix m n D →ₗ[K] Matrix m n D :=
    -(mulRightEnd K (l := m) u.inv ∘ₗ sylvesterDivDiffNC K p A B)
  have hL0 : mulLeftEnd K (n := n) (Polynomial.aeval A p) = 0 := by
    ext X i j; simp [hA, mulLeftEnd]
  have hTS : ∀ Y : Matrix m n D, T (S Y) = Y := by
    intro Y
    have hcomp : T ∘ₗ sylvesterDivDiffNC K p A B = -mulRightEnd K (l := m) u.val := by
      rw [show T ∘ₗ sylvesterDivDiffNC K p A B =
          mulLeftEnd K (n := n) (Polynomial.aeval A p) -
            mulRightEnd K (l := m) (Polynomial.aeval B p) from
          sub_mul_sylvesterDivDiffNC K p A B,
        hL0, zero_sub, hu']
    have hTmul : ∀ Z : Matrix m n D, T (Z * u.inv) = T Z * u.inv := by
      intro Z
      change A * (Z * u.inv) - (Z * u.inv) * B = (A * Z - Z * B) * u.inv
      rw [Matrix.sub_mul, ← Matrix.mul_assoc A Z u.inv, Matrix.mul_assoc Z u.inv B, ← hBu,
        ← Matrix.mul_assoc Z B u.inv]
    have hS : S Y = -(sylvesterDivDiffNC K p A B Y * u.inv) := rfl
    rw [hS, map_neg, hTmul, ← LinearMap.comp_apply (f := T), hcomp, LinearMap.neg_apply]
    change -(-(Y * u.val) * u.inv) = Y
    rw [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, u.val_inv, Matrix.mul_one]
  have hST : ∀ X : Matrix m n D, S (T X) = X := by
    intro X
    have hcomp : sylvesterDivDiffNC K p A B ∘ₗ T = -mulRightEnd K (l := m) u.val := by
      rw [show sylvesterDivDiffNC K p A B ∘ₗ T =
          mulLeftEnd K (n := n) (Polynomial.aeval A p) -
            mulRightEnd K (l := m) (Polynomial.aeval B p) from
          sylvesterDivDiffNC_mul_sub K p A B,
        hL0, zero_sub, hu']
    have hS : S (T X) = -(sylvesterDivDiffNC K p A B (T X) * u.inv) := rfl
    rw [hS, ← LinearMap.comp_apply (f := sylvesterDivDiffNC K p A B), hcomp, LinearMap.neg_apply]
    change -(-(X * u.val) * u.inv) = X
    rw [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, u.val_inv, Matrix.mul_one]
  refine ⟨S C, ?_, fun X hX ↦ ?_⟩
  · change T (S C) = C
    exact hTS C
  · have hTX : T X = C := hX
    rw [← hST X, hTX]

/-- Symmetric form of `Matrix.existsUnique_mul_sub_mul_eq_of_aeval_eq_zero_of_isUnit` where
`Polynomial.aeval A p` is a unit and `Polynomial.aeval B p = 0`. -/
theorem existsUnique_mul_sub_mul_eq_of_isUnit_of_aeval_eq_zero
    (A : Matrix m m D) (B : Matrix n n D) (p : K[X])
    (hA : IsUnit (Polynomial.aeval A p)) (hB : Polynomial.aeval B p = 0)
    (C : Matrix m n D) :
    ∃! X : Matrix m n D, A * X - X * B = C := by
  obtain ⟨u, hu⟩ := hA
  have hu' : Polynomial.aeval A p = u.val := hu.symm
  have hAu : A * u.inv = u.inv * A := (commute_self_units_inv_of_eq_aeval hu).eq
  let T : Matrix m n D →ₗ[K] Matrix m n D :=
    mulLeftEnd K (n := n) A - mulRightEnd K (l := m) B
  let S : Matrix m n D →ₗ[K] Matrix m n D :=
    mulLeftEnd K (n := n) u.inv ∘ₗ sylvesterDivDiffNC K p A B
  have hR0 : mulRightEnd K (l := m) (Polynomial.aeval B p) = 0 := by
    ext X i j; simp [hB, mulRightEnd]
  have hTS : ∀ Y : Matrix m n D, T (S Y) = Y := by
    intro Y
    have hcomp : T ∘ₗ sylvesterDivDiffNC K p A B = mulLeftEnd K (n := n) u.val := by
      rw [show T ∘ₗ sylvesterDivDiffNC K p A B =
          mulLeftEnd K (n := n) (Polynomial.aeval A p) -
            mulRightEnd K (l := m) (Polynomial.aeval B p) from
          sub_mul_sylvesterDivDiffNC K p A B,
        hR0, sub_zero, hu']
    have hTmul : ∀ Z : Matrix m n D, T (u.inv * Z) = u.inv * T Z := by
      intro Z
      change A * (u.inv * Z) - (u.inv * Z) * B = u.inv * (A * Z - Z * B)
      rw [Matrix.mul_sub, ← Matrix.mul_assoc A u.inv Z, hAu, Matrix.mul_assoc u.inv A Z,
        Matrix.mul_assoc]
    change T (u.inv * sylvesterDivDiffNC K p A B Y) = Y
    rw [hTmul, ← LinearMap.comp_apply (f := T), hcomp]
    change u.inv * (u.val * Y) = Y
    rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul]
  have hST : ∀ X : Matrix m n D, S (T X) = X := by
    intro X
    have hcomp : sylvesterDivDiffNC K p A B ∘ₗ T = mulLeftEnd K (n := n) u.val := by
      rw [show sylvesterDivDiffNC K p A B ∘ₗ T =
          mulLeftEnd K (n := n) (Polynomial.aeval A p) -
            mulRightEnd K (l := m) (Polynomial.aeval B p) from
          sylvesterDivDiffNC_mul_sub K p A B,
        hR0, sub_zero, hu']
    change u.inv * sylvesterDivDiffNC K p A B (T X) = X
    rw [← LinearMap.comp_apply (f := sylvesterDivDiffNC K p A B), hcomp]
    change u.inv * (u.val * X) = X
    rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul]
  refine ⟨S C, ?_, fun X hX ↦ ?_⟩
  · change T (S C) = C
    exact hTS C
  · have hTX : T X = C := hX
    rw [← hST X, hTX]

private theorem isSimilar_fromBlocks_zero_of_exists_sylvester
    {B : Matrix m m D} {C : Matrix n n D} {α : Matrix m n D}
    (h : ∃ Y : Matrix m n D, B * Y - Y * C = α) :
    IsSimilar (Matrix.fromBlocks B α 0 C) (Matrix.fromBlocks B 0 0 C) := by
  obtain ⟨Y, hY⟩ := h
  let P : (Matrix (m ⊕ n) (m ⊕ n) D)ˣ :=
    ⟨Matrix.fromBlocks 1 Y 0 1, Matrix.fromBlocks 1 (-Y) 0 1,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  refine ⟨P, ?_⟩
  change Matrix.fromBlocks 1 Y 0 1 * Matrix.fromBlocks B α 0 C * Matrix.fromBlocks 1 (-Y) 0 1 =
    Matrix.fromBlocks B 0 0 C
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg]
  refine Matrix.fromBlocks_inj.mpr ⟨by simp, ?_, by simp, by simp⟩
  calc
    -(B * Y) + (α + Y * C) = α - (B * Y - Y * C) := by abel
    _ = 0 := by rw [hY, sub_self]

private theorem isSimilar_fromBlocks_zero_lower_of_exists_sylvester
    {B : Matrix m m D} {C : Matrix n n D} {α : Matrix n m D}
    (h : ∃ Y : Matrix n m D, C * Y - Y * B = α) :
    IsSimilar (Matrix.fromBlocks B 0 α C) (Matrix.fromBlocks B 0 0 C) := by
  obtain ⟨Y, hY⟩ := h
  let P : (Matrix (m ⊕ n) (m ⊕ n) D)ˣ :=
    ⟨Matrix.fromBlocks 1 0 Y 1, Matrix.fromBlocks 1 0 (-Y) 1,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
  refine ⟨P, ?_⟩
  change Matrix.fromBlocks 1 0 Y 1 * Matrix.fromBlocks B 0 α C * Matrix.fromBlocks 1 0 (-Y) 1 =
    Matrix.fromBlocks B 0 0 C
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg]
  refine Matrix.fromBlocks_inj.mpr ⟨by simp, by simp, ?_, by simp⟩
  calc
    Y * B + α + -(C * Y) = α - (C * Y - Y * B) := by abel
    _ = 0 := by rw [hY, sub_self]

/-- Upper block-triangular diagonalization: if `Polynomial.aeval B p = 0` and
`IsUnit (Polynomial.aeval C p)` for `p : K[X]`, then `Matrix.fromBlocks B α 0 C` is similar to
`Matrix.fromBlocks B 0 0 C`. -/
theorem isSimilar_fromBlocks_zero_of_aeval_eq_zero_of_isUnit
    (B : Matrix m m D) (C : Matrix n n D) (α : Matrix m n D) (p : K[X])
    (hB : Polynomial.aeval B p = 0) (hC : IsUnit (Polynomial.aeval C p)) :
    IsSimilar (Matrix.fromBlocks B α 0 C) (Matrix.fromBlocks B 0 0 C) :=
  isSimilar_fromBlocks_zero_of_exists_sylvester
    (existsUnique_mul_sub_mul_eq_of_aeval_eq_zero_of_isUnit B C p hB hC α).exists

/-- Symmetric upper block-triangular diagonalization: if `IsUnit (Polynomial.aeval B p)` and
`Polynomial.aeval C p = 0` for `p : K[X]`, then `Matrix.fromBlocks B α 0 C` is similar to
`Matrix.fromBlocks B 0 0 C`. -/
theorem isSimilar_fromBlocks_zero_of_isUnit_of_aeval_eq_zero
    (B : Matrix m m D) (C : Matrix n n D) (α : Matrix m n D) (p : K[X])
    (hB : IsUnit (Polynomial.aeval B p)) (hC : Polynomial.aeval C p = 0) :
    IsSimilar (Matrix.fromBlocks B α 0 C) (Matrix.fromBlocks B 0 0 C) :=
  isSimilar_fromBlocks_zero_of_exists_sylvester
    (existsUnique_mul_sub_mul_eq_of_isUnit_of_aeval_eq_zero B C p hB hC α).exists

/-- Lower block-triangular diagonalization: if `Polynomial.aeval B p = 0` and
`IsUnit (Polynomial.aeval C p)` for `p : K[X]`, then `Matrix.fromBlocks B 0 α C` is similar to
`Matrix.fromBlocks B 0 0 C`. -/
theorem isSimilar_fromBlocks_zero_lower_of_aeval_eq_zero_of_isUnit
    (B : Matrix m m D) (C : Matrix n n D) (α : Matrix n m D) (p : K[X])
    (hB : Polynomial.aeval B p = 0) (hC : IsUnit (Polynomial.aeval C p)) :
    IsSimilar (Matrix.fromBlocks B 0 α C) (Matrix.fromBlocks B 0 0 C) :=
  isSimilar_fromBlocks_zero_lower_of_exists_sylvester
    (existsUnique_mul_sub_mul_eq_of_isUnit_of_aeval_eq_zero C B p hC hB α).exists

/-- Symmetric lower block-triangular diagonalization: if `IsUnit (Polynomial.aeval B p)` and
`Polynomial.aeval C p = 0` for `p : K[X]`, then `Matrix.fromBlocks B 0 α C` is similar to
`Matrix.fromBlocks B 0 0 C`. -/
theorem isSimilar_fromBlocks_zero_lower_of_isUnit_of_aeval_eq_zero
    (B : Matrix m m D) (C : Matrix n n D) (α : Matrix n m D) (p : K[X])
    (hB : IsUnit (Polynomial.aeval B p)) (hC : Polynomial.aeval C p = 0) :
    IsSimilar (Matrix.fromBlocks B 0 α C) (Matrix.fromBlocks B 0 0 C) :=
  isSimilar_fromBlocks_zero_lower_of_exists_sylvester
    (existsUnique_mul_sub_mul_eq_of_aeval_eq_zero_of_isUnit C B p hC hB α).exists

/-- A `1 × 1` scalar matrix `Matrix.scalar (Fin 1) a` is a unit if and only if `a` is a unit. -/
theorem isUnit_scalar_finOne_iff {a : D} :
    IsUnit (Matrix.scalar (Fin 1) a) ↔ IsUnit a := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨a, u.inv 0 0, ?_, ?_⟩, rfl⟩
    · have h0 := congr_fun₂ u.val_inv 0 0
      rw [Matrix.mul_apply, Fintype.sum_unique] at h0
      change u.val 0 0 * u.inv 0 0 = 1 at h0
      simpa [hu, Matrix.scalar_apply] using h0
    · have h0 := congr_fun₂ u.inv_val 0 0
      rw [Matrix.mul_apply, Fintype.sum_unique] at h0
      change u.inv 0 0 * u.val 0 0 = 1 at h0
      simpa [hu, Matrix.scalar_apply] using h0
  · rintro ⟨u, rfl⟩
    refine ⟨⟨Matrix.scalar (Fin 1) u.val, Matrix.scalar (Fin 1) u.inv, ?_, ?_⟩, rfl⟩
    · ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_unique]
      change Matrix.scalar (Fin 1) u.val 0 0 * Matrix.scalar (Fin 1) u.inv 0 0 =
        (1 : Matrix (Fin 1) (Fin 1) D) 0 0
      simp [Matrix.scalar_apply]
    · ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_unique]
      change Matrix.scalar (Fin 1) u.inv 0 0 * Matrix.scalar (Fin 1) u.val 0 0 =
        (1 : Matrix (Fin 1) (Fin 1) D) 0 0
      simp [Matrix.scalar_apply]

/-- Evaluating `p : K[X]` at `Matrix.scalar (Fin 1) a` for an arbitrary `a : D` produces
`Matrix.scalar (Fin 1) (Polynomial.aeval a p)`. -/
theorem aeval_scalar_finOne_eq_aeval (a : D) (p : K[X]) :
    Polynomial.aeval (Matrix.scalar (Fin 1) a) p =
      Matrix.scalar (Fin 1) (Polynomial.aeval a p) :=
  Polynomial.aeval_algHom_apply (Matrix.scalarAlgHom (R := K) (n := Fin 1) (α := D)) a p

/-- Evaluating `p : K[X]` at `Matrix.scalar (Fin 1) a` for an arbitrary `a : D` produces
`Matrix.scalar (Fin 1) (Polynomial.eval₂ (algebraMap K D) a p)`. -/
theorem aeval_scalar_finOne_eq_eval₂ (a : D) (p : K[X]) :
    Polynomial.aeval (Matrix.scalar (Fin 1) a) p =
      Matrix.scalar (Fin 1) (Polynomial.eval₂ (algebraMap K D) a p) := by
  rw [← Polynomial.aeval_def]
  exact aeval_scalar_finOne_eq_aeval a p

/-- Evaluating `p : K[X]` at `Matrix.scalar (Fin 1) a` for an arbitrary `a : D` equals
`Matrix.scalar (Fin 1) ((p.map (algebraMap K D)).eval a)`. -/
theorem aeval_scalar_finOne_eq_eval (a : D) (p : K[X]) :
    Polynomial.aeval (Matrix.scalar (Fin 1) a) p =
      Matrix.scalar (Fin 1) ((p.map (algebraMap K D)).eval a) := by
  rw [aeval_scalar_finOne_eq_eval₂, Polynomial.eval_map]

private lemma aeval_scalar_finOne (μ : K) (p : K[X]) :
    Polynomial.aeval (Matrix.scalar (Fin 1) (algebraMap K D μ)) p =
      Matrix.scalar (Fin 1) (algebraMap K D (p.eval μ)) := by
  rw [aeval_scalar_finOne_eq_eval₂, ← Polynomial.eval_map, Polynomial.eval_map_apply]

private lemma aeval_sub_C_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι D) (μ : K) :
    Polynomial.aeval M (Polynomial.X - Polynomial.C μ) =
      M - Matrix.scalar ι (algebraMap K D μ) := by
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

/-- Upper block-triangular diagonalization with an arbitrary lower-right `1 × 1` entry `a : D`:
if `Polynomial.aeval B p = 0` and `IsUnit (Polynomial.eval₂ (algebraMap K D) a p)` for `p : K[X]`,
then `fromBlocks B α 0 (scalar (Fin 1) a)` is similar to `fromBlocks B 0 0 (scalar (Fin 1) a)`. -/
theorem isSimilar_fromBlocks_zero_scalar_finOne_of_aeval_eq_zero_eval₂
    (a : D) (B : Matrix m m D) (α : Matrix m (Fin 1) D) (p : K[X])
    (hB : Polynomial.aeval B p = 0) (ha : IsUnit (Polynomial.eval₂ (algebraMap K D) a p)) :
    IsSimilar (Matrix.fromBlocks B α 0 (Matrix.scalar (Fin 1) a))
      (Matrix.fromBlocks B 0 0 (Matrix.scalar (Fin 1) a)) := by
  refine isSimilar_fromBlocks_zero_of_aeval_eq_zero_of_isUnit
    B (Matrix.scalar (Fin 1) a) α p hB ?_
  rw [aeval_scalar_finOne_eq_eval₂]
  exact isUnit_scalar_finOne_iff.mpr ha

/-- Upper block-triangular diagonalization with an arbitrary upper-left `1 × 1` entry `a : D`:
if `Polynomial.aeval C p = 0` and `IsUnit (Polynomial.eval₂ (algebraMap K D) a p)` for `p : K[X]`,
then `fromBlocks (scalar (Fin 1) a) α 0 C` is similar to `fromBlocks (scalar (Fin 1) a) 0 0 C`. -/
theorem isSimilar_fromBlocks_scalar_finOne_zero_of_aeval_eq_zero_eval₂
    (a : D) (α : Matrix (Fin 1) n D) (C : Matrix n n D) (p : K[X])
    (hC : Polynomial.aeval C p = 0) (ha : IsUnit (Polynomial.eval₂ (algebraMap K D) a p)) :
    IsSimilar (Matrix.fromBlocks (Matrix.scalar (Fin 1) a) α 0 C)
      (Matrix.fromBlocks (Matrix.scalar (Fin 1) a) 0 0 C) := by
  refine isSimilar_fromBlocks_zero_of_isUnit_of_aeval_eq_zero
    (Matrix.scalar (Fin 1) a) C α p ?_ hC
  rw [aeval_scalar_finOne_eq_eval₂]
  exact isUnit_scalar_finOne_iff.mpr ha

/-- Lower block-triangular diagonalization with an arbitrary lower-right `1 × 1` entry `a : D`:
if `Polynomial.aeval B p = 0` and `IsUnit (Polynomial.eval₂ (algebraMap K D) a p)` for `p : K[X]`,
then `fromBlocks B 0 α (scalar (Fin 1) a)` is similar to `fromBlocks B 0 0 (scalar (Fin 1) a)`. -/
theorem isSimilar_fromBlocks_zero_scalar_finOne_lower_of_aeval_eq_zero_eval₂
    (a : D) (B : Matrix m m D) (α : Matrix (Fin 1) m D) (p : K[X])
    (hB : Polynomial.aeval B p = 0) (ha : IsUnit (Polynomial.eval₂ (algebraMap K D) a p)) :
    IsSimilar (Matrix.fromBlocks B 0 α (Matrix.scalar (Fin 1) a))
      (Matrix.fromBlocks B 0 0 (Matrix.scalar (Fin 1) a)) := by
  refine isSimilar_fromBlocks_zero_lower_of_aeval_eq_zero_of_isUnit
    B (Matrix.scalar (Fin 1) a) α p hB ?_
  rw [aeval_scalar_finOne_eq_eval₂]
  exact isUnit_scalar_finOne_iff.mpr ha

/-- Lower block-triangular diagonalization with an arbitrary upper-left `1 × 1` entry `a : D`:
if `Polynomial.aeval C p = 0` and `IsUnit (Polynomial.eval₂ (algebraMap K D) a p)` for `p : K[X]`,
then `fromBlocks (scalar (Fin 1) a) 0 α C` is similar to `fromBlocks (scalar (Fin 1) a) 0 0 C`. -/
theorem isSimilar_fromBlocks_scalar_finOne_zero_lower_of_aeval_eq_zero_eval₂
    (a : D) (α : Matrix n (Fin 1) D) (C : Matrix n n D) (p : K[X])
    (hC : Polynomial.aeval C p = 0) (ha : IsUnit (Polynomial.eval₂ (algebraMap K D) a p)) :
    IsSimilar (Matrix.fromBlocks (Matrix.scalar (Fin 1) a) 0 α C)
      (Matrix.fromBlocks (Matrix.scalar (Fin 1) a) 0 0 C) := by
  refine isSimilar_fromBlocks_zero_lower_of_isUnit_of_aeval_eq_zero
    (Matrix.scalar (Fin 1) a) C α p ?_ hC
  rw [aeval_scalar_finOne_eq_eval₂]
  exact isUnit_scalar_finOne_iff.mpr ha

/-- Nilpotent-shift specialization for an arbitrary lower-right `1 × 1` entry `a : D`: if
`(B - Matrix.scalar m (algebraMap K D μ)) ^ k = 0` and `IsUnit (a - algebraMap K D μ)`, then
`fromBlocks B α 0 (scalar (Fin 1) a)` is similar to `fromBlocks B 0 0 (scalar (Fin 1) a)`. -/
theorem isSimilar_fromBlocks_zero_scalar_finOne_of_sub_pow_eq_zero
    (a : D) (μ : K) (B : Matrix m m D) (α : Matrix m (Fin 1) D) {k : ℕ}
    (hB : (B - Matrix.scalar m (algebraMap K D μ)) ^ k = 0)
    (ha : IsUnit (a - algebraMap K D μ)) :
    IsSimilar (Matrix.fromBlocks B α 0 (Matrix.scalar (Fin 1) a))
      (Matrix.fromBlocks B 0 0 (Matrix.scalar (Fin 1) a)) := by
  refine isSimilar_fromBlocks_zero_scalar_finOne_of_aeval_eq_zero_eval₂
    a B α ((Polynomial.X - Polynomial.C μ) ^ k) ?_ ?_
  · rw [map_pow, aeval_sub_C_eq, hB]
  · rw [← Polynomial.aeval_def, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact ha.pow k

/-- Nilpotent-shift specialization for an arbitrary upper-left `1 × 1` entry `a : D`: if
`(C - Matrix.scalar n (algebraMap K D μ)) ^ k = 0` and `IsUnit (a - algebraMap K D μ)`, then
`fromBlocks (scalar (Fin 1) a) α 0 C` is similar to `fromBlocks (scalar (Fin 1) a) 0 0 C`. -/
theorem isSimilar_fromBlocks_scalar_finOne_zero_of_sub_pow_eq_zero
    (a : D) (μ : K) (α : Matrix (Fin 1) n D) (C : Matrix n n D) {k : ℕ}
    (hC : (C - Matrix.scalar n (algebraMap K D μ)) ^ k = 0)
    (ha : IsUnit (a - algebraMap K D μ)) :
    IsSimilar (Matrix.fromBlocks (Matrix.scalar (Fin 1) a) α 0 C)
      (Matrix.fromBlocks (Matrix.scalar (Fin 1) a) 0 0 C) := by
  refine isSimilar_fromBlocks_scalar_finOne_zero_of_aeval_eq_zero_eval₂
    a α C ((Polynomial.X - Polynomial.C μ) ^ k) ?_ ?_
  · rw [map_pow, aeval_sub_C_eq, hC]
  · rw [← Polynomial.aeval_def, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact ha.pow k

/-- `Fin 1` upper-left scalar specialization: if `C - Matrix.scalar n (algebraMap K D μ)` is a
unit, then `fromBlocks (scalar (Fin 1) (algebraMap K D μ)) α 0 C` is similar to
`fromBlocks (scalar (Fin 1) (algebraMap K D μ)) 0 0 C`. -/
theorem isSimilar_fromBlocks_scalar_finOne_zero_of_isUnit
    (μ : K) (α : Matrix (Fin 1) n D) (C : Matrix n n D)
    (hC : IsUnit (C - Matrix.scalar n (algebraMap K D μ))) :
    IsSimilar (Matrix.fromBlocks (Matrix.scalar (Fin 1) (algebraMap K D μ)) α 0 C)
      (Matrix.fromBlocks (Matrix.scalar (Fin 1) (algebraMap K D μ)) 0 0 C) := by
  refine isSimilar_fromBlocks_zero_of_aeval_eq_zero_of_isUnit
    (Matrix.scalar (Fin 1) (algebraMap K D μ)) C α (Polynomial.X - Polynomial.C μ) ?_ ?_
  · rw [aeval_scalar_finOne]
    simp
  · rw [aeval_sub_C_eq]
    exact hC

/-- `Fin 1` upper-left scalar specialization via annihilator polynomial `p : K[X]`: if
`Polynomial.aeval C p = 0` and `IsUnit (algebraMap K D (p.eval μ))`, then
`fromBlocks (scalar (Fin 1) (algebraMap K D μ)) α 0 C` is similar to
`fromBlocks (scalar (Fin 1) (algebraMap K D μ)) 0 0 C`. -/
theorem isSimilar_fromBlocks_scalar_finOne_zero_of_aeval_eq_zero
    (μ : K) (α : Matrix (Fin 1) n D) (C : Matrix n n D) (p : K[X])
    (hC : Polynomial.aeval C p = 0) (hp : IsUnit (algebraMap K D (p.eval μ))) :
    IsSimilar (Matrix.fromBlocks (Matrix.scalar (Fin 1) (algebraMap K D μ)) α 0 C)
      (Matrix.fromBlocks (Matrix.scalar (Fin 1) (algebraMap K D μ)) 0 0 C) := by
  refine isSimilar_fromBlocks_zero_of_isUnit_of_aeval_eq_zero
    (Matrix.scalar (Fin 1) (algebraMap K D μ)) C α p ?_ hC
  rw [aeval_scalar_finOne]
  exact isUnit_scalar_finOne_iff.mpr hp

/-- `Fin 1` lower-right scalar specialization: if `B - Matrix.scalar m (algebraMap K D μ)` is a
unit, then `fromBlocks B α 0 (scalar (Fin 1) (algebraMap K D μ))` is similar to
`fromBlocks B 0 0 (scalar (Fin 1) (algebraMap K D μ))`. -/
theorem isSimilar_fromBlocks_zero_scalar_finOne_of_isUnit
    (μ : K) (B : Matrix m m D) (α : Matrix m (Fin 1) D)
    (hB : IsUnit (B - Matrix.scalar m (algebraMap K D μ))) :
    IsSimilar (Matrix.fromBlocks B α 0 (Matrix.scalar (Fin 1) (algebraMap K D μ)))
      (Matrix.fromBlocks B 0 0 (Matrix.scalar (Fin 1) (algebraMap K D μ))) := by
  refine isSimilar_fromBlocks_zero_of_isUnit_of_aeval_eq_zero
    B (Matrix.scalar (Fin 1) (algebraMap K D μ)) α (Polynomial.X - Polynomial.C μ) ?_ ?_
  · rw [aeval_sub_C_eq]
    exact hB
  · rw [aeval_scalar_finOne]
    simp

/-- `Fin 1` lower-right scalar specialization via annihilator polynomial `p : K[X]`: if
`Polynomial.aeval B p = 0` and `IsUnit (algebraMap K D (p.eval μ))`, then
`fromBlocks B α 0 (scalar (Fin 1) (algebraMap K D μ))` is similar to
`fromBlocks B 0 0 (scalar (Fin 1) (algebraMap K D μ))`. -/
theorem isSimilar_fromBlocks_zero_scalar_finOne_of_aeval_eq_zero
    (μ : K) (B : Matrix m m D) (α : Matrix m (Fin 1) D) (p : K[X])
    (hB : Polynomial.aeval B p = 0) (hp : IsUnit (algebraMap K D (p.eval μ))) :
    IsSimilar (Matrix.fromBlocks B α 0 (Matrix.scalar (Fin 1) (algebraMap K D μ)))
      (Matrix.fromBlocks B 0 0 (Matrix.scalar (Fin 1) (algebraMap K D μ))) := by
  refine isSimilar_fromBlocks_zero_of_aeval_eq_zero_of_isUnit
    B (Matrix.scalar (Fin 1) (algebraMap K D μ)) α p hB ?_
  rw [aeval_scalar_finOne]
  exact isUnit_scalar_finOne_iff.mpr hp

/-- Lower block-triangular `Fin 1` upper-left scalar specialization. -/
theorem isSimilar_fromBlocks_scalar_finOne_zero_lower_of_isUnit
    (μ : K) (α : Matrix n (Fin 1) D) (C : Matrix n n D)
    (hC : IsUnit (C - Matrix.scalar n (algebraMap K D μ))) :
    IsSimilar (Matrix.fromBlocks (Matrix.scalar (Fin 1) (algebraMap K D μ)) 0 α C)
      (Matrix.fromBlocks (Matrix.scalar (Fin 1) (algebraMap K D μ)) 0 0 C) := by
  refine isSimilar_fromBlocks_zero_lower_of_aeval_eq_zero_of_isUnit
    (Matrix.scalar (Fin 1) (algebraMap K D μ)) C α (Polynomial.X - Polynomial.C μ) ?_ ?_
  · rw [aeval_scalar_finOne]
    simp
  · rw [aeval_sub_C_eq]
    exact hC

/-- Lower block-triangular `Fin 1` lower-right scalar specialization. -/
theorem isSimilar_fromBlocks_zero_scalar_finOne_lower_of_isUnit
    (μ : K) (B : Matrix m m D) (α : Matrix (Fin 1) m D)
    (hB : IsUnit (B - Matrix.scalar m (algebraMap K D μ))) :
    IsSimilar (Matrix.fromBlocks B 0 α (Matrix.scalar (Fin 1) (algebraMap K D μ)))
      (Matrix.fromBlocks B 0 0 (Matrix.scalar (Fin 1) (algebraMap K D μ))) := by
  refine isSimilar_fromBlocks_zero_lower_of_isUnit_of_aeval_eq_zero
    B (Matrix.scalar (Fin 1) (algebraMap K D μ)) α (Polynomial.X - Polynomial.C μ) ?_ ?_
  · rw [aeval_sub_C_eq]
    exact hB
  · rw [aeval_scalar_finOne]
    simp

end SylvesterTheorems

end NoncommutativeSylvester

/-! ### 3. Ring-general subdiagonal companion matrices -/

section CompanionDefs

variable {R : Type*} [Ring R]

/-- The `n × n` subdiagonal companion matrix associated to `a : Fin n → R` over an arbitrary
ring `R`: `1` on the first subdiagonal `(i = j + 1)`, `a i` in the final column `(j = n - 1)`,
and `0` elsewhere. Over any ring `R`, `subdiagCompanion a` equals `Matrix.companion n p` where
`p.coeff i = -a ⟨i, _⟩`. -/
def subdiagCompanion {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else a i

/-- Definitional expansion of `Matrix.subdiagCompanion`. -/
theorem subdiagCompanion_def {n : ℕ} (a : Fin n → R) :
    subdiagCompanion a =
      Matrix.of fun i j ↦
        if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else a i := by
  rfl

/-- Entrywise evaluation of `Matrix.subdiagCompanion`. -/
@[simp, grind =]
theorem subdiagCompanion_apply {n : ℕ} (a : Fin n → R) (i j : Fin n) :
    subdiagCompanion a i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else a i := by
  rfl

/-- Entries in a non-final column `j.castSucc` of `Matrix.subdiagCompanion a` form the standard
subdiagonal shift. -/
@[simp high]
theorem subdiagCompanion_castSucc_apply {d : ℕ} (a : Fin (d + 1) → R) (i : Fin (d + 1))
    (j : Fin d) :
    subdiagCompanion a i j.castSucc = if i = j.succ then 1 else 0 := by
  rw [subdiagCompanion_apply, Fin.val_castSucc,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.add_lt_add_right j.2 1) h)]
  simp only [Fin.ext_iff, Fin.val_succ]

/-- Entries in the final column `Fin.last d` of `Matrix.subdiagCompanion a` equal `a i`. -/
@[simp high]
theorem subdiagCompanion_last_apply {d : ℕ} (a : Fin (d + 1) → R) (i : Fin (d + 1)) :
    subdiagCompanion a i (Fin.last d) = a i := by
  rw [subdiagCompanion_apply, Fin.val_last,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl (d + 1)))]

/-- Identification of `Matrix.subdiagCompanion a` with `Matrix.companion (d + 1) p` for
`p = -∑ i : Fin (d + 1), Polynomial.C (a i) * Polynomial.X ^ i.1`. -/
theorem subdiagCompanion_eq_companion {d : ℕ} (a : Fin (d + 1) → R) :
    subdiagCompanion a =
      Matrix.companion (d + 1)
        (-∑ i : Fin (d + 1), Polynomial.C (a i) * Polynomial.X ^ i.1) := by
  ext i j
  rw [subdiagCompanion_apply, Matrix.companion_apply]
  by_cases hj : j.1 + 1 < d + 1
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte, Polynomial.coeff_neg, neg_neg, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Action of `Matrix.subdiagCompanion a` on non-final standard basis vectors
`Pi.single j.castSucc 1`. -/
theorem subdiagCompanion_mulVec_single_castSucc {d : ℕ} (a : Fin (d + 1) → R) (j : Fin d) :
    subdiagCompanion a *ᵥ Pi.single j.castSucc 1 = Pi.single j.succ 1 := by
  rw [subdiagCompanion_eq_companion]
  exact Matrix.companion_mulVec_single_castSucc d _ j

/-- Action of `Matrix.subdiagCompanion a` on the final standard basis vector
`Pi.single (Fin.last d) 1`. -/
theorem subdiagCompanion_mulVec_single_last {d : ℕ} (a : Fin (d + 1) → R) :
    subdiagCompanion a *ᵥ Pi.single (Fin.last d) 1 = a := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (Fin.last d)
      fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    subdiagCompanion_last_apply, Pi.single_eq_same, mul_one]

end CompanionDefs

/-! ### 4. Concrete witnesses and sharpness checks -/

section Witnesses

/-- Over the noncommutative division ring `ℍ[ℚ]`, the `2 × 2` swap involution
`Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1` is ring-diagonalizable. -/
theorem isRingDiagonalizable_swap_fin2_quaternion :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℍ[ℚ]) else 1).IsRingDiagonalizable := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hS₀ : S₀.IsRingDiagonalizable := by
    let Pval : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let Pinv : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(1 / 2 : ℚ) else (1 / 2 : ℚ)
    let P : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
      ⟨Pval, Pinv,
        by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two]⟩
    refine ⟨P, fun i ↦ if i = 0 then 1 else -1, ?_⟩
    change Pinv * S₀ * Pval = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else -1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S₀, Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hmap : S₀.map (algebraMap ℚ ℍ[ℚ]) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℍ[ℚ]) else 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [S₀]
  rw [← hmap]
  exact hS₀.map (algebraMap ℚ ℍ[ℚ])

/-- Over the noncommutative division ring `ℍ[ℚ]`, the nonzero nilpotent matrix
`Matrix.single (0 : Fin 2) 1 (1 : ℍ[ℚ])` is not ring-diagonalizable. -/
theorem not_isRingDiagonalizable_single_zero_one_quaternion :
    ¬ (Matrix.single (0 : Fin 2) 1 (1 : ℍ[ℚ])).IsRingDiagonalizable := by
  intro h
  set E : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := Matrix.single 0 1 1
  obtain ⟨d, hsim⟩ := isRingDiagonalizable_iff_exists_isSimilar_diagonal.mp h
  have hE2 : E ^ 2 = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [E, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hd2 : Matrix.diagonal (d ^ 2) = 0 := by
    obtain ⟨Q, hQ⟩ := hsim.pow 2
    rw [hE2, Matrix.diagonal_pow, Matrix.mul_zero, Matrix.zero_mul] at hQ
    exact hQ.symm
  have hd0 : ∀ k : Fin 2, d k = 0 := by
    intro k
    have hk := congr_fun₂ hd2 k k
    simpa [sq_eq_zero_iff] using hk
  have hdiag0 : Matrix.diagonal d = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij, hd0]
  have hE0 : E = 0 := by
    obtain ⟨Q, hQ⟩ := hsim.symm
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul] at hQ
    exact hQ.symm
  have h01 := congr_fun₂ hE0 0 1
  simp [E] at h01

/-- Over `ZMod 2` (characteristic `2`), the `2 × 2` swap involution
`Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1` satisfies `S ^ 2 = 1` yet is not
ring-diagonalizable. -/
theorem not_isRingDiagonalizable_swap_fin2_zmod2 :
    ¬ (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ZMod 2) else 1).IsRingDiagonalizable := by
  intro h
  set S : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  obtain ⟨d, hsim⟩ := isRingDiagonalizable_iff_exists_isSimilar_diagonal.mp h
  have hS2 : S ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hd2 : Matrix.diagonal (d ^ 2) = 1 := by
    obtain ⟨Q, hQ⟩ := hsim.pow 2
    rw [hS2, Matrix.diagonal_pow, Matrix.mul_one, Q.val_inv] at hQ
    exact hQ.symm
  have hsq1 : ∀ x : ZMod 2, x ^ 2 = 1 → x = 1 := by decide
  have hd1 : ∀ k : Fin 2, d k = 1 := by
    intro k
    have hk := congr_fun₂ hd2 k k
    simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.one_apply] at hk
    exact hsq1 (d k) hk
  have hdiag1 : Matrix.diagonal d = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, hd1, Matrix.one_apply]
  have hS1 : S = 1 := by
    obtain ⟨Q, hQ⟩ := hsim.symm
    rw [hdiag1, Matrix.mul_one, Q.val_inv] at hQ
    exact hQ.symm
  have h01 := congr_fun₂ hS1 0 1
  simp [S] at h01

end Witnesses

end Matrix

