module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Alternating Matrix Trace Forms and Symmetric-Space Parity

This module develops the invariant alternating multilinear matrix trace forms underlying Borel's
higher regulators on the Cartan tangent spaces of $\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}_N$ and
$\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}_N$, following A. Borel (1974), *Stable real cohomology of
arithmetic groups*, Ann. Sci. Éc. Norm. Supér. (4) 7, 235–272, Sections 9 and 12; A. Borel (1977),
*Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zêta aux points entiers*, Ann. Scuola Norm.
Sup. Pisa (4) 4, 613–636, Section 3; and C. A. Weibel (2013), *The K-Book: An Introduction to
Algebraic K-Theory*, GSM 145, AMS, Chapter VI.7.

## Main declarations

- `NumberField.BorelRegulator.SymmetricTraceForms.orderedMatrixProd`,
  `NumberField.BorelRegulator.SymmetricTraceForms.multilinearTraceForm`,
  `NumberField.BorelRegulator.SymmetricTraceForms.alternatingTraceForm`,
  `NumberField.BorelRegulator.SymmetricTraceForms.upperLeftBlockLinearMap`: ordered matrix product,
  multilinear trace product, alternating trace $k$-form $\omega_{N, k}$, and zero-padded upper-left
  block stabilization $M_N(K) \to M_{N+M}(K)$.
- `NumberField.BorelRegulator.SymmetricTraceForms.alternatingTraceForm_conj_units`,
  `NumberField.BorelRegulator.SymmetricTraceForms.alternatingTraceForm_upperLeftBlockLinearMap`,
  `NumberField.BorelRegulator.SymmetricTraceForms.two_smul_alternatingTraceForm_even`,
  `NumberField.BorelRegulator.SymmetricTraceForms.alternatingTraceForm_even_eq_zero`:
  $\mathrm{GL}_N(K)$-conjugation invariance, block-stabilization invariance for $k \ge 1$, and
  even-degree cyclic cancellation.
- `NumberField.BorelRegulator.SymmetricTraceForms.revPerm`,
  `NumberField.BorelRegulator.SymmetricTraceForms.sign_revPerm_two_mul_sub_one`,
  `NumberField.BorelRegulator.SymmetricTraceForms.trace_orderedMatrixProd_transpose`,
  `NumberField.BorelRegulator.SymmetricTraceForms.alternatingTraceForm_eq_zero_of_even_of_isSymm`,
  `NumberField.BorelRegulator.SymmetricTraceForms.alternatingTraceForm_sl3SymmBasis`:
  order-reversing permutation sign $(-1)^{m-1}$, transpose-reversal symmetry, Borel's real-place
  parity vanishing for even $m \ge 2$, and explicit odd-$m$ sharpness witnesses at $m = 1$ and
  $m = 3$ ($k = 5, N = 3$).
- `NumberField.BorelRegulator.SymmetricTraceForms.star_alternatingTraceForm_of_isHermitian`,
  `NumberField.BorelRegulator.SymmetricTraceForms.borelHermitianPairing`,
  `NumberField.BorelRegulator.SymmetricTraceForms.borelHermitianAlternatingMap`,
  `NumberField.BorelRegulator.SymmetricTraceForms.borelHermitianPairing_conj_unitaryGroup`,
  `NumberField.BorelRegulator.SymmetricTraceForms.borelHermitianPairing_map_star`,
  `NumberField.BorelRegulator.SymmetricTraceForms.alternatingTraceForm_pauliBasis`,
  `NumberField.BorelRegulator.SymmetricTraceForms.borelHermitianPairing_pauliBasis`:
  Hermitian conjugate-reversal symmetry, Borel's twist-normalized real pairing, unitary invariance,
  Galois conjugation equivariance $(-1)^{m-1}$, and the Pauli witness at $m = 2$ ($k = 3, N = 2$).
-/

public section

open Matrix
open scoped Complex.SMul

namespace PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms

/-! ### Part A: Alternating multilinear matrix trace forms and stabilization -/

section AlternatingTraceForms

/-- Ordered product $\prod_{i=0}^{k-1} X_i$ of a $k$-tuple of $N \times N$ matrices over $K$
(`\label{def:borel-stf-alternating-trace-form}`). -/
@[expose]
def orderedMatrixProd (K : Type*) [CommRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K :=
  (List.ofFn X).prod

/-- Definitional unfolding of `orderedMatrixProd`
(`\label{def:borel-stf-alternating-trace-form}`). -/
theorem orderedMatrixProd_def (K : Type*) [CommRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) :
    orderedMatrixProd K N k X = (List.ofFn X).prod :=
  rfl

@[simp]
theorem orderedMatrixProd_zero (K : Type*) [CommRing K] (N : ℕ)
    (X : Fin 0 → Matrix (Fin N) (Fin N) K) :
    orderedMatrixProd K N 0 X = 1 := by
  simp [orderedMatrixProd_def]

theorem orderedMatrixProd_succ (K : Type*) [CommRing K] (N k : ℕ)
    (X : Fin (k + 1) → Matrix (Fin N) (Fin N) K) :
    orderedMatrixProd K N (k + 1) X =
      X 0 * orderedMatrixProd K N k (fun i => X i.succ) := by
  simp [orderedMatrixProd_def, List.ofFn_succ]

@[simp]
theorem orderedMatrixProd_one (K : Type*) [CommRing K] (N : ℕ)
    (X : Fin 1 → Matrix (Fin N) (Fin N) K) :
    orderedMatrixProd K N 1 X = X 0 := by
  rw [orderedMatrixProd_succ, orderedMatrixProd_zero, mul_one]

/-- The $K$-multilinear trace product $X \mapsto \mathrm{Tr}(\prod_{i=0}^{k-1} X_i)$
(`\label{def:borel-stf-alternating-trace-form}`). -/
@[expose]
def multilinearTraceForm (K : Type*) [CommRing K] (N k : ℕ) :
    (Fin k → Matrix (Fin N) (Fin N) K) →ₘₗ[K] K :=
  (Matrix.traceLinearMap (Fin N) K K).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin K k (Matrix (Fin N) (Fin N) K))

/-- Definitional unfolding of `multilinearTraceForm`
(`\label{def:borel-stf-alternating-trace-form}`). -/
theorem multilinearTraceForm_def (K : Type*) [CommRing K] (N k : ℕ) :
    multilinearTraceForm K N k =
      (Matrix.traceLinearMap (Fin N) K K).compMultilinearMap
        (MultilinearMap.mkPiAlgebraFin K k (Matrix (Fin N) (Fin N) K)) :=
  rfl

@[simp]
theorem multilinearTraceForm_apply (K : Type*) [CommRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) :
    multilinearTraceForm K N k X = Matrix.trace (orderedMatrixProd K N k X) :=
  rfl

/-- The alternating matrix trace $k$-form $\omega_{N, k}$ constructed as the alternatization of
`multilinearTraceForm` (`\label{def:borel-stf-alternating-trace-form}`). -/
@[expose]
def alternatingTraceForm (K : Type*) [CommRing K] (N k : ℕ) :
    AlternatingMap K (Matrix (Fin N) (Fin N) K) K (Fin k) :=
  MultilinearMap.alternatization (multilinearTraceForm K N k)

/-- Definitional unfolding of `alternatingTraceForm`
(`\label{def:borel-stf-alternating-trace-form}`). -/
theorem alternatingTraceForm_def (K : Type*) [CommRing K] (N k : ℕ) :
    alternatingTraceForm K N k = MultilinearMap.alternatization (multilinearTraceForm K N k) :=
  rfl

/-- Pointwise signed-permutation expansion of `alternatingTraceForm`
(`\label{def:borel-stf-alternating-trace-form}`). -/
theorem alternatingTraceForm_apply (K : Type*) [CommRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K N k X =
      ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • Matrix.trace (orderedMatrixProd K N k (X ∘ σ)) := by
  rw [alternatingTraceForm_def, MultilinearMap.alternatization_apply]
  rfl

/-- Scalar-multiplication expansion of `alternatingTraceForm` with explicit integer sign cast
(`\label{def:borel-stf-alternating-trace-form}`). -/
theorem alternatingTraceForm_apply_mul (K : Type*) [CommRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K N k X =
      ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : K) *
          Matrix.trace (orderedMatrixProd K N k (fun i => X (σ i))) := by
  rw [alternatingTraceForm_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- Degree-$0$ evaluation $\omega_{N, 0}(X) = N$
(`\label{prop:borel-stf-invariance-stabilization}`). -/
@[simp]
theorem alternatingTraceForm_zero_apply (K : Type*) [CommRing K] (N : ℕ)
    (X : Fin 0 → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K N 0 X = (N : K) := by
  rw [alternatingTraceForm_apply]
  simp

/-- Degree-$1$ evaluation $\omega_{N, 1}(X) = \mathrm{Tr}(X_0)$
(`\label{prop:borel-stf-invariance-stabilization}`). -/
@[simp]
theorem alternatingTraceForm_one_apply (K : Type*) [CommRing K] (N : ℕ)
    (X : Fin 1 → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K N 1 X = (X 0).trace := by
  rw [alternatingTraceForm_apply]
  simp

private lemma matrix_map_mul {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    {N : ℕ} (A B : Matrix (Fin N) (Fin N) K) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_matrix_trace {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) K) :
    f A.trace = (A.map f).trace := by
  simp [Matrix.trace, map_sum]

private lemma map_list_prod_matrix {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    {N : ℕ} (L : List (Matrix (Fin N) (Fin N) K)) :
    (L.map (fun A => A.map f)).prod = L.prod.map f := by
  induction L with
  | nil =>
    ext i j
    simp [Matrix.one_apply]
  | cons A tail ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    exact (matrix_map_mul f A tail.prod).symm

/-- Entrywise application of a ring homomorphism commutes with `orderedMatrixProd`
(`\label{prop:borel-stf-invariance-stabilization}`). -/
theorem map_orderedMatrixProd {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    (N k : ℕ) (X : Fin k → Matrix (Fin N) (Fin N) K) :
    (orderedMatrixProd K N k X).map f =
      orderedMatrixProd R N k (fun i => (X i).map f) := by
  rw [orderedMatrixProd_def, orderedMatrixProd_def, ← map_list_prod_matrix f]
  rw [List.map_ofFn]
  rfl

/-- Functoriality of `alternatingTraceForm` under ring homomorphisms $f : K \to+* R$
(`\label{prop:borel-stf-invariance-stabilization}`). -/
theorem map_alternatingTraceForm {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    (N k : ℕ) (X : Fin k → Matrix (Fin N) (Fin N) K) :
    f (alternatingTraceForm K N k X) =
      alternatingTraceForm R N k (fun i => (X i).map f) := by
  rw [alternatingTraceForm_apply_mul, alternatingTraceForm_apply_mul, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_intCast, map_matrix_trace f, map_orderedMatrixProd]

private lemma list_prod_conj_units {K : Type*} [CommRing K] {N : ℕ}
    (g : GL (Fin N) K) (L : List (Matrix (Fin N) (Fin N) K)) :
    (L.map (fun A => (g : Matrix (Fin N) (Fin N) K) * A * (↑g⁻¹ : Matrix (Fin N) (Fin N) K))).prod =
      (g : Matrix (Fin N) (Fin N) K) * L.prod * (↑g⁻¹ : Matrix (Fin N) (Fin N) K) := by
  induction L with
  | nil =>
    simp
  | cons A tail ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
    calc
      ((g : Matrix (Fin N) (Fin N) K) * A * (↑g⁻¹ : Matrix (Fin N) (Fin N) K)) *
          ((g : Matrix (Fin N) (Fin N) K) * tail.prod * (↑g⁻¹ : Matrix (Fin N) (Fin N) K))
        = (g : Matrix (Fin N) (Fin N) K) * A *
            ((↑g⁻¹ : Matrix (Fin N) (Fin N) K) * (g : Matrix (Fin N) (Fin N) K)) *
            tail.prod * (↑g⁻¹ : Matrix (Fin N) (Fin N) K) := by
          simp only [Matrix.mul_assoc]
      _ = (g : Matrix (Fin N) (Fin N) K) * (A * tail.prod) *
            (↑g⁻¹ : Matrix (Fin N) (Fin N) K) := by
          simp only [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]

private lemma trace_conj_units {K : Type*} [CommRing K] {N : ℕ}
    (g : GL (Fin N) K) (A : Matrix (Fin N) (Fin N) K) :
    Matrix.trace ((g : Matrix (Fin N) (Fin N) K) * A * (↑g⁻¹ : Matrix (Fin N) (Fin N) K)) =
      Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- $\mathrm{GL}_N(K)$-conjugation invariance of `alternatingTraceForm`
(`\label{prop:borel-stf-invariance-stabilization}`). -/
theorem alternatingTraceForm_conj_units (K : Type*) [CommRing K] (N k : ℕ)
    (g : GL (Fin N) K) (X : Fin k → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K N k
        (fun i => (g : Matrix (Fin N) (Fin N) K) * X i * (↑g⁻¹ : Matrix (Fin N) (Fin N) K)) =
      alternatingTraceForm K N k X := by
  rw [alternatingTraceForm_apply, alternatingTraceForm_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have hprod :
      orderedMatrixProd K N k
          ((fun i => (g : Matrix (Fin N) (Fin N) K) * X i * (↑g⁻¹ : Matrix (Fin N) (Fin N) K)) ∘
            σ) =
        (g : Matrix (Fin N) (Fin N) K) * orderedMatrixProd K N k (X ∘ σ) *
          (↑g⁻¹ : Matrix (Fin N) (Fin N) K) := by
    rw [orderedMatrixProd_def, orderedMatrixProd_def, ← list_prod_conj_units g (List.ofFn (X ∘ σ))]
    rw [List.map_ofFn]
    rfl
  rw [hprod, trace_conj_units]

/-- Upper-left zero-padded matrix inclusion $M_N(K) \toₗ[K] M_{N+M}(K)$ sending $A$ to
$\begin{psmallmatrix} A & 0 \\ 0 & 0 \end{psmallmatrix}$
(`\label{def:borel-stf-alternating-trace-form}`). -/
@[expose]
def upperLeftBlockLinearMap (K : Type*) [CommRing K] (N M : ℕ) :
    Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin (N + M)) (Fin (N + M)) K where
  toFun A :=
    Matrix.reindexAlgEquiv K K finSumFinEquiv
      (Matrix.fromBlocks A (0 : Matrix (Fin N) (Fin M) K)
        (0 : Matrix (Fin M) (Fin N) K) (0 : Matrix (Fin M) (Fin M) K))
  map_add' A B := by
    ext i j
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.add_apply]
    rcases finSumFinEquiv.symm i with i₀ | i₀
    · rcases finSumFinEquiv.symm j with j₀ | j₀
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
    · rcases finSumFinEquiv.symm j with j₀ | j₀
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
  map_smul' c A := by
    ext i j
    simp only [RingHom.id_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm i with i₀ | i₀
    · rcases finSumFinEquiv.symm j with j₀ | j₀
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
    · rcases finSumFinEquiv.symm j with j₀ | j₀
      · simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]

/-- Definitional unfolding of `upperLeftBlockLinearMap`
(`\label{def:borel-stf-alternating-trace-form}`). -/
theorem upperLeftBlockLinearMap_apply (K : Type*) [CommRing K] (N M : ℕ)
    (A : Matrix (Fin N) (Fin N) K) :
    upperLeftBlockLinearMap K N M A =
      Matrix.reindexAlgEquiv K K finSumFinEquiv
        (Matrix.fromBlocks A (0 : Matrix (Fin N) (Fin M) K)
          (0 : Matrix (Fin M) (Fin N) K) (0 : Matrix (Fin M) (Fin M) K)) :=
  rfl

/-- `upperLeftBlockLinearMap` is multiplicative (a non-unital algebra homomorphism)
(`\label{prop:borel-stf-invariance-stabilization}`). -/
theorem upperLeftBlockLinearMap_mul (K : Type*) [CommRing K] (N M : ℕ)
    (A B : Matrix (Fin N) (Fin N) K) :
    upperLeftBlockLinearMap K N M (A * B) =
      upperLeftBlockLinearMap K N M A * upperLeftBlockLinearMap K N M B := by
  rw [upperLeftBlockLinearMap_apply, upperLeftBlockLinearMap_apply, upperLeftBlockLinearMap_apply]
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp

/-- `upperLeftBlockLinearMap` preserves `Matrix.trace`
(`\label{prop:borel-stf-invariance-stabilization}`). -/
@[simp]
theorem trace_upperLeftBlockLinearMap (K : Type*) [CommRing K] (N M : ℕ)
    (A : Matrix (Fin N) (Fin N) K) :
    (upperLeftBlockLinearMap K N M A).trace = A.trace := by
  rw [upperLeftBlockLinearMap_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  let f : Fin N ⊕ Fin M → K := fun s =>
    Matrix.fromBlocks A (0 : Matrix (Fin N) (Fin M) K)
      (0 : Matrix (Fin M) (Fin N) K) (0 : Matrix (Fin M) (Fin M) K) s s
  change (∑ i : Fin (N + M), f (finSumFinEquiv.symm i)) = ∑ i : Fin N, A i i
  rw [Equiv.sum_comp finSumFinEquiv.symm f]
  simp [f, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- `upperLeftBlockLinearMap` preserves matrix symmetry
(`\label{thm:borel-stf-odd-sharpness}`). -/
theorem isSymm_upperLeftBlockLinearMap {K : Type*} [CommRing K] {N M : ℕ}
    {A : Matrix (Fin N) (Fin N) K} (hA : A.IsSymm) :
    (upperLeftBlockLinearMap K N M A).IsSymm := by
  rw [Matrix.IsSymm, upperLeftBlockLinearMap_apply, Matrix.coe_reindexAlgEquiv]
  rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
  rw [hA.eq]
  simp

/-- `upperLeftBlockLinearMap` preserves Hermitian symmetry
(`\label{thm:borel-stf-pauli-witness}`). -/
theorem isHermitian_upperLeftBlockLinearMap {K : Type*} [CommRing K] [StarRing K] {N M : ℕ}
    {A : Matrix (Fin N) (Fin N) K} (hA : A.IsHermitian) :
    (upperLeftBlockLinearMap K N M A).IsHermitian := by
  rw [Matrix.IsHermitian, upperLeftBlockLinearMap_apply, Matrix.coe_reindexAlgEquiv]
  rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
  rw [hA.eq]
  simp

private lemma orderedMatrixProd_upperLeftBlockLinearMap {K : Type*} [CommRing K] (N M : ℕ) :
    ∀ {k : ℕ} (_ : 1 ≤ k) (X : Fin k → Matrix (Fin N) (Fin N) K),
      orderedMatrixProd K (N + M) k (fun i => upperLeftBlockLinearMap K N M (X i)) =
        upperLeftBlockLinearMap K N M (orderedMatrixProd K N k X)
  | 0, hk, _ => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _, X => by
    rw [orderedMatrixProd_one, orderedMatrixProd_one]
  | k + 2, _, X => by
    rw [orderedMatrixProd_succ K (N + M) (k + 1), orderedMatrixProd_succ K N (k + 1)]
    rw [orderedMatrixProd_upperLeftBlockLinearMap N M (Nat.succ_pos k) (fun i => X i.succ)]
    exact (upperLeftBlockLinearMap_mul K N M _ _).symm

/-- Block-stabilization invariance of `alternatingTraceForm` at the level of `AlternatingMap`s for
every $k \ge 1$ (`\label{prop:borel-stf-invariance-stabilization}`). -/
theorem alternatingTraceForm_comp_upperLeftBlockLinearMap (K : Type*) [CommRing K] (N M : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    (alternatingTraceForm K (N + M) k).compLinearMap (upperLeftBlockLinearMap K N M) =
      alternatingTraceForm K N k := by
  ext X
  rw [AlternatingMap.compLinearMap_apply, alternatingTraceForm_apply, alternatingTraceForm_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have hcomp :
      ((fun i => upperLeftBlockLinearMap K N M (X i)) ∘ σ) =
        fun i => upperLeftBlockLinearMap K N M ((X ∘ σ) i) :=
    rfl
  rw [hcomp, orderedMatrixProd_upperLeftBlockLinearMap N M hk (X ∘ σ)]
  rw [trace_upperLeftBlockLinearMap]

/-- Pointwise block-stabilization invariance of `alternatingTraceForm` for $k \ge 1$
(`\label{prop:borel-stf-invariance-stabilization}`). -/
theorem alternatingTraceForm_upperLeftBlockLinearMap (K : Type*) [CommRing K] (N M : ℕ)
    {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K (N + M) k (fun i => upperLeftBlockLinearMap K N M (X i)) =
      alternatingTraceForm K N k X := by
  rw [← AlternatingMap.compLinearMap_apply]
  rw [alternatingTraceForm_comp_upperLeftBlockLinearMap K N M hk]

/-- Sharpness of $k \ge 1$ in block stabilization: at $k = 0$ over a characteristic-zero ring with
$M \ge 1$, zero-padded stabilization shifts the value by $M \ne 0$
(`\label{prop:borel-stf-invariance-stabilization}`). -/
theorem alternatingTraceForm_zero_upperLeftBlockLinearMap_ne (K : Type*) [CommRing K] [CharZero K]
    (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (X : Fin 0 → Matrix (Fin N) (Fin N) K) :
    alternatingTraceForm K (N + M) 0 (fun i => upperLeftBlockLinearMap K N M (X i)) ≠
      alternatingTraceForm K N 0 X := by
  rw [alternatingTraceForm_zero_apply, alternatingTraceForm_zero_apply]
  intro hEq
  have hNat : N + M = N := Nat.cast_injective hEq
  omega

private lemma list_ofFn_finRotate_succ {α : Type*} (k : ℕ) (f : Fin (k + 1) → α) :
    List.ofFn (f ∘ finRotate (k + 1)) = List.ofFn (fun i : Fin k => f i.succ) ++ [f 0] := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp
  · rw [List.getElem_ofFn]
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simpa using hi)]
      rw [List.getElem_ofFn]
      simp only [Function.comp_apply]
      have hrot : finRotate (k + 1) ⟨i, by omega⟩ = ⟨i + 1, Nat.succ_lt_succ hi⟩ :=
        finRotate_of_lt hi
      rw [hrot]
      rfl
    · have hik : i = k := by
        simp only [List.length_ofFn] at h₁
        omega
      subst hik
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, Function.comp_apply]
      have hrot : finRotate (i + 1) ⟨i, by omega⟩ = 0 := finRotate_last'
      rw [hrot]

/-- Cyclic shift `finRotate k` preserves the trace of `orderedMatrixProd`
(`\label{thm:borel-stf-even-cyclic-cancellation}`). -/
theorem trace_orderedMatrixProd_finRotate (K : Type*) [CommRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) :
    Matrix.trace (orderedMatrixProd K N k (X ∘ finRotate k)) =
      Matrix.trace (orderedMatrixProd K N k X) := by
  cases k with
  | zero =>
    simp
  | succ k =>
    rw [orderedMatrixProd_def, list_ofFn_finRotate_succ, List.prod_append, List.prod_singleton]
    rw [orderedMatrixProd_succ, orderedMatrixProd_def, Matrix.trace_mul_comm]

private lemma sign_finRotate_even {m : ℕ} (hm : 1 ≤ m) :
    Equiv.Perm.sign (finRotate (2 * m)) = -1 := by
  rw [sign_finRotate]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hexp : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  rw [hexp, pow_add, pow_mul]
  simp

/-- Even-degree cyclic cancellation over any commutative ring: $2 \, \omega_{N, 2m} = 0$ for every
$m \ge 1$ (`\label{thm:borel-stf-even-cyclic-cancellation}`). -/
theorem two_smul_alternatingTraceForm_even (K : Type*) [CommRing K] (N : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (2 : ℕ) • alternatingTraceForm K N (2 * m) = 0 := by
  ext X
  have hneg : alternatingTraceForm K N (2 * m) X = -alternatingTraceForm K N (2 * m) X := by
    rw [alternatingTraceForm_apply]
    have hsum :
        (∑ σ : Equiv.Perm (Fin (2 * m)),
            Equiv.Perm.sign σ • Matrix.trace (orderedMatrixProd K N (2 * m) (X ∘ σ))) =
          ∑ σ : Equiv.Perm (Fin (2 * m)),
            Equiv.Perm.sign (σ * finRotate (2 * m)) •
              Matrix.trace (orderedMatrixProd K N (2 * m) (X ∘ ⇑(σ * finRotate (2 * m)))) :=
      (Equiv.sum_comp (Equiv.mulRight (finRotate (2 * m))) _).symm
    conv_lhs => rw [hsum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [map_mul, sign_finRotate_even hm, mul_neg, mul_one, Units.neg_smul]
    congr 1
    have hcomp : (X ∘ ⇑(σ * finRotate (2 * m))) = ((X ∘ σ) ∘ finRotate (2 * m)) := rfl
    rw [hcomp, trace_orderedMatrixProd_finRotate]
  rw [two_nsmul, add_apply, zero_apply]
  conv_lhs =>
    arg 1
    rw [hneg]
  exact neg_add_cancel (alternatingTraceForm K N (2 * m) X)

/-- Over any field of characteristic zero, $\omega_{N, 2m} = 0$ for every $m \ge 1$
(`\label{thm:borel-stf-even-cyclic-cancellation}`). -/
theorem alternatingTraceForm_even_eq_zero (K : Type*) [Field K] [CharZero K] (N : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    alternatingTraceForm K N (2 * m) = 0 := by
  ext X
  have htwo :=
    congr_arg (fun ω : AlternatingMap K (Matrix (Fin N) (Fin N) K) K (Fin (2 * m)) => ω X)
      (two_smul_alternatingTraceForm_even K N hm)
  simp only [two_nsmul, add_apply, zero_apply] at htwo
  have hmul : (2 : K) * alternatingTraceForm K N (2 * m) X = 0 := by
    rwa [two_mul]
  exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero

end AlternatingTraceForms

/-! ### Part B: Real symmetric tangent space parity vanishing and odd-$m$ sharpness -/

section RealSymmetricParity

/-- Order-reversing involution $i \mapsto k - 1 - i$ on `Fin k`
(`\label{lem:borel-stf-revperm-transpose}`). -/
@[expose]
def revPerm (k : ℕ) : Equiv.Perm (Fin k) :=
  Fin.revPerm

/-- Definitional unfolding of `revPerm` (`\label{lem:borel-stf-revperm-transpose}`). -/
theorem revPerm_def (k : ℕ) : revPerm k = Fin.revPerm :=
  rfl

@[simp]
theorem revPerm_apply (k : ℕ) (i : Fin k) : revPerm k i = i.rev :=
  rfl

@[simp]
theorem revPerm_symm (k : ℕ) : (revPerm k).symm = revPerm k :=
  rfl

/-- Sign of `revPerm k` in general degree $k$: $\mathrm{sgn}(\rho_k) = (-1)^{k(k-1)/2}$
(`\label{lem:borel-stf-revperm-transpose}`). -/
theorem sign_revPerm (k : ℕ) :
    Equiv.Perm.sign (revPerm k) = (-1 : ℤˣ) ^ (k * (k - 1) / 2) := by
  rw [revPerm_def, Fin.sign_revPerm, Nat.choose_two_right]

/-- Sign of `revPerm (2 * m - 1)` in odd degree $k = 2m - 1$ ($m \ge 1$):
$\mathrm{sgn}(\rho_{2m-1}) = (-1)^{m-1}$ (`\label{lem:borel-stf-revperm-transpose}`). -/
theorem sign_revPerm_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (Equiv.Perm.sign (revPerm (2 * m - 1)) : ℤ) = (-1 : ℤ) ^ (m - 1) := by
  have hunit : Equiv.Perm.sign (revPerm (2 * m - 1)) = (-1 : ℤˣ) ^ (m - 1) := by
    rw [sign_revPerm]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsub1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
    have hsub2 : d + 1 - 1 = d := by omega
    rw [hsub1, hsub2]
    have hdiv : (2 * d + 1) * (2 * d + 1 - 1) / 2 = 2 * (d * d) + d := by
      have hinner : 2 * d + 1 - 1 = 2 * d := by omega
      rw [hinner]
      have hmul : (2 * d + 1) * (2 * d) = 2 * (2 * (d * d) + d) := by ring
      rw [hmul, Nat.mul_div_right _ (by positivity)]
    rw [hdiv, pow_add, pow_mul]
    simp
  rw [hunit, Units.val_pow_eq_pow_val]
  rfl

private lemma list_ofFn_reverse_eq_revPerm {α : Type*} (k : ℕ) (f : Fin k → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ revPerm k) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp
  · rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    simp only [List.length_ofFn, Function.comp_apply, revPerm_apply]
    congr 1
    ext
    simp [Fin.rev]
    omega

private lemma transpose_list_prod {K : Type*} [CommRing K] {N : ℕ}
    (L : List (Matrix (Fin N) (Fin N) K)) :
    L.prodᵀ = (L.reverse.map Matrix.transpose).prod := by
  induction L with
  | nil =>
    simp
  | cons A tail ih =>
    rw [List.prod_cons, Matrix.transpose_mul, ih, List.reverse_cons, List.map_append]
    simp

/-- Transpose of `orderedMatrixProd` reverses the factor order and transposes each factor
(`\label{lem:borel-stf-revperm-transpose}`). -/
theorem transpose_orderedMatrixProd {K : Type*} [CommRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) :
    (orderedMatrixProd K N k X)ᵀ =
      orderedMatrixProd K N k (fun i => (X (revPerm k i))ᵀ) := by
  rw [orderedMatrixProd_def, orderedMatrixProd_def, transpose_list_prod]
  rw [list_ofFn_reverse_eq_revPerm, List.map_ofFn]
  rfl

/-- For symmetric real matrices, the trace of an ordered product is invariant under order reversal
`revPerm k` (`\label{lem:borel-stf-revperm-transpose}`). -/
theorem trace_orderedMatrixProd_transpose (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℝ) (hX : ∀ i, (X i).IsSymm) :
    Matrix.trace (orderedMatrixProd ℝ N k X) =
      Matrix.trace (orderedMatrixProd ℝ N k (X ∘ revPerm k)) := by
  rw [← Matrix.trace_transpose (orderedMatrixProd ℝ N k X), transpose_orderedMatrixProd]
  congr 2
  ext i a b
  exact (hX (revPerm k i)).apply a b

/-- Reversal-parity relation $\omega_{N, 2m-1}(X) = (-1)^{m-1} \omega_{N, 2m-1}(X)$ on real
symmetric matrices (`\label{thm:borel-stf-real-parity-vanishing}`). -/
theorem alternatingTraceForm_real_symm_parity (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℝ) (hX : ∀ i, (X i).IsSymm) :
    alternatingTraceForm ℝ N (2 * m - 1) X =
      (-1 : ℝ) ^ (m - 1) * alternatingTraceForm ℝ N (2 * m - 1) X := by
  rw [alternatingTraceForm_apply_mul]
  have hlhs :
      (∑ σ : Equiv.Perm (Fin (2 * m - 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            Matrix.trace (orderedMatrixProd ℝ N (2 * m - 1) (fun i => X (σ i)))) =
        ∑ σ : Equiv.Perm (Fin (2 * m - 1)),
          ((Equiv.Perm.sign (σ * revPerm (2 * m - 1)) : ℤ) : ℝ) *
            Matrix.trace
              (orderedMatrixProd ℝ N (2 * m - 1) (fun i => X ((σ * revPerm (2 * m - 1)) i))) :=
    (Equiv.sum_comp (Equiv.mulRight (revPerm (2 * m - 1))) _).symm
  conv_lhs => rw [hlhs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have htr :
      Matrix.trace (orderedMatrixProd ℝ N (2 * m - 1) (fun i => X ((σ * revPerm (2 * m - 1)) i))) =
        Matrix.trace (orderedMatrixProd ℝ N (2 * m - 1) (fun i => X (σ i))) := by
    have hsymm : ∀ i, (X (σ i)).IsSymm := fun i => hX (σ i)
    have hcomp :
        (fun i => X ((σ * revPerm (2 * m - 1)) i)) = ((fun i => X (σ i)) ∘ revPerm (2 * m - 1)) :=
      rfl
    rw [hcomp, ← trace_orderedMatrixProd_transpose N (2 * m - 1) (fun i => X (σ i)) hsymm]
  rw [htr]
  simp only [map_mul, Units.val_mul, Int.cast_mul]
  rw [sign_revPerm_two_mul_sub_one hm]
  push_cast
  ring

/-- **Borel's Real-Place Parity Vanishing Theorem**: for every even $m \ge 2$ and every dimension
$N \in \mathbb{N}$, $\omega_{N, 2m-1}$ vanishes identically on tuples of real symmetric matrices
(`\label{thm:borel-stf-real-parity-vanishing}`). -/
theorem alternatingTraceForm_eq_zero_of_even_of_isSymm (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (heven : Even m) (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℝ)
    (hX : ∀ i, (X i).IsSymm) :
    alternatingTraceForm ℝ N (2 * m - 1) X = 0 := by
  have hpar := alternatingTraceForm_real_symm_parity N hm X hX
  obtain ⟨r, rfl⟩ := heven
  have hr : 1 ≤ r := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hexp : d + 1 + (d + 1) - 1 = 2 * d + 1 := by omega
  rw [hexp, pow_add, pow_mul] at hpar
  norm_num at hpar
  linarith

/-- Sharpness at $m = 1$ ($k = 1$): for every $N \ge 1$, there exists a real symmetric $N \times N$
matrix on which $\omega_{N, 1} \ne 0$ (`\label{thm:borel-stf-odd-sharpness}`). -/
theorem exists_symm_alternatingTraceForm_one_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    ∃ X : Fin 1 → Matrix (Fin N) (Fin N) ℝ,
      (∀ i, (X i).IsSymm) ∧ alternatingTraceForm ℝ N 1 X ≠ 0 := by
  refine ⟨fun _ => (1 : Matrix (Fin N) (Fin N) ℝ), fun _ => Matrix.isSymm_one, ?_⟩
  rw [alternatingTraceForm_one_apply, Matrix.trace_one, Fintype.card_fin]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- At $m = 1$ ($k = 1$), $\omega_{N, 1}$ vanishes on every traceless matrix
(`\label{thm:borel-stf-odd-sharpness}`). -/
theorem alternatingTraceForm_one_eq_zero_of_trace_eq_zero {K : Type*} [CommRing K] {N : ℕ}
    {X : Fin 1 → Matrix (Fin N) (Fin N) K} (htr : (X 0).trace = 0) :
    alternatingTraceForm K N 1 X = 0 := by
  rw [alternatingTraceForm_one_apply, htr]

/-- Explicit basis $(D_1, D_2, E_{01}, E_{02}, E_{12})$ of the $5$-dimensional space
$\mathfrak{sl}_3(\mathbb{R}) \cap \mathrm{Sym}_3(\mathbb{R})$ of traceless real symmetric
$3 \times 3$ matrices (`\label{thm:borel-stf-odd-sharpness}`). -/
@[expose]
def sl3SymmBasis : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]],
    Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, -1]],
    Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]],
    Matrix.of ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]],
    Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]]

private def sl3SymmBasisInt : Fin 5 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]],
    Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, -1]],
    Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]],
    Matrix.of ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]],
    Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]]

private lemma sl3SymmBasis_eq_map_int :
    sl3SymmBasis = fun i => (sl3SymmBasisInt i).map (Int.castRingHom ℝ) := by
  ext i a b
  fin_cases i
  · fin_cases a
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
  · fin_cases a
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
  · fin_cases a
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
  · fin_cases a
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
  · fin_cases a
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
    · fin_cases b
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]
      · simp [sl3SymmBasis, sl3SymmBasisInt]

private lemma isSymm_sl3SymmBasisInt (i : Fin 5) : (sl3SymmBasisInt i).IsSymm := by
  revert i
  decide

private lemma trace_sl3SymmBasisInt (i : Fin 5) : (sl3SymmBasisInt i).trace = 0 := by
  revert i
  decide

private lemma alternatingTraceForm_sl3SymmBasisInt :
    alternatingTraceForm ℤ 3 5 sl3SymmBasisInt = 30 := by
  rw [alternatingTraceForm_apply_mul]
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  simp only [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_unique]
  decide

/-- Every matrix in `sl3SymmBasis` is real symmetric (`\label{thm:borel-stf-odd-sharpness}`). -/
theorem isSymm_sl3SymmBasis (i : Fin 5) : (sl3SymmBasis i).IsSymm := by
  rw [sl3SymmBasis_eq_map_int]
  exact (isSymm_sl3SymmBasisInt i).map (Int.castRingHom ℝ)

/-- Every matrix in `sl3SymmBasis` has trace zero (`\label{thm:borel-stf-odd-sharpness}`). -/
theorem trace_sl3SymmBasis (i : Fin 5) : (sl3SymmBasis i).trace = 0 := by
  rw [sl3SymmBasis_eq_map_int, ← map_matrix_trace (Int.castRingHom ℝ)]
  rw [trace_sl3SymmBasisInt i, map_zero]

/-- Exact evaluation $\omega_{3, 5}(D_1, D_2, E_{01}, E_{02}, E_{12}) = 30$ at $m = 3$ ($k = 5$)
(`\label{thm:borel-stf-odd-sharpness}`). -/
theorem alternatingTraceForm_sl3SymmBasis :
    alternatingTraceForm ℝ 3 5 sl3SymmBasis = 30 := by
  rw [sl3SymmBasis_eq_map_int]
  rw [← map_alternatingTraceForm (Int.castRingHom ℝ) 3 5 sl3SymmBasisInt]
  rw [alternatingTraceForm_sl3SymmBasisInt]
  norm_num

/-- Sharpness at $m = 3$ ($k = 5, N = 3$): there exist five traceless real symmetric $3 \times 3$
matrices on which $\omega_{3, 5} \ne 0$ (`\label{thm:borel-stf-odd-sharpness}`). -/
theorem exists_traceless_symm_alternatingTraceForm_five_ne_zero :
    ∃ X : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i, (X i).IsSymm ∧ (X i).trace = 0) ∧ alternatingTraceForm ℝ 3 5 X ≠ 0 := by
  refine ⟨sl3SymmBasis, fun i => ⟨isSymm_sl3SymmBasis i, trace_sl3SymmBasis i⟩, ?_⟩
  rw [alternatingTraceForm_sl3SymmBasis]
  norm_num

/-- Stabilized sharpness at $m = 3$ ($k = 5$) for all $N \ge 3$: there exist five traceless real
symmetric $N \times N$ matrices on which $\omega_{N, 5} \ne 0$
(`\label{thm:borel-stf-odd-sharpness}`). -/
theorem exists_traceless_symm_alternatingTraceForm_five_ne_zero_of_le {N : ℕ} (hN : 3 ≤ N) :
    ∃ X : Fin 5 → Matrix (Fin N) (Fin N) ℝ,
      (∀ i, (X i).IsSymm ∧ (X i).trace = 0) ∧ alternatingTraceForm ℝ N 5 X ≠ 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨fun i => upperLeftBlockLinearMap ℝ 3 M (sl3SymmBasis i), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact isSymm_upperLeftBlockLinearMap (isSymm_sl3SymmBasis i)
  · rw [trace_upperLeftBlockLinearMap, trace_sl3SymmBasis]
  · rw [alternatingTraceForm_upperLeftBlockLinearMap ℝ 3 M (by omega) sl3SymmBasis]
    rw [alternatingTraceForm_sl3SymmBasis]
    norm_num

end RealSymmetricParity

/-! ### Part C: Complex Hermitian tangent space, twist-normalized pairing, and Galois equivariance
-/

section ComplexHermitian

private lemma conjTranspose_list_prod {K : Type*} [CommRing K] [StarRing K] {N : ℕ}
    (L : List (Matrix (Fin N) (Fin N) K)) :
    L.prodᴴ = (L.reverse.map Matrix.conjTranspose).prod := by
  induction L with
  | nil =>
    simp
  | cons A tail ih =>
    rw [List.prod_cons, Matrix.conjTranspose_mul, ih, List.reverse_cons, List.map_append]
    simp

/-- Conjugate transpose of `orderedMatrixProd` reverses the factor order and conjugate-transposes
each factor (`\label{prop:borel-stf-hermitian-conjugate-symmetry}`). -/
theorem conjTranspose_orderedMatrixProd {K : Type*} [CommRing K] [StarRing K] (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) K) :
    (orderedMatrixProd K N k X)ᴴ =
      orderedMatrixProd K N k (fun i => (X (revPerm k i))ᴴ) := by
  rw [orderedMatrixProd_def, orderedMatrixProd_def, conjTranspose_list_prod]
  rw [list_ofFn_reverse_eq_revPerm, List.map_ofFn]
  rfl

/-- For complex Hermitian matrices, complex conjugation of the trace of an ordered product reverses
the factor order via `revPerm k` (`\label{prop:borel-stf-hermitian-conjugate-symmetry}`). -/
theorem star_trace_orderedMatrixProd_of_isHermitian (N k : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i).IsHermitian) :
    star (Matrix.trace (orderedMatrixProd ℂ N k X)) =
      Matrix.trace (orderedMatrixProd ℂ N k (X ∘ revPerm k)) := by
  rw [← Matrix.trace_conjTranspose, conjTranspose_orderedMatrixProd]
  congr 2
  ext i a b
  exact congr_fun (congr_fun (hX (revPerm k i)).eq a) b

/-- Conjugate-reversal symmetry on complex Hermitian matrices:
$\overline{\omega_{N, 2m-1}(X)} = (-1)^{m-1} \omega_{N, 2m-1}(X)$ for $m \ge 1$
(`\label{prop:borel-stf-hermitian-conjugate-symmetry}`). -/
theorem star_alternatingTraceForm_of_isHermitian (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i).IsHermitian) :
    star (alternatingTraceForm ℂ N (2 * m - 1) X) =
      (-1 : ℂ) ^ (m - 1) * alternatingTraceForm ℂ N (2 * m - 1) X := by
  rw [alternatingTraceForm_apply_mul, star_sum]
  have hsum :
      (∑ σ : Equiv.Perm (Fin (2 * m - 1)),
          star (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Matrix.trace (orderedMatrixProd ℂ N (2 * m - 1) (fun i => X (σ i))))) =
        ∑ σ : Equiv.Perm (Fin (2 * m - 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Matrix.trace
              (orderedMatrixProd ℂ N (2 * m - 1) (fun i => X ((σ * revPerm (2 * m - 1)) i))) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [star_mul', star_intCast]
    congr 1
    have hHerm : ∀ i, (X (σ i)).IsHermitian := fun i => hX (σ i)
    exact star_trace_orderedMatrixProd_of_isHermitian N (2 * m - 1) (fun i => X (σ i)) hHerm
  have hrhs :
      (∑ σ : Equiv.Perm (Fin (2 * m - 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Matrix.trace (orderedMatrixProd ℂ N (2 * m - 1) (fun i => X (σ i)))) =
        ∑ σ : Equiv.Perm (Fin (2 * m - 1)),
          ((Equiv.Perm.sign (σ * revPerm (2 * m - 1)) : ℤ) : ℂ) *
            Matrix.trace
              (orderedMatrixProd ℂ N (2 * m - 1) (fun i => X ((σ * revPerm (2 * m - 1)) i))) :=
    (Equiv.sum_comp (Equiv.mulRight (revPerm (2 * m - 1))) _).symm
  rw [hsum, hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set P : ℂ :=
    Matrix.trace (orderedMatrixProd ℂ N (2 * m - 1) (fun i => X ((σ * revPerm (2 * m - 1)) i)))
  simp only [map_mul, Units.val_mul, Int.cast_mul]
  rw [sign_revPerm_two_mul_sub_one hm]
  push_cast
  have hsq : ((-1 : ℂ) ^ (m - 1)) * ((-1 : ℂ) ^ (m - 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * P
      = (((-1 : ℂ) ^ (m - 1)) * ((-1 : ℂ) ^ (m - 1))) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * P) := by
        rw [hsq, one_mul]
    _ = (-1 : ℂ) ^ (m - 1) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (m - 1) * P) := by
        ring

/-- For odd $m$ and Hermitian matrices $X$, $\omega_{N, 2m-1}(X)$ is purely real ($\mathrm{Im} = 0$)
(`\label{prop:borel-stf-hermitian-conjugate-symmetry}`). -/
theorem im_alternatingTraceForm_eq_zero_of_odd_of_isHermitian (N : ℕ) {m : ℕ}
    (hodd : Odd m) (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ i, (X i).IsHermitian) :
    (alternatingTraceForm ℂ N (2 * m - 1) X).im = 0 := by
  obtain ⟨d, rfl⟩ := hodd
  have hm : 1 ≤ 2 * d + 1 := by omega
  have hstar := star_alternatingTraceForm_of_isHermitian N hm X hX
  have hpow : (-1 : ℂ) ^ (2 * d + 1 - 1) = 1 := by
    have hsub : 2 * d + 1 - 1 = 2 * d := by omega
    rw [hsub, pow_mul]
    norm_num
  rw [hpow, one_mul] at hstar
  have him := congr_arg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For even $m \ge 2$ and Hermitian matrices $X$, $\omega_{N, 2m-1}(X)$ is purely imaginary
($\mathrm{Re} = 0$) (`\label{prop:borel-stf-hermitian-conjugate-symmetry}`). -/
theorem re_alternatingTraceForm_eq_zero_of_even_of_isHermitian (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (heven : Even m) (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ i, (X i).IsHermitian) :
    (alternatingTraceForm ℂ N (2 * m - 1) X).re = 0 := by
  have hstar := star_alternatingTraceForm_of_isHermitian N hm X hX
  obtain ⟨r, rfl⟩ := heven
  have hr : 1 ≤ r := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hpow : (-1 : ℂ) ^ (d + 1 + (d + 1) - 1) = -1 := by
    have hsub : d + 1 + (d + 1) - 1 = 2 * d + 1 := by omega
    rw [hsub, pow_add, pow_mul]
    norm_num
  rw [hpow, neg_one_mul] at hstar
  have hre := congr_arg Complex.re hstar
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Borel's real-valued twist-normalized volume pairing
$\beta_{N, m}(X) = \mathrm{Re}(i^{-(m-1)} \omega_{N, 2m-1}(X))$
(`\label{def:borel-stf-hermitian-pairing}`). -/
@[expose]
noncomputable def borelHermitianPairing (N m : ℕ)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((Complex.I ^ (m - 1))⁻¹ * alternatingTraceForm ℂ N (2 * m - 1) X).re

/-- Definitional unfolding of `borelHermitianPairing`
(`\label{def:borel-stf-hermitian-pairing}`). -/
theorem borelHermitianPairing_def (N m : ℕ)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) :
    borelHermitianPairing N m X =
      ((Complex.I ^ (m - 1))⁻¹ * alternatingTraceForm ℂ N (2 * m - 1) X).re :=
  rfl

/-- Bundled $\mathbb{R}$-multilinear alternating form realizing `borelHermitianPairing`
(`\label{def:borel-stf-hermitian-pairing}`). -/
@[expose]
noncomputable def borelHermitianAlternatingMap (N m : ℕ) :
    AlternatingMap ℝ (Matrix (Fin N) (Fin N) ℂ) ℝ (Fin (2 * m - 1)) :=
  (Complex.reLm.comp (LinearMap.mulLeft ℝ ((Complex.I ^ (m - 1))⁻¹))).compAlternatingMap
    { (alternatingTraceForm ℂ N (2 * m - 1) :
        (Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) →ₘₗ[ℂ] ℂ).restrictScalars
          ℝ with
      toFun := alternatingTraceForm ℂ N (2 * m - 1)
      map_eq_zero_of_eq' := (alternatingTraceForm ℂ N (2 * m - 1)).map_eq_zero_of_eq }

/-- Evaluating `borelHermitianAlternatingMap` agrees definitionally with `borelHermitianPairing`
(`\label{thm:borel-stf-hermitian-equivariance}`). -/
@[simp]
theorem borelHermitianAlternatingMap_apply (N m : ℕ)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) :
    borelHermitianAlternatingMap N m X = borelHermitianPairing N m X :=
  rfl

/-- Swapping two distinct arguments negates `borelHermitianPairing`
(`\label{thm:borel-stf-hermitian-equivariance}`). -/
theorem borelHermitianPairing_swap (N m : ℕ)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) {i j : Fin (2 * m - 1)} (hij : i ≠ j) :
    borelHermitianPairing N m (X ∘ Equiv.swap i j) = -borelHermitianPairing N m X := by
  rw [← borelHermitianAlternatingMap_apply, ← borelHermitianAlternatingMap_apply]
  exact (borelHermitianAlternatingMap N m).map_swap X hij

private lemma star_inv_I_pow (n : ℕ) :
    star ((Complex.I ^ n)⁻¹) = (-1 : ℂ) ^ n * (Complex.I ^ n)⁻¹ := by
  rw [star_inv₀, star_pow, Complex.star_def, Complex.conj_I]
  have hneg : (-Complex.I) ^ n = (-1 : ℂ) ^ n * Complex.I ^ n := by
    rw [← mul_pow]
    simp
  rw [hneg, mul_inv]
  congr 1
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  exact inv_eq_of_mul_eq_one_right hsq

/-- Lossless twist recovery on Hermitian matrices: when $m \ge 1$ and each $X_j$ is Hermitian,
$\omega_{N, 2m-1}(X) = i^{m-1} \beta_{N, m}(X)$
(`\label{thm:borel-stf-hermitian-equivariance}`). -/
theorem alternatingTraceForm_eq_I_pow_mul_borelHermitianPairing (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i).IsHermitian) :
    alternatingTraceForm ℂ N (2 * m - 1) X =
      Complex.I ^ (m - 1) * (borelHermitianPairing N m X : ℂ) := by
  set z : ℂ := alternatingTraceForm ℂ N (2 * m - 1) X
  set w : ℂ := (Complex.I ^ (m - 1))⁻¹ * z
  have hstar_z : star z = (-1 : ℂ) ^ (m - 1) * z :=
    star_alternatingTraceForm_of_isHermitian N hm X hX
  have hstar_w : star w = w := by
    rw [show w = (Complex.I ^ (m - 1))⁻¹ * z from rfl, star_mul', star_inv_I_pow, hstar_z]
    have hsq : (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      ((-1 : ℂ) ^ (m - 1) * (Complex.I ^ (m - 1))⁻¹) * ((-1 : ℂ) ^ (m - 1) * z)
        = ((-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1)) * ((Complex.I ^ (m - 1))⁻¹ * z) := by
          ring
      _ = w := by
          rw [hsq, one_mul]
  have him_w : w.im = 0 := by
    have him := congr_arg Complex.im hstar_w
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hw_eq_re : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him_w
  have hI_ne : Complex.I ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) Complex.I_ne_zero
  calc
    z = Complex.I ^ (m - 1) * w := by
      rw [show w = (Complex.I ^ (m - 1))⁻¹ * z from rfl]
      rw [← mul_assoc, mul_inv_cancel₀ hI_ne, one_mul]
    _ = Complex.I ^ (m - 1) * (borelHermitianPairing N m X : ℂ) := by
      rw [borelHermitianPairing_def]
      exact congr_arg (Complex.I ^ (m - 1) * ·) hw_eq_re

/-- Unitary $\mathrm{U}(N)$-conjugation invariance of `borelHermitianPairing`
(`\label{thm:borel-stf-hermitian-equivariance}`). -/
theorem borelHermitianPairing_conj_unitaryGroup (N m : ℕ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) :
    borelHermitianPairing N m (fun i => U * X i * Uᴴ) = borelHermitianPairing N m X := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU
  let uGL : GL (Fin N) ℂ := ⟨U, Uᴴ, hU.2, hU.1⟩
  have hconj := alternatingTraceForm_conj_units ℂ N (2 * m - 1) uGL X
  simp only [borelHermitianPairing_def]
  congr 2

/-- Special unitary $\mathrm{SU}(N)$-conjugation invariance of `borelHermitianPairing`
(`\label{thm:borel-stf-hermitian-equivariance}`). -/
theorem borelHermitianPairing_conj_specialUnitaryGroup (N m : ℕ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) :
    borelHermitianPairing N m (fun i => U * X i * Uᴴ) = borelHermitianPairing N m X :=
  borelHermitianPairing_conj_unitaryGroup N m hU.1 X

/-- **Galois Complex-Conjugation Equivariance**: entrywise complex conjugation scales
`borelHermitianPairing` by $(-1)^{m-1}$ (`\label{thm:borel-stf-hermitian-equivariance}`). -/
theorem borelHermitianPairing_map_star (N m : ℕ)
    (X : Fin (2 * m - 1) → Matrix (Fin N) (Fin N) ℂ) :
    borelHermitianPairing N m (fun i => (X i).map star) =
      (-1 : ℝ) ^ (m - 1) * borelHermitianPairing N m X := by
  have hmap :
      alternatingTraceForm ℂ N (2 * m - 1) (fun i => (X i).map star) =
        star (alternatingTraceForm ℂ N (2 * m - 1) X) := by
    simpa [Complex.star_def] using
      (map_alternatingTraceForm (starRingEnd ℂ) N (2 * m - 1) X).symm
  rw [borelHermitianPairing_def, borelHermitianPairing_def, hmap]
  set z : ℂ := alternatingTraceForm ℂ N (2 * m - 1) X
  have hprod :
      (Complex.I ^ (m - 1))⁻¹ * star z =
        (-1 : ℂ) ^ (m - 1) * star ((Complex.I ^ (m - 1))⁻¹ * z) := by
    rw [star_mul', star_inv_I_pow]
    have hsq : (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (Complex.I ^ (m - 1))⁻¹ * star z
        = ((-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1)) * ((Complex.I ^ (m - 1))⁻¹ * star z) := by
          rw [hsq, one_mul]
      _ = (-1 : ℂ) ^ (m - 1) * (((-1 : ℂ) ^ (m - 1) * (Complex.I ^ (m - 1))⁻¹) * star z) := by
          ring
  rw [hprod]
  have hcast : ((-1 : ℂ) ^ (m - 1)) = (((-1 : ℝ) ^ (m - 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, ← Complex.real_smul, Complex.smul_re, Complex.star_def, Complex.conj_re]
  rfl

/-- First Pauli matrix $\sigma_1 = \begin{psmallmatrix} 0 & 1 \\ 1 & 0 \end{psmallmatrix}$
(`\label{thm:borel-stf-pauli-witness}`). -/
@[expose]
def pauliMatrix1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Second Pauli matrix $\sigma_2 = \begin{psmallmatrix} 0 & -i \\ i & 0 \end{psmallmatrix}$
(`\label{thm:borel-stf-pauli-witness}`). -/
@[expose]
def pauliMatrix2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

/-- Third Pauli matrix $\sigma_3 = \begin{psmallmatrix} 1 & 0 \\ 0 & -1 \end{psmallmatrix}$
(`\label{thm:borel-stf-pauli-witness}`). -/
@[expose]
def pauliMatrix3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- The $3$-element Pauli basis $(\sigma_1, \sigma_2, \sigma_3)$ of traceless $2 \times 2$
Hermitian matrices (`\label{thm:borel-stf-pauli-witness}`). -/
@[expose]
def pauliBasis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![pauliMatrix1, pauliMatrix2, pauliMatrix3]

/-- Every Pauli matrix in `pauliBasis` is Hermitian (`\label{thm:borel-stf-pauli-witness}`). -/
theorem isHermitian_pauliBasis (j : Fin 3) : (pauliBasis j).IsHermitian := by
  fin_cases j
  · ext a b
    fin_cases a
    · fin_cases b
      · simp [pauliBasis, pauliMatrix1]
      · simp [pauliBasis, pauliMatrix1]
    · fin_cases b
      · simp [pauliBasis, pauliMatrix1]
      · simp [pauliBasis, pauliMatrix1]
  · ext a b
    fin_cases a
    · fin_cases b
      · simp [pauliBasis, pauliMatrix2]
      · simp [pauliBasis, pauliMatrix2]
    · fin_cases b
      · simp [pauliBasis, pauliMatrix2]
      · simp [pauliBasis, pauliMatrix2]
  · ext a b
    fin_cases a
    · fin_cases b
      · simp [pauliBasis, pauliMatrix3]
      · simp [pauliBasis, pauliMatrix3]
    · fin_cases b
      · simp [pauliBasis, pauliMatrix3]
      · simp [pauliBasis, pauliMatrix3]

/-- Every Pauli matrix in `pauliBasis` has trace zero (`\label{thm:borel-stf-pauli-witness}`). -/
theorem trace_pauliBasis (j : Fin 3) : (pauliBasis j).trace = 0 := by
  fin_cases j
  · simp [pauliBasis, pauliMatrix1, Matrix.trace, Fin.sum_univ_two]
  · simp [pauliBasis, pauliMatrix2, Matrix.trace, Fin.sum_univ_two]
  · simp [pauliBasis, pauliMatrix3, Matrix.trace, Fin.sum_univ_two]

/-- Exact evaluation $\omega_{2, 3}(\sigma_1, \sigma_2, \sigma_3) = 12 i$ on the Pauli matrices
(`\label{thm:borel-stf-pauli-witness}`). -/
theorem alternatingTraceForm_pauliBasis :
    alternatingTraceForm ℂ 2 3 pauliBasis = 12 * Complex.I := by
  rw [alternatingTraceForm_apply_mul]
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_three]
  simp only [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fintype.sum_unique, Equiv.Perm.decomposeFin.symm_sign]
  simp only [orderedMatrixProd_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_def]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, reduceIte,
    one_ne_zero, Fin.reduceEq, Units.val_mul, Units.val_one, Units.val_neg]
  simp [pauliBasis, pauliMatrix1, pauliMatrix2, pauliMatrix3, Matrix.trace, Fin.sum_univ_two]
  ring_nf

/-- Exact evaluation $\beta_{2, 2}(\sigma_1, \sigma_2, \sigma_3) = 12$ of Borel's Hermitian pairing
at even $m = 2$ (`\label{thm:borel-stf-pauli-witness}`). -/
theorem borelHermitianPairing_pauliBasis :
    borelHermitianPairing 2 2 pauliBasis = 12 := by
  rw [borelHermitianPairing_def]
  change ((Complex.I ^ 1)⁻¹ * alternatingTraceForm ℂ 2 3 pauliBasis).re = 12
  rw [alternatingTraceForm_pauliBasis, pow_one]
  have hmul : Complex.I⁻¹ * (12 * Complex.I) = (12 : ℂ) := by
    rw [mul_left_comm, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
  rw [hmul]
  norm_num

/-- Nonvanishing of Borel's Hermitian pairing on the Pauli basis at $m = 2$
(`\label{thm:borel-stf-pauli-witness}`). -/
theorem borelHermitianPairing_pauliBasis_ne_zero :
    borelHermitianPairing 2 2 pauliBasis ≠ 0 := by
  rw [borelHermitianPairing_pauliBasis]
  norm_num

/-- Stabilized nonvanishing at even $m = 2$ ($k = 3$) for all $N \ge 2$: there exist three
traceless Hermitian $N \times N$ matrices on which $\beta_{N, 2} \ne 0$
(`\label{thm:borel-stf-pauli-witness}`). -/
theorem exists_traceless_hermitian_borelHermitianPairing_two_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    ∃ X : Fin 3 → Matrix (Fin N) (Fin N) ℂ,
      (∀ j, (X j).IsHermitian ∧ (X j).trace = 0) ∧ borelHermitianPairing N 2 X ≠ 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨fun j => upperLeftBlockLinearMap ℂ 2 M (pauliBasis j), fun j => ⟨?_, ?_⟩, ?_⟩
  · exact isHermitian_upperLeftBlockLinearMap (isHermitian_pauliBasis j)
  · rw [trace_upperLeftBlockLinearMap, trace_pauliBasis]
  · rw [borelHermitianPairing_def]
    change ((Complex.I ^ (2 - 1))⁻¹ *
      alternatingTraceForm ℂ (2 + M) 3
        (fun j => upperLeftBlockLinearMap ℂ 2 M (pauliBasis j))).re ≠ 0
    rw [alternatingTraceForm_upperLeftBlockLinearMap ℂ 2 M (by omega) pauliBasis]
    exact borelHermitianPairing_pauliBasis_ne_zero

end ComplexHermitian

end PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
