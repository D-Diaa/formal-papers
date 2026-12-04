/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Nowhere-Zero Matrix Images and the Alon–Jaeger–Tarsi Conjecture

Foundational theory of nowhere-zero vectors, nowhere-zero matrix images over semirings, row/column
reindexing and ring-isomorphism symmetries, unconditional diagonal and low-dimensional base cases,
the Alon–Jaeger–Tarsi property and canonical open conjecture over fields of extended cardinality at
least `4`, and sharpness counterexamples over `ZMod 2` and `ZMod 3`.

## Main definitions

* `PaperLib.Pi.IsNowhereZero`: nowhere-zero vectors in `J → R`.
* `PaperLib.Matrix.HasNowhereZeroImage`: matrices admitting a nowhere-zero input vector whose
  matrix-vector product is also nowhere-zero.
* `PaperLib.Matrix.AlonJaegerTarsiPropertyInDim`, `PaperLib.Matrix.AlonJaegerTarsiProperty`,
  `PaperLib.Matrix.AlonJaegerTarsiConjecture`: the Alon–Jaeger–Tarsi property in dimension `n`,
  the global property across all dimensions, and the Alon–Jaeger–Tarsi conjecture for fields `F`
  with `4 ≤ ENat.card F`.
* `PaperLib.Matrix.smallFieldCounterexampleTwo`,
  `PaperLib.Matrix.smallFieldCounterexampleThree`: explicit `2 × 2` nonsingular counterexample
  matrices over `ZMod 2` and `ZMod 3`.

## Main results

* `PaperLib.Pi.isNowhereZero_of_isEmpty`, `PaperLib.Pi.isNowhereZero_const_iff`,
  `PaperLib.Pi.isNowhereZero_const_one`, `PaperLib.Pi.isNowhereZero_comp_equiv`,
  `PaperLib.Pi.isNowhereZero_map_ringEquiv`: basic API and index/ring-isomorphism invariance of
  nowhere-zero vectors.
* `PaperLib.Matrix.hasNowhereZeroImage_iff_isNowhereZero`,
  `PaperLib.Matrix.mulVec_submatrix_equiv`,
  `PaperLib.Matrix.hasNowhereZeroImage_submatrix_equiv`,
  `PaperLib.Matrix.mulVec_map_ringEquiv`,
  `PaperLib.Matrix.hasNowhereZeroImage_map_ringEquiv`: characterization, reindexing invariance,
  and semiring-isomorphism invariance of nowhere-zero matrix images.
* `PaperLib.Matrix.hasNowhereZeroImage_diagonal_of_forall_ne_zero`,
  `PaperLib.Matrix.hasNowhereZeroImage_diagonal_of_det_ne_zero`,
  `PaperLib.Matrix.hasNowhereZeroImage_diagonal_of_isUnit`,
  `PaperLib.Matrix.hasNowhereZeroImage_one`,
  `PaperLib.Matrix.hasNowhereZeroImage_of_isEmpty`,
  `PaperLib.Matrix.hasNowhereZeroImage_fin_one_iff_nontrivial`,
  `PaperLib.Matrix.hasNowhereZeroImage_fin_one_of_det_ne_zero`: diagonal, identity, empty, and
  `1 × 1` unconditional base cases.
* `PaperLib.Matrix.not_alonJaegerTarsiPropertyInDim_zmod_two`,
  `PaperLib.Matrix.not_alonJaegerTarsiPropertyInDim_zmod_three`,
  `PaperLib.Matrix.not_alonJaegerTarsiPropertyInDim_of_enatCard_lt_four`,
  `PaperLib.Matrix.not_alonJaegerTarsiProperty_of_enatCard_lt_four`: sharpness of the
  `4 ≤ ENat.card F` bound in every dimension `n ≥ 2`.

## References

* N. Alon and M. Tarsi, *A nowhere-zero point in linear mappings*, Combinatorica **9** (1989),
  393–395, DOI `10.1007/bf02125351`.
* N. Alon and M. Tarsi, *Colorings and orientations of graphs*, Combinatorica **12** (1992),
  125–134, DOI `10.1007/bf01204715`.
* F. Jaeger, N. Linial, C. Payan, and M. Tarsi, *Group connectivity of graphs — a nonhomogeneous
  analogue of nowhere-zero flow properties*, J. Combin. Theory Ser. B **56** (1992), 165–182,
  DOI `10.1016/0095-8956(92)90016-q`.
* P. D. Seymour, *Nowhere-zero 6-flows*, J. Combin. Theory Ser. B **30** (1981), 130–135,
  DOI `10.1016/0095-8956(81)90058-7`.
* J. Oxley, *Matroid Theory*, Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  DOI `10.1017/cbo9780511755149`.
-/

public section

/-! ### Nowhere-Zero Vectors -/

namespace PaperLib.Pi

/-- A vector `x : J → R` is nowhere-zero if every coordinate `x j` is nonzero. -/
def IsNowhereZero {J R : Type*} [Zero R] (x : J → R) : Prop :=
  ∀ j, x j ≠ 0

lemma isNowhereZero_def {J R : Type*} [Zero R] (x : J → R) :
    IsNowhereZero x = (∀ j, x j ≠ 0) :=
  (rfl)

@[grind =]
theorem isNowhereZero_iff {J R : Type*} [Zero R] {x : J → R} :
    IsNowhereZero x ↔ ∀ j, x j ≠ 0 :=
  Iff.rfl

/-- Every vector indexed by an empty type is vacuously nowhere-zero. -/
@[simp]
theorem isNowhereZero_of_isEmpty {J R : Type*} [IsEmpty J] [Zero R] (x : J → R) :
    IsNowhereZero x :=
  fun j ↦ IsEmpty.elim ‹IsEmpty J› j

/-- On a nonempty index type, a constant vector is nowhere-zero if and only if its value is
nonzero. -/
@[simp]
theorem isNowhereZero_const_iff {J R : Type*} [Nonempty J] [Zero R] {c : R} :
    IsNowhereZero (fun _ : J ↦ c) ↔ c ≠ 0 :=
  ⟨fun h ↦ h (Classical.arbitrary J), fun hc _ ↦ hc⟩

/-- When `1 ≠ 0` in `R`, the all-ones vector on any index type `J` is nowhere-zero. -/
theorem isNowhereZero_const_one (J : Type*) {R : Type*} [Zero R] [One R] [NeZero (1 : R)] :
    IsNowhereZero (fun _ : J ↦ (1 : R)) :=
  fun _ ↦ one_ne_zero

/-- Precomposing a vector with an index equivalence preserves `PaperLib.Pi.IsNowhereZero`. -/
@[simp]
theorem isNowhereZero_comp_equiv {J J' R : Type*} [Zero R] (τ : J' ≃ J) {x : J → R} :
    IsNowhereZero (x ∘ τ) ↔ IsNowhereZero x :=
  ⟨fun h j ↦ by simpa using h (τ.symm j), fun h j' ↦ h (τ j')⟩

/-- Applying a semiring isomorphism entrywise preserves `PaperLib.Pi.IsNowhereZero`. -/
@[simp]
theorem isNowhereZero_map_ringEquiv {J R S : Type*} [Semiring R] [Semiring S] (φ : R ≃+* S)
    {x : J → R} :
    IsNowhereZero (fun j ↦ φ (x j)) ↔ IsNowhereZero x :=
  forall_congr' fun _ ↦ map_ne_zero_iff φ φ.injective

end PaperLib.Pi

/-! ### Nowhere-Zero Matrix Images -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- A matrix `M : Matrix I J R` has a nowhere-zero image if there exists a nowhere-zero vector
`x : J → R` whose matrix-vector product `M.mulVec x : I → R` is also nowhere-zero. -/
def HasNowhereZeroImage {I J R : Type*} [Fintype J] [Semiring R] (M : Matrix I J R) : Prop :=
  ∃ x : J → R, (∀ j, x j ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0)

lemma hasNowhereZeroImage_def {I J R : Type*} [Fintype J] [Semiring R] (M : Matrix I J R) :
    HasNowhereZeroImage M = (∃ x : J → R, (∀ j, x j ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0)) :=
  (rfl)

@[grind =]
theorem hasNowhereZeroImage_iff {I J R : Type*} [Fintype J] [Semiring R] {M : Matrix I J R} :
    HasNowhereZeroImage M ↔ ∃ x : J → R, (∀ j, x j ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0) :=
  Iff.rfl

/-- Characterization of `PaperLib.Matrix.HasNowhereZeroImage` in terms of
`PaperLib.Pi.IsNowhereZero`. -/
theorem hasNowhereZeroImage_iff_isNowhereZero {I J R : Type*} [Fintype J] [Semiring R]
    {M : Matrix I J R} :
    HasNowhereZeroImage M ↔
      ∃ x : J → R, PaperLib.Pi.IsNowhereZero x ∧ PaperLib.Pi.IsNowhereZero (M.mulVec x) :=
  Iff.rfl

/-! ### Symmetries and Unconditional Base Cases -/

/-- Reindexing rows by `σ : I' ≃ I` and columns by `τ : J' ≃ J` intertwines `Matrix.mulVec` with
precomposition along `τ` and `σ`. -/
theorem mulVec_submatrix_equiv {I I' J J' R : Type*} [Fintype J] [Fintype J'] [Semiring R]
    (M : Matrix I J R) (σ : I' ≃ I) (τ : J' ≃ J) (x : J → R) :
    (M.submatrix σ τ).mulVec (x ∘ τ) = M.mulVec x ∘ σ := by
  ext i'
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  exact τ.sum_comp (fun j ↦ M (σ i') j * x j)

/-- Reindexing rows and columns along equivalences preserves
`PaperLib.Matrix.HasNowhereZeroImage`. -/
@[simp]
theorem hasNowhereZeroImage_submatrix_equiv {I I' J J' R : Type*} [Fintype J] [Fintype J']
    [Semiring R] (M : Matrix I J R) (σ : I' ≃ I) (τ : J' ≃ J) :
    HasNowhereZeroImage (M.submatrix σ τ) ↔ HasNowhereZeroImage M := by
  refine ⟨fun ⟨y, hy, hMy⟩ ↦ ⟨y ∘ τ.symm, fun j ↦ hy (τ.symm j), fun i ↦ ?_⟩,
    fun ⟨x, hx, hMx⟩ ↦ ⟨x ∘ τ, fun j' ↦ hx (τ j'), fun i' ↦ ?_⟩⟩
  · have hsub := mulVec_submatrix_equiv M σ τ (y ∘ τ.symm)
    have hcomp : (y ∘ τ.symm) ∘ τ = y := funext fun j' ↦ by simp
    rw [hcomp] at hsub
    have hi := hMy (σ.symm i)
    rwa [hsub, Function.comp_apply, σ.apply_symm_apply] at hi
  · rw [mulVec_submatrix_equiv]
    exact hMx (σ i')

/-- Mapping matrix and vector entries by a semiring isomorphism commutes with `Matrix.mulVec`. -/
theorem mulVec_map_ringEquiv {I J R S : Type*} [Fintype J] [Semiring R] [Semiring S]
    (M : Matrix I J R) (φ : R ≃+* S) (x : J → R) :
    (M.map φ).mulVec (fun j ↦ φ (x j)) = fun i ↦ φ (M.mulVec x i) := by
  ext i
  simp [mulVec, dotProduct, map_sum, map_mul]

/-- Mapping a matrix entrywise along a semiring isomorphism preserves
`PaperLib.Matrix.HasNowhereZeroImage`. -/
@[simp]
theorem hasNowhereZeroImage_map_ringEquiv {I J R S : Type*} [Fintype J] [Semiring R] [Semiring S]
    (M : Matrix I J R) (φ : R ≃+* S) :
    HasNowhereZeroImage (M.map φ) ↔ HasNowhereZeroImage M := by
  refine ⟨fun ⟨y, hy, hMy⟩ ↦ ⟨fun j ↦ φ.symm (y j),
      fun j ↦ (map_ne_zero_iff φ.symm φ.symm.injective).mpr (hy j), fun i ↦ ?_⟩,
    fun ⟨x, hx, hMx⟩ ↦ ⟨fun j ↦ φ (x j),
      fun j ↦ (map_ne_zero_iff φ φ.injective).mpr (hx j), fun i ↦ ?_⟩⟩
  · have hmap : (M.map φ).map φ.symm = M := by ext r c; simp
    have hm := congr_fun (mulVec_map_ringEquiv (M.map φ) φ.symm y) i
    rw [hmap] at hm
    exact hm ▸ (map_ne_zero_iff φ.symm φ.symm.injective).mpr (hMy i)
  · rw [mulVec_map_ringEquiv]
    exact (map_ne_zero_iff φ φ.injective).mpr (hMx i)

/-- Over a nontrivial semiring, every diagonal matrix with all diagonal entries nonzero has a
nowhere-zero image, witnessed by the all-ones vector. -/
theorem hasNowhereZeroImage_diagonal_of_forall_ne_zero {J R : Type*} [Fintype J] [DecidableEq J]
    [Semiring R] [Nontrivial R] {d : J → R} (hd : ∀ j, d j ≠ 0) :
    HasNowhereZeroImage (_root_.Matrix.diagonal d) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun i ↦ ?_⟩
  simpa [mulVec_diagonal] using hd i

/-- Over a commutative ring, every diagonal matrix with nonzero determinant has a nowhere-zero
image. -/
theorem hasNowhereZeroImage_diagonal_of_det_ne_zero {J R : Type*} [Fintype J] [DecidableEq J]
    [CommRing R] {d : J → R} (hdet : (_root_.Matrix.diagonal d).det ≠ 0) :
    HasNowhereZeroImage (_root_.Matrix.diagonal d) := by
  have hnt : Nontrivial R := ⟨⟨(_root_.Matrix.diagonal d).det, 0, hdet⟩⟩
  rw [det_diagonal] at hdet
  exact hasNowhereZeroImage_diagonal_of_forall_ne_zero fun j hdj ↦
    hdet (Finset.prod_eq_zero (Finset.mem_univ j) hdj)

/-- Over a nontrivial commutative ring, every invertible diagonal matrix has a nowhere-zero
image. -/
theorem hasNowhereZeroImage_diagonal_of_isUnit {J R : Type*} [Fintype J] [DecidableEq J]
    [CommRing R] [Nontrivial R] {d : J → R} (h : IsUnit (_root_.Matrix.diagonal d)) :
    HasNowhereZeroImage (_root_.Matrix.diagonal d) :=
  hasNowhereZeroImage_diagonal_of_det_ne_zero ((isUnit_iff_isUnit_det _).mp h).ne_zero

/-- Over a nontrivial semiring, the identity matrix on any finite index type has a nowhere-zero
image. -/
@[simp]
theorem hasNowhereZeroImage_one (J R : Type*) [Fintype J] [DecidableEq J] [Semiring R]
    [Nontrivial R] : HasNowhereZeroImage (1 : Matrix J J R) := by
  rw [← diagonal_one]
  exact hasNowhereZeroImage_diagonal_of_forall_ne_zero fun _ ↦ one_ne_zero

/-- Any matrix indexed by empty row and column types has a nowhere-zero image. -/
@[simp]
theorem hasNowhereZeroImage_of_isEmpty {I J R : Type*} [IsEmpty I] [IsEmpty J] [Fintype J]
    [Semiring R] (M : Matrix I J R) : HasNowhereZeroImage M :=
  ⟨IsEmpty.elim ‹IsEmpty J›, fun j ↦ IsEmpty.elim ‹IsEmpty J› j,
    fun i ↦ IsEmpty.elim ‹IsEmpty I› i⟩

/-- Over a commutative ring `R`, an invertible `1 × 1` matrix has a nowhere-zero image if and only
if `R` is nontrivial. -/
theorem hasNowhereZeroImage_fin_one_iff_nontrivial {R : Type*} [CommRing R]
    {M : Matrix (Fin 1) (Fin 1) R} (hM : IsUnit M) :
    HasNowhereZeroImage M ↔ Nontrivial R := by
  refine ⟨fun ⟨x, hx, _⟩ ↦ ⟨⟨x 0, 0, hx 0⟩⟩, fun _ ↦ ?_⟩
  have hdet : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hM).ne_zero
  rw [det_fin_one] at hdet
  refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun i ↦ ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simpa [mulVec, dotProduct] using hdet

/-- Over any field, every nonsingular `1 × 1` matrix has a nowhere-zero image. -/
theorem hasNowhereZeroImage_fin_one_of_det_ne_zero {F : Type*} [Field F]
    {M : Matrix (Fin 1) (Fin 1) F} (hM : M.det ≠ 0) :
    HasNowhereZeroImage M :=
  (hasNowhereZeroImage_fin_one_iff_nontrivial
    ((isUnit_iff_isUnit_det M).mpr hM.isUnit)).mpr inferInstance

/-! ### The Alon–Jaeger–Tarsi Property and Conjecture -/

/-- A field `F` satisfies the Alon–Jaeger–Tarsi property in dimension `n` if every nonsingular
`n × n` matrix over `F` admits a nowhere-zero image. -/
def AlonJaegerTarsiPropertyInDim (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) F, M.det ≠ 0 → HasNowhereZeroImage M

lemma alonJaegerTarsiPropertyInDim_def (F : Type*) [Field F] (n : ℕ) :
    AlonJaegerTarsiPropertyInDim F n =
      (∀ M : Matrix (Fin n) (Fin n) F, M.det ≠ 0 → HasNowhereZeroImage M) :=
  (rfl)

@[grind =]
theorem alonJaegerTarsiPropertyInDim_iff {F : Type*} [Field F] {n : ℕ} :
    AlonJaegerTarsiPropertyInDim F n ↔
      ∀ M : Matrix (Fin n) (Fin n) F, M.det ≠ 0 → HasNowhereZeroImage M :=
  Iff.rfl

/-- Equivalence of `PaperLib.Matrix.AlonJaegerTarsiPropertyInDim` with the `IsUnit` formulation of
matrix invertibility. -/
theorem alonJaegerTarsiPropertyInDim_iff_isUnit {F : Type*} [Field F] {n : ℕ} :
    AlonJaegerTarsiPropertyInDim F n ↔
      ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M → HasNowhereZeroImage M :=
  forall_congr' fun M ↦ imp_congr_left
    ((isUnit_iff_isUnit_det M).trans isUnit_iff_ne_zero).symm

/-- Reindexing characterization of `PaperLib.Matrix.AlonJaegerTarsiPropertyInDim` over an arbitrary
finite index type `ι` in dimension `Fintype.card ι`. -/
theorem alonJaegerTarsiPropertyInDim_iff_fintype {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    AlonJaegerTarsiPropertyInDim F (Fintype.card ι) ↔
      ∀ M : Matrix ι ι F, M.det ≠ 0 → HasNowhereZeroImage M := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · have hdet : (M.submatrix e.symm e.symm).det ≠ 0 := by
      rwa [det_submatrix_equiv_self]
    exact (hasNowhereZeroImage_submatrix_equiv M e.symm e.symm).mp (h _ hdet)
  · have hdet : (M.submatrix e e).det ≠ 0 := by
      rwa [det_submatrix_equiv_self]
    exact (hasNowhereZeroImage_submatrix_equiv M e e).mp (h _ hdet)

/-- Field isomorphism invariance of `PaperLib.Matrix.AlonJaegerTarsiPropertyInDim`. -/
theorem alonJaegerTarsiPropertyInDim_congr {F K : Type*} [Field F] [Field K] (φ : F ≃+* K)
    {n : ℕ} :
    AlonJaegerTarsiPropertyInDim F n ↔ AlonJaegerTarsiPropertyInDim K n := by
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · have hdet_eq : φ.symm M.det = (M.map φ.symm).det := by
      simpa [RingHom.mapMatrix_apply] using φ.symm.toRingHom.map_det M
    have hdet : (M.map φ.symm).det ≠ 0 :=
      hdet_eq ▸ (map_ne_zero_iff φ.symm φ.symm.injective).mpr hM
    exact (hasNowhereZeroImage_map_ringEquiv M φ.symm).mp (h _ hdet)
  · have hdet_eq : φ M.det = (M.map φ).det := by
      simpa [RingHom.mapMatrix_apply] using φ.toRingHom.map_det M
    have hdet : (M.map φ).det ≠ 0 :=
      hdet_eq ▸ (map_ne_zero_iff φ φ.injective).mpr hM
    exact (hasNowhereZeroImage_map_ringEquiv M φ).mp (h _ hdet)

/-- Every field satisfies the Alon–Jaeger–Tarsi property in dimension `0`. -/
@[simp]
theorem alonJaegerTarsiPropertyInDim_zero (F : Type*) [Field F] :
    AlonJaegerTarsiPropertyInDim F 0 :=
  fun M _ ↦ hasNowhereZeroImage_of_isEmpty M

/-- Every field satisfies the Alon–Jaeger–Tarsi property in dimension `1`. -/
@[simp]
theorem alonJaegerTarsiPropertyInDim_one (F : Type*) [Field F] :
    AlonJaegerTarsiPropertyInDim F 1 :=
  fun _ hM ↦ hasNowhereZeroImage_fin_one_of_det_ne_zero hM

/-- A field `F` satisfies the Alon–Jaeger–Tarsi property if it satisfies
`PaperLib.Matrix.AlonJaegerTarsiPropertyInDim F n` for every dimension `n : ℕ`. -/
def AlonJaegerTarsiProperty (F : Type*) [Field F] : Prop :=
  ∀ n : ℕ, AlonJaegerTarsiPropertyInDim F n

lemma alonJaegerTarsiProperty_def (F : Type*) [Field F] :
    AlonJaegerTarsiProperty F = (∀ n : ℕ, AlonJaegerTarsiPropertyInDim F n) :=
  (rfl)

@[grind =]
theorem alonJaegerTarsiProperty_iff {F : Type*} [Field F] :
    AlonJaegerTarsiProperty F ↔ ∀ n : ℕ, AlonJaegerTarsiPropertyInDim F n :=
  Iff.rfl

/-- Field isomorphism invariance of `PaperLib.Matrix.AlonJaegerTarsiProperty`. -/
theorem alonJaegerTarsiProperty_congr {F K : Type*} [Field F] [Field K] (φ : F ≃+* K) :
    AlonJaegerTarsiProperty F ↔ AlonJaegerTarsiProperty K :=
  forall_congr' fun _ ↦ alonJaegerTarsiPropertyInDim_congr φ

/-- **The Alon–Jaeger–Tarsi Conjecture**: every field `F` of extended cardinality
`4 ≤ ENat.card F` (including every infinite field and every finite field of order at least `4`)
satisfies `PaperLib.Matrix.AlonJaegerTarsiProperty`, i.e., for every `n : ℕ` and every nonsingular
matrix `M : Matrix (Fin n) (Fin n) F`, there exists a nowhere-zero vector `x : Fin n → F` whose
image `M.mulVec x` is also nowhere-zero.

First conjectured for prime fields of order at least `5` in matroid and coding-theoretic language
by F. Jaeger (1982; see F. Jaeger, "Nowhere-zero flow problems," in *Selected Topics in Graph
Theory*, Vol. 3, Academic Press, 1988, pp. 71–95), and independently formulated for all fields of
cardinality at least `4` (and proved for all proper prime-power finite fields) by N. Alon and
M. Tarsi, "A nowhere-zero point in linear mappings," *Combinatorica* 9(4) (1989), 393–395. -/
def AlonJaegerTarsiConjecture : Prop :=
  ∀ (F : Type) [Field F], 4 ≤ ENat.card F → AlonJaegerTarsiProperty F

lemma alonJaegerTarsiConjecture_def :
    AlonJaegerTarsiConjecture =
      (∀ (F : Type) [Field F], 4 ≤ ENat.card F → AlonJaegerTarsiProperty F) :=
  (rfl)

theorem alonJaegerTarsiConjecture_iff :
    AlonJaegerTarsiConjecture ↔
      ∀ (F : Type) [Field F], 4 ≤ ENat.card F → AlonJaegerTarsiProperty F :=
  Iff.rfl

/-! ### Sharpness Counterexamples over `ZMod 2` and `ZMod 3` -/

/-- The `2 × 2` nonsingular matrix `[[1, 1], [0, 1]]` over `ZMod 2`, which admits no nowhere-zero
image. -/
def smallFieldCounterexampleTwo : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1

lemma smallFieldCounterexampleTwo_def :
    smallFieldCounterexampleTwo =
      _root_.Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 0 then (0 : ZMod 2) else 1 :=
  (rfl)

@[simp, grind =]
theorem smallFieldCounterexampleTwo_apply (i j : Fin 2) :
    smallFieldCounterexampleTwo i j = if i = 1 ∧ j = 0 then 0 else 1 :=
  (rfl)

/-- The counterexample matrix `PaperLib.Matrix.smallFieldCounterexampleTwo` over `ZMod 2` has
determinant `1`. -/
theorem det_smallFieldCounterexampleTwo : smallFieldCounterexampleTwo.det = 1 := by
  rw [det_fin_two, smallFieldCounterexampleTwo_apply, smallFieldCounterexampleTwo_apply,
    smallFieldCounterexampleTwo_apply, smallFieldCounterexampleTwo_apply]
  decide

/-- The nonsingular matrix `PaperLib.Matrix.smallFieldCounterexampleTwo` over `ZMod 2` has no
nowhere-zero image. -/
theorem not_hasNowhereZeroImage_smallFieldCounterexampleTwo :
    ¬ HasNowhereZeroImage smallFieldCounterexampleTwo := by
  rintro ⟨x, hx, hMx⟩
  have hz2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hx0 : x 0 = 1 := hz2 (x 0) (hx 0)
  have hx1 : x 1 = 1 := hz2 (x 1) (hx 1)
  have hM0 : smallFieldCounterexampleTwo.mulVec x 0 ≠ 0 := hMx 0
  rw [mulVec, dotProduct, Fin.sum_univ_two, hx0, hx1,
    smallFieldCounterexampleTwo_apply, smallFieldCounterexampleTwo_apply] at hM0
  exact hM0 (by decide)

/-- The `2 × 2` nonsingular matrix `[[1, 1], [1, 2]]` over `ZMod 3`, which admits no nowhere-zero
image. -/
def smallFieldCounterexampleThree : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1

lemma smallFieldCounterexampleThree_def :
    smallFieldCounterexampleThree =
      _root_.Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 1 then (2 : ZMod 3) else 1 :=
  (rfl)

@[simp, grind =]
theorem smallFieldCounterexampleThree_apply (i j : Fin 2) :
    smallFieldCounterexampleThree i j = if i = 1 ∧ j = 1 then 2 else 1 :=
  (rfl)

/-- The counterexample matrix `PaperLib.Matrix.smallFieldCounterexampleThree` over `ZMod 3` has
determinant `1`. -/
theorem det_smallFieldCounterexampleThree : smallFieldCounterexampleThree.det = 1 := by
  rw [det_fin_two, smallFieldCounterexampleThree_apply, smallFieldCounterexampleThree_apply,
    smallFieldCounterexampleThree_apply, smallFieldCounterexampleThree_apply]
  decide

/-- The nonsingular matrix `PaperLib.Matrix.smallFieldCounterexampleThree` over `ZMod 3` has no
nowhere-zero image. -/
theorem not_hasNowhereZeroImage_smallFieldCounterexampleThree :
    ¬ HasNowhereZeroImage smallFieldCounterexampleThree := by
  rintro ⟨x, hx, hMx⟩
  have hz3 : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
  have hM0 : smallFieldCounterexampleThree.mulVec x 0 ≠ 0 := hMx 0
  have hM1 : smallFieldCounterexampleThree.mulVec x 1 ≠ 0 := hMx 1
  rw [mulVec, dotProduct, Fin.sum_univ_two,
    smallFieldCounterexampleThree_apply, smallFieldCounterexampleThree_apply] at hM0 hM1
  rcases hz3 (x 0) (hx 0) with h0 | h0 <;> rcases hz3 (x 1) (hx 1) with h1 | h1 <;>
    rw [h0, h1] at hM0 hM1
  · exact hM1 (by decide)
  · exact hM0 (by decide)
  · exact hM0 (by decide)
  · exact hM1 (by decide)

private theorem not_alonJaegerTarsiPropertyInDim_of_fin_two {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hAdet : A.det ≠ 0) (hA : ¬ HasNowhereZeroImage A)
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ AlonJaegerTarsiPropertyInDim F n := by
  have hcard : Fintype.card (Fin 2 ⊕ Fin (n - 2)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← hcard, alonJaegerTarsiPropertyInDim_iff_fintype]
  intro h
  let B : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) F :=
    _root_.Matrix.fromBlocks A 0 0 1
  have hBdet : B.det ≠ 0 := by
    simpa [B, det_fromBlocks_zero₂₁] using hAdet
  obtain ⟨x, hx, hBx⟩ := h B hBdet
  refine hA ⟨fun j ↦ x (Sum.inl j), fun j ↦ hx (Sum.inl j), fun i ↦ ?_⟩
  have hi : B.mulVec x (Sum.inl i) ≠ 0 := hBx (Sum.inl i)
  simpa [B, mulVec, dotProduct] using hi

/-- Over `ZMod 2`, the Alon–Jaeger–Tarsi property fails in every dimension `n ≥ 2`. -/
theorem not_alonJaegerTarsiPropertyInDim_zmod_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ AlonJaegerTarsiPropertyInDim (ZMod 2) n :=
  not_alonJaegerTarsiPropertyInDim_of_fin_two
    (by rw [det_smallFieldCounterexampleTwo]; exact one_ne_zero)
    not_hasNowhereZeroImage_smallFieldCounterexampleTwo hn

/-- Over `ZMod 3`, the Alon–Jaeger–Tarsi property fails in every dimension `n ≥ 2`. -/
theorem not_alonJaegerTarsiPropertyInDim_zmod_three {n : ℕ} (hn : 2 ≤ n) :
    ¬ AlonJaegerTarsiPropertyInDim (ZMod 3) n :=
  not_alonJaegerTarsiPropertyInDim_of_fin_two
    (by rw [det_smallFieldCounterexampleThree]; exact one_ne_zero)
    not_hasNowhereZeroImage_smallFieldCounterexampleThree hn

/-- Every field `F` with `ENat.card F < 4` fails the Alon–Jaeger–Tarsi property in every dimension
`n ≥ 2`. -/
theorem not_alonJaegerTarsiPropertyInDim_of_enatCard_lt_four {F : Type*} [Field F]
    (hcard : ENat.card F < 4) {n : ℕ} (hn : 2 ≤ n) :
    ¬ AlonJaegerTarsiPropertyInDim F n := by
  have hfin : Finite F := by
    by_contra hinf
    have hinf' : Infinite F := not_finite_iff_infinite.mp hinf
    rw [ENat.card_eq_top_of_infinite] at hcard
    exact not_top_lt hcard
  let _ : Fintype F := Fintype.ofFinite F
  rw [ENat.card_eq_coe_fintype_card] at hcard
  have hlt : Fintype.card F < 4 := Nat.cast_lt.mp hcard
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have htwo_or_three : Fintype.card F = 2 ∨ Fintype.card F = 3 := by omega
  rcases htwo_or_three with h2 | h3
  · let φ : ZMod 2 ≃+* F := ZMod.ringEquivOfPrime F Nat.prime_two h2
    exact (alonJaegerTarsiPropertyInDim_congr φ).not.mp
      (not_alonJaegerTarsiPropertyInDim_zmod_two hn)
  · let φ : ZMod 3 ≃+* F := ZMod.ringEquivOfPrime F Nat.prime_three h3
    exact (alonJaegerTarsiPropertyInDim_congr φ).not.mp
      (not_alonJaegerTarsiPropertyInDim_zmod_three hn)

/-- Every field `F` with `ENat.card F < 4` fails the global Alon–Jaeger–Tarsi property. -/
theorem not_alonJaegerTarsiProperty_of_enatCard_lt_four {F : Type*} [Field F]
    (hcard : ENat.card F < 4) :
    ¬ AlonJaegerTarsiProperty F :=
  fun h ↦ not_alonJaegerTarsiPropertyInDim_of_enatCard_lt_four hcard (le_refl 2) (h 2)

end PaperLib.Matrix
