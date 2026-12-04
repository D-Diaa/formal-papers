module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cellular Differential Incidence Norms and Gabber–Soulé Homology Torsion Majorants

This module formalizes the Hadamard–Smith-Normal-Form cellular torsion majorant of O. Gabber and
C. Soulé (*Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. 517 (1999), 209–237,
Sections 1–2, Lemmas 1–3; C. Soulé, *On the 3-torsion in K_4(Z)*, Topology 39 (2000), 259–265;
K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. 87, Springer, 1982, Chapter VII,
Sections 7–8) over concrete integer and real matrix and linear-map types.

For an equivariant cellular chain complex with boundary matrices `D_p : Matrix (Fin a) (Fin b) ℤ`,
the integral homology torsion order in degree `p` is governed by the nonzero Smith normal form
invariant factors `d₁ | ⋯ | dᵣ` of `D_{p+1}`. Selecting `r` independent columns yields a subbasis
matrix `B` with `(|H_p(C_*, ℤ)_tors|)² ≤ det(Bᵀ B) ≤ ∏_j ‖B e_j‖₂² ≤ (max_σ deg₁(σ)²)^{#Σ_{p+1}}`.

## Main declarations

* `ChainThree`, `IsChainThree`, `boundaryMap`, `intGram`, `realMat`, `realGram`, `gramQuad`,
  `colNormSq`, `intColSq`, `incidDeg`, `maxIncidDeg`: cellular chains, Gram forms, and norms.
* `IsOrthonormal`, `IsOrthogonal`, `det_realGram_le_prod_colNormSq`,
  `det_realGram_lt_prod_of_inner_ne_zero`, `det_realGram_eq_prod_iff_isOrthogonal`: real Hadamard
  Gram determinant inequality, orthogonal equality, and strict non-orthogonal inequality.
* `torsionCard`, `IsSmithChain`, `smithDiag`, `IsUnimodular`, `SmithSubbasis`, `subbasisMat`,
  `IsSmithSubbasis`, `IsExactSubbasis`, `IsChainSubbasis`, `det_realGram_eq_torsionCard_sq`,
  `torsionCard_sq_le_det_intGram`: Smith invariant factors and restricted Gram determinants.
* `logTorsion`, `halfLogDet`, `colLogSum`, `cellMajorant`, `gabber_soule_log_torsion_chain`,
  `prime_pow_log_le_cellMajorant`, `coprime_torsionCard_of_prime_gt`, `GradedChain`,
  `IsGradedChain`, `degreeSlice`: Gabber–Soulé logarithmic majorants and prime-free thresholds.
* `diagSmithMat`, `orthoHadamardMat`, `shearedDiffMat`, `highMultDiff`, `highMultSubbasis`,
  `brokenChain`, `voronoiChain`, `voronoiSubbasis`, `voronoiGraded`, `souleChain`,
  `souleSubbasis`, `souleGraded`: sharpness counterexamples and closed ground realizations. -/

@[expose] public section

open scoped Matrix

namespace Algebra.KTheory.CellularDiffNorm
/-! ### 1. Integral cellular chain complexes, Gram quadratic forms, and incidence norms -/
/-- A three-term segment `ℤ^{c₂} → ℤ^{c₁} → ℤ^{c₀}` of an integral cellular chain complex. -/
structure ChainThree (c₂ c₁ c₀ : ℕ) where
  /-- Upper cellular boundary matrix `D_{p+1} : ℤ^{c₂} → ℤ^{c₁}`. -/
  upperDiff : Matrix (Fin c₁) (Fin c₂) ℤ
  /-- Lower cellular boundary matrix `D_p : ℤ^{c₁} → ℤ^{c₀}`. -/
  lowerDiff : Matrix (Fin c₀) (Fin c₁) ℤ
/-- Extensionality for three-term integral cellular chain segments `ChainThree`. -/
@[scoped ext] theorem chainThree_ext {c₂ c₁ c₀ : ℕ} {C₁ C₂ : ChainThree c₂ c₁ c₀}
    (hup : C₁.upperDiff = C₂.upperDiff) (hlo : C₁.lowerDiff = C₂.lowerDiff) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
/-- Chain-complex boundary relation `D_p D_{p+1} = 0` for a three-term cellular segment. -/
def IsChainThree {c₂ c₁ c₀ : ℕ} (C : ChainThree c₂ c₁ c₀) : Prop := C.lowerDiff * C.upperDiff = 0
/-- Simp characterization of `IsChainThree` via vanishing of `lowerDiff * upperDiff`. -/
@[scoped simp] theorem isChainThree_iff {c₂ c₁ c₀ : ℕ} (C : ChainThree c₂ c₁ c₀) :
    IsChainThree C ↔ C.lowerDiff * C.upperDiff = 0 := Iff.rfl
/-- Constructor for `IsChainThree` from `D_p * D_{p+1} = 0`. -/
theorem isChainThree_of_mul_eq_zero {c₂ c₁ c₀ : ℕ} {D₂ : Matrix (Fin c₁) (Fin c₂) ℤ}
    {D₁ : Matrix (Fin c₀) (Fin c₁) ℤ} (hmul : D₁ * D₂ = 0) : IsChainThree ⟨D₂, D₁⟩ := hmul
/-- The `ℤ`-linear cellular boundary operator `(Fin b → ℤ) →ₗ[ℤ] (Fin a → ℤ)` induced by `D`. -/
def boundaryMap {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) : (Fin b → ℤ) →ₗ[ℤ] (Fin a → ℤ) :=
  Matrix.mulVecLin D
/-- Evaluation of `boundaryMap` as matrix-vector multiplication `D.mulVec`. -/
@[scoped simp] theorem boundaryMap_apply {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (v : Fin b → ℤ) :
    boundaryMap D v = D.mulVec v := rfl
/-- Composition of consecutive `boundaryMap` operators corresponds to matrix multiplication. -/
theorem boundaryMap_comp {a b c : ℕ} (D₁ : Matrix (Fin a) (Fin b) ℤ)
    (D₂ : Matrix (Fin b) (Fin c) ℤ) :
    (boundaryMap D₁).comp (boundaryMap D₂) = boundaryMap (D₁ * D₂) := by
  ext v i
  simp [boundaryMap]
/-- `IsChainThree C` holds iff the composite of the `ℤ`-linear boundary maps vanishes. -/
theorem isChainThree_iff_comp_eq_zero {c₂ c₁ c₀ : ℕ} (C : ChainThree c₂ c₁ c₀) :
    IsChainThree C ↔ (boundaryMap C.lowerDiff).comp (boundaryMap C.upperDiff) = 0 := by
  rw [isChainThree_iff, boundaryMap_comp]
  constructor
  · intro h
    rw [h]
    ext v i
    simp [boundaryMap]
  · intro h
    ext i j
    have hv := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simp only [boundaryMap, Matrix.mulVecLin_apply, LinearMap.zero_apply, Pi.zero_apply,
      Matrix.mulVec_single] at hv
    simpa [Matrix.mul_apply] using hv
/-- `IsChainThree C` holds iff `im(D_{p+1}) ≤ ker(D_p)` for the linear boundary maps. -/
theorem isChainThree_iff_range_le_ker {c₂ c₁ c₀ : ℕ} (C : ChainThree c₂ c₁ c₀) : IsChainThree C ↔
      LinearMap.range (boundaryMap C.upperDiff) ≤ LinearMap.ker (boundaryMap C.lowerDiff) := by
  rw [isChainThree_iff_comp_eq_zero, LinearMap.range_le_ker_iff]
/-- Real coefficient cast `D.map Int.cast` of an integer cellular matrix `D`. -/
def realMat {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℝ := D.map Int.cast
/-- Entrywise evaluation of `realMat`. -/
@[scoped simp]
theorem realMat_apply {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (i : Fin a) (j : Fin b) :
    realMat D i j = (D i j : ℝ) := rfl
/-- `realMat` commutes with matrix multiplication. -/
theorem realMat_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) :
    realMat (A * B) = realMat A * realMat B := by
  ext i k
  simp [realMat, Matrix.mul_apply]
/-- `realMat` commutes with matrix transposition. -/
theorem realMat_transpose {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) : realMat Dᵀ = (realMat D)ᵀ := by
  ext i j
  rfl
/-- The determinant of `realMat M` equals the real cast of `M.det`. -/
theorem det_realMat {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) : (realMat M).det = (M.det : ℝ) := by
  change ((Int.castRingHom ℝ).mapMatrix M).det = Int.castRingHom ℝ M.det
  exact (RingHom.map_det (Int.castRingHom ℝ) M).symm
/-- Symmetric integer Gram matrix `G = Dᵀ * D` of an integer cellular boundary matrix `D`. -/
def intGram {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin b) (Fin b) ℤ := Dᵀ * D
/-- Entrywise inner-product formula for `intGram`. -/
@[scoped simp] theorem intGram_apply {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (j k : Fin b) :
    intGram D j k = ∑ i : Fin a, D i j * D i k := by simp [intGram, Matrix.mul_apply]
/-- Symmetry `(intGram D)ᵀ = intGram D` of the integer Gram matrix. -/
theorem intGram_transpose {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) :
    (intGram D)ᵀ = intGram D := by rw [intGram, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Symmetric real Gram matrix `Aᵀ * A` of a real `a × r` matrix `A`. -/
def realGram {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Aᵀ * A
/-- Entrywise Euclidean column inner-product formula for `realGram`. -/
@[scoped simp] theorem realGram_apply {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (j k : Fin r) :
    realGram A j k = ∑ i : Fin a, A i j * A i k := by simp [realGram, Matrix.mul_apply]
/-- Symmetry `(realGram A)ᵀ = realGram A` of the real Gram matrix. -/
theorem realGram_transpose {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) :
    (realGram A)ᵀ = realGram A := by rw [realGram, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Casting `intGram D` to `ℝ` agrees with `realGram (realMat D)`. -/
theorem realMat_intGram {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) :
    realMat (intGram D) = realGram (realMat D) := by
  rw [intGram, realMat_mul, realMat_transpose, realGram]
/-- Real Gram quadratic form `vᵀ (Aᵀ A) v` associated with `A : Matrix (Fin a) (Fin r) ℝ`. -/
def gramQuad {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (v : Fin r → ℝ) : ℝ :=
  dotProduct v ((realGram A).mulVec v)
/-- Sum-of-squares identity `vᵀ (Aᵀ A) v = ∑ i, (A v)_i²` for the Gram quadratic form. -/
theorem gramQuad_eq_sum_sq {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (v : Fin r → ℝ) :
    gramQuad A v = ∑ i : Fin a, (A.mulVec v i) ^ 2 := by
  rw [gramQuad, realGram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (A.mulVec v i)).symm
/-- Nonnegativity `0 ≤ vᵀ (Aᵀ A) v` of the real Gram quadratic form. -/
theorem gramQuad_nonneg {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (v : Fin r → ℝ) :
    0 ≤ gramQuad A v := by
  rw [gramQuad_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (A.mulVec v i)
/-- Nonnegativity of the cellular boundary quadratic form `vᵀ (Dᵀ D) v ≥ 0` over `ℝ`. -/
theorem gramQuad_realMat_nonneg {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (v : Fin b → ℝ) :
    0 ≤ gramQuad (realMat D) v := gramQuad_nonneg (realMat D) v
private theorem sum_sq_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    (∑ i : Fin n, (v i) ^ 2 = 0) ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (v i))).mp h
  exact funext fun i ↦ (pow_eq_zero_iff two_ne_zero).mp (hall i (Finset.mem_univ i))
/-- `gramQuad A v = 0` holds if and only if `A.mulVec v = 0`. -/
theorem gramQuad_eq_zero_iff {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (v : Fin r → ℝ) :
    gramQuad A v = 0 ↔ A.mulVec v = 0 := by rw [gramQuad_eq_sum_sq, sum_sq_eq_zero_iff]
/-- Squared Euclidean norm `‖A e_j‖₂² = ∑ i, (A_{i, j})²` of the `j`-th column of `A`. -/
def colNormSq {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (j : Fin r) : ℝ := ∑ i : Fin a, (A i j) ^ 2
/-- Diagonal entries of `realGram A` equal the squared column norms `colNormSq A`. -/
@[scoped simp]
theorem colNormSq_eq_realGram_diag {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (j : Fin r) :
    realGram A j j = colNormSq A j := by
  rw [realGram_apply, colNormSq]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (A i j)).symm
/-- Nonnegativity `0 ≤ colNormSq A j` of every squared Euclidean column norm. -/
theorem colNormSq_nonneg {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (j : Fin r) :
    0 ≤ colNormSq A j := Finset.sum_nonneg fun i _ ↦ sq_nonneg (A i j)
/-- `0 < colNormSq A j` holds iff column `j` of `A` contains a nonzero entry. -/
theorem colNormSq_pos_iff {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) (j : Fin r) :
    0 < colNormSq A j ↔ ∃ i : Fin a, A i j ≠ 0 := by
  constructor
  · intro hpos
    by_contra hzero
    have hall : ∀ i : Fin a, A i j = 0 := fun i ↦ Decidable.byContradiction fun hi ↦ hzero ⟨i, hi⟩
    have hsum : colNormSq A j = 0 := by simp [colNormSq, hall]
    linarith
  · rintro ⟨i₀, hi₀⟩
    have hpos_i : 0 < (A i₀ j) ^ 2 := sq_pos_of_ne_zero hi₀
    have hle : (A i₀ j) ^ 2 ≤ colNormSq A j :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (A i j)) (Finset.mem_univ i₀)
    linarith
/-- Squared Euclidean column norm `N₂(D, σ) = ∑ i, |D_{i, σ}|²` of cell `σ` in `ℕ`. -/
def intColSq {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) : ℕ :=
  ∑ i : Fin a, (D i σ).natAbs ^ 2
/-- Integer cast of `intColSq D σ` as `∑ i, (D i σ) ^ 2`. -/
theorem coe_intColSq_int {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    (intColSq D σ : ℤ) = ∑ i : Fin a, (D i σ) ^ 2 := by
  rw [intColSq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_pow, Int.natAbs_sq]
/-- `intColSq D σ` equals the `(σ, σ)` diagonal entry of `intGram D`. -/
theorem coe_intColSq_eq_intGram {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    (intColSq D σ : ℤ) = intGram D σ σ := by
  rw [coe_intColSq_int, intGram_apply]
  exact Finset.sum_congr rfl fun i _ ↦ sq (D i σ)
/-- Real cast of `intColSq D σ` recovers `colNormSq (realMat D) σ`. -/
theorem coe_intColSq_real {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    (intColSq D σ : ℝ) = colNormSq (realMat D) σ := by
  have hint : ((intColSq D σ : ℤ) : ℝ) = colNormSq (realMat D) σ := by
    rw [coe_intColSq_int, colNormSq]
    simp [realMat]
  exact_mod_cast hint
/-- Cellular `ℓ¹` incidence degree `deg₁(D, σ) = ∑ i, |D_{i, σ}|` of a cell `σ`. -/
def incidDeg {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) : ℕ := ∑ i : Fin a, (D i σ).natAbs
/-- Integer cast of `incidDeg D σ` as `∑ i, |D i σ|`. -/
theorem coe_incidDeg_int {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    (incidDeg D σ : ℤ) = ∑ i : Fin a, |D i σ| := by
  rw [incidDeg, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Int.natCast_natAbs (D i σ)
private theorem nat_sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hexp : (f a + ∑ x ∈ s, f x) ^ 2 =
        (f a) ^ 2 + (∑ x ∈ s, f x) ^ 2 + 2 * f a * ∑ x ∈ s, f x := by ring
    rw [hexp]
    omega
/-- Fundamental `ℓ² ≤ (ℓ¹)²` cellular incidence comparison: `N₂(D, σ) ≤ deg₁(D, σ)²`. -/
theorem intColSq_le_incidDeg_sq {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    intColSq D σ ≤ (incidDeg D σ) ^ 2 := nat_sum_sq_le_sq_sum Finset.univ (fun i ↦ (D i σ).natAbs)
/-- Real `ℓ² ≤ (ℓ¹)²` cellular column norm bound `‖D e_σ‖₂² ≤ deg₁(D, σ)²`. -/
theorem colNormSq_realMat_le_incidDeg_sq {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    colNormSq (realMat D) σ ≤ (incidDeg D σ : ℝ) ^ 2 := by
  rw [← coe_intColSq_real]
  exact_mod_cast intColSq_le_incidDeg_sq D σ
/-- When every incidence entry in column `σ` lies in `{-1, 0, 1}`, `intColSq D σ = incidDeg D σ`. -/
theorem intColSq_eq_incidDeg_of_unit {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b)
    (hunit : ∀ i : Fin a, (D i σ).natAbs ≤ 1) : intColSq D σ = incidDeg D σ := by
  rw [intColSq, incidDeg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hunit i
  interval_cases (D i σ).natAbs
  · rfl
  · rfl
/-- Maximum cellular `ℓ¹` incidence degree `max_σ deg₁(D, σ)` across all columns of `D`. -/
def maxIncidDeg {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) : ℕ := Finset.univ.sup (incidDeg D)
/-- Every column incidence degree `incidDeg D σ` is bounded by `maxIncidDeg D`. -/
theorem incidDeg_le_maxIncidDeg {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    incidDeg D σ ≤ maxIncidDeg D := Finset.le_sup (f := incidDeg D) (Finset.mem_univ σ)
/-- Whenever `0 < b`, `maxIncidDeg D` is attained at some cell `σ : Fin b`. -/
theorem exists_incidDeg_eq_maxIncidDeg {a b : ℕ} (hb : 0 < b) (D : Matrix (Fin a) (Fin b) ℤ) :
    ∃ σ : Fin b, incidDeg D σ = maxIncidDeg D := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hb⟩, Finset.mem_univ _⟩
    (incidDeg D)
  exact ⟨σ, hσ.symm⟩
/-- Uniform real column norm bound `‖D e_σ‖₂² ≤ (maxIncidDeg D)²` for every cell `σ`. -/
theorem colNormSq_le_maxIncidDeg_sq {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) (σ : Fin b) :
    colNormSq (realMat D) σ ≤ (maxIncidDeg D : ℝ) ^ 2 := by
  refine (colNormSq_realMat_le_incidDeg_sq D σ).trans ?_
  have hle : (incidDeg D σ : ℝ) ≤ (maxIncidDeg D : ℝ) := by
    exact_mod_cast incidDeg_le_maxIncidDeg D σ
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
/-! ### 2. Real Hadamard Gram determinant inequality, orthogonality, and strictness -/
/-- Predicate asserting that `U : Matrix (Fin a) (Fin r) ℝ` has orthonormal columns (`Uᵀ U = 1`). -/
def IsOrthonormal {a r : ℕ} (U : Matrix (Fin a) (Fin r) ℝ) : Prop := Uᵀ * U = 1
/-- Simp characterization of `IsOrthonormal`. -/
@[scoped simp] theorem isOrthonormal_iff {a r : ℕ} (U : Matrix (Fin a) (Fin r) ℝ) :
    IsOrthonormal U ↔ Uᵀ * U = 1 := Iff.rfl
/-- Constructor for `IsOrthonormal` from `realGram U = 1`. -/
theorem isOrthonormal_of_realGram_eq_one {a r : ℕ} {U : Matrix (Fin a) (Fin r) ℝ}
    (hU : realGram U = 1) : IsOrthonormal U := hU
/-- Pairwise Euclidean column orthogonality for `A : Matrix (Fin a) (Fin r) ℝ`. -/
def IsOrthogonal {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) : Prop :=
  ∀ j k : Fin r, j ≠ k → realGram A j k = 0
/-- Every matrix with orthonormal columns has pairwise orthogonal columns. -/
theorem isOrthogonal_of_isOrthonormal {a r : ℕ} {U : Matrix (Fin a) (Fin r) ℝ}
    (hU : IsOrthonormal U) : IsOrthogonal U := by
  intro j k hjk
  change (Uᵀ * U) j k = 0
  rw [hU, Matrix.one_apply_ne hjk]
/-- Every square diagonal matrix `Matrix.diagonal v` has pairwise orthogonal columns. -/
theorem isOrthogonal_diagonal {r : ℕ} (v : Fin r → ℝ) : IsOrthogonal (Matrix.diagonal v) := by
  intro j k hjk
  rw [realGram_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_ne _ hjk, mul_zero]
  · rw [Matrix.diagonal_apply_ne _ hij, zero_mul]
private theorem fin_prod_le_prod {n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (f g : Fin n → R) (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) :
    ∏ j : Fin n, f j ≤ ∏ j : Fin n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (ih (fun j ↦ f j.succ) (fun j ↦ g j.succ)
      (fun j ↦ hf j.succ) (fun j ↦ hfg j.succ))
      (Finset.prod_nonneg fun j _ ↦ hf j.succ) (le_trans (hf 0) (hfg 0))
private theorem mulVec_eq_zero_of_realGram_mulVec {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ)
    (u : Fin r → ℝ) (hu : (realGram A).mulVec u = 0) : A.mulVec u = 0 := by
  have hquad : gramQuad A u = 0 := by rw [gramQuad, hu, dotProduct_zero]
  exact (gramQuad_eq_zero_iff A u).mp hquad
private theorem schur_hadamard_step {a r : ℕ} (A : Matrix (Fin a) (Fin (r + 1)) ℝ) :
    let A₀ : Matrix (Fin a) (Fin r) ℝ := A.submatrix _root_.id Fin.succ
    ((realGram A₀).det = 0 → (realGram A).det = 0) ∧
    (0 < (realGram A₀).det →
      ∃ z : Fin a → ℝ,
        (realGram A).det = (∑ i : Fin a, (z i) ^ 2) * (realGram A₀).det ∧
        ∑ i : Fin a, (z i) ^ 2 ≤ colNormSq A 0) := by
  intro A₀
  constructor
  · intro hdet0
    obtain ⟨u, hu0, hGu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hA0u : A₀.mulVec u = 0 := mulVec_eq_zero_of_realGram_mulVec A₀ u hGu
    let uExt : Fin (r + 1) → ℝ := Fin.cons 0 u
    have huExt : uExt ≠ 0 := fun h ↦ hu0 (funext fun j ↦ congrFun h j.succ)
    have hAu : A.mulVec uExt = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, uExt, Fin.cons_zero, Fin.cons_succ,
        mul_zero, zero_add, Pi.zero_apply]
      exact congrFun hA0u i
    have hGAu : (realGram A).mulVec uExt = 0 := by
      rw [realGram, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_zero]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨uExt, huExt, hGAu⟩
  · intro hdetPos
    let G₀ : Matrix (Fin r) (Fin r) ℝ := realGram A₀
    let w : Fin a → ℝ := fun i ↦ A i 0
    let c : Fin r → ℝ := G₀.det⁻¹ • G₀.adjugate.mulVec (A₀ᵀ.mulVec w)
    have hGc : G₀.mulVec c = A₀ᵀ.mulVec w := by
      dsimp [c]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (ne_of_gt hdetPos), one_smul]
    let z : Fin a → ℝ := fun i ↦ w i - A₀.mulVec c i
    have hA0z : A₀ᵀ.mulVec z = 0 := by
      ext j
      have hsub : z = w - A₀.mulVec c := rfl
      rw [hsub, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
      have h1 : (A₀ᵀ.mulVec (A₀.mulVec c)) j = (G₀.mulVec c) j := by
        rw [Matrix.mulVec_mulVec]
        rfl
      rw [h1, hGc, sub_self]
    let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i j ↦
      Fin.cases (Fin.cases (1 : ℝ) (0 : Fin r → ℝ) j)
        (fun i' ↦ Fin.cases (-c i') (fun j' ↦ if i' = j' then 1 else 0) j) i
    have hE_sub : E.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [E, Matrix.one_apply]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have htail : ∑ j : Fin r, (-1 : ℝ) ^ (j.succ : ℕ) * E 0 j.succ *
          (E.submatrix Fin.succ j.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : E 0 j.succ = 0 := rfl
        rw [h0, mul_zero, zero_mul]
      have h00 : E 0 0 = 1 := rfl
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul, Fin.succAbove_zero,
        hE_sub, Matrix.det_one]
    have hAE_zero : ∀ i : Fin a, (A * E) i 0 = z i := fun i ↦ by
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, E, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, mul_one, mul_neg, z, w, A₀, Matrix.submatrix_apply, _root_.id_eq,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_neg_distrib, sub_eq_add_neg]
    have hAE_succ : ∀ (i : Fin a) (j : Fin r), (A * E) i j.succ = A₀ i j := fun i j ↦ by
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, E, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, mul_zero, mul_ite, mul_one]
      rw [Finset.sum_eq_single j]
      · simp [A₀]
      · intro b _ hbj
        simp [hbj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := (A * E)ᵀ * (A * E)
    have hM_det_eq : M.det = (realGram A).det := by
      change ((A * E)ᵀ * (A * E)).det = (Aᵀ * A).det
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A E, Matrix.det_mul,
        Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one]
    have hM_00 : M 0 0 = ∑ i : Fin a, (z i) ^ 2 := by
      change ((A * E)ᵀ * (A * E)) 0 0 = ∑ i : Fin a, (z i) ^ 2
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, hAE_zero i, sq]
    have hM_0succ : ∀ j : Fin r, M 0 j.succ = 0 := fun j ↦ by
      change ((A * E)ᵀ * (A * E)) 0 j.succ = 0
      rw [Matrix.mul_apply]
      have hsum : ∑ i : Fin a, (A * E)ᵀ 0 i * (A * E) i j.succ = (A₀ᵀ.mulVec z) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hAE_zero i, hAE_succ i j, mul_comm]
      rw [hsum, hA0z, Pi.zero_apply]
    have hM_sub : M.submatrix Fin.succ Fin.succ = G₀ := by
      ext j k
      change ((A * E)ᵀ * (A * E)) j.succ k.succ = (A₀ᵀ * A₀) j k
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.transpose_apply, hAE_succ i j, hAE_succ i k]
    have hM_laplace : M.det = (∑ i : Fin a, (z i) ^ 2) * G₀.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have htail : ∑ j : Fin r, (-1 : ℝ) ^ (j.succ : ℕ) * M 0 j.succ *
          (M.submatrix Fin.succ j.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hM_0succ j, mul_zero, zero_mul]
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM_00, Fin.succAbove_zero, hM_sub]
    have hpyth : colNormSq A 0 = ∑ i : Fin a, (z i) ^ 2 + ∑ i : Fin a, (A₀.mulVec c i) ^ 2 := by
      have horth : ∑ i : Fin a, z i * (A₀.mulVec c i) = 0 := by
        have hdot : dotProduct z (A₀.mulVec c) = dotProduct c (A₀ᵀ.mulVec z) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        change dotProduct z (A₀.mulVec c) = 0
        rw [hdot, hA0z, dotProduct_zero]
      have hexp : colNormSq A 0 = ∑ i : Fin a, (z i + A₀.mulVec c i) ^ 2 := by
        dsimp [colNormSq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(sub_add_cancel (A i 0) (A₀.mulVec c i)).symm]
      have hquad : ∀ i : Fin a, (z i + A₀.mulVec c i) ^ 2 =
          ((z i) ^ 2 + (A₀.mulVec c i) ^ 2) + 2 * (z i * A₀.mulVec c i) := fun _ ↦ by ring
      rw [hexp]
      simp only [hquad, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
    have hle : ∑ i : Fin a, (z i) ^ 2 ≤ colNormSq A 0 := by
      have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (A₀.mulVec c i)
      linarith
    exact ⟨z, hM_det_eq.symm.trans hM_laplace, hle⟩
private theorem det_realGram_nonneg_and_hadamard {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) :
    0 ≤ (realGram A).det ∧ (realGram A).det ≤ ∏ j : Fin r, colNormSq A j := by
  induction r with
  | zero =>
    have hdet : (realGram A).det = 1 := Matrix.det_isEmpty
    rw [hdet]
    simp
  | succ r ih =>
    let A₀ : Matrix (Fin a) (Fin r) ℝ := A.submatrix _root_.id Fin.succ
    obtain ⟨h0_nn, h0_had⟩ := ih A₀
    obtain ⟨hzero, hpos⟩ := schur_hadamard_step A
    rcases eq_or_lt_of_le h0_nn with hdet0 | hdetPos
    · rw [hzero hdet0.symm]
      exact ⟨le_rfl, Finset.prod_nonneg fun j _ ↦ colNormSq_nonneg A j⟩
    · obtain ⟨z, hdet_eq, hz_le⟩ := hpos hdetPos
      have hz_nn : 0 ≤ ∑ i : Fin a, (z i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      rw [hdet_eq, Fin.prod_univ_succ]
      have hA0_col : ∀ j : Fin r, colNormSq A j.succ = colNormSq A₀ j := fun j ↦ by
        simp [colNormSq, A₀]
      simp_rw [hA0_col]
      exact ⟨mul_nonneg hz_nn h0_nn, mul_le_mul hz_le h0_had h0_nn (colNormSq_nonneg A 0)⟩
/-- The Gram determinant `det(Aᵀ A)` is nonnegative for every real matrix `A`. -/
theorem det_realGram_nonneg {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) : 0 ≤ (realGram A).det :=
  (det_realGram_nonneg_and_hadamard A).1
/-- **Hadamard Gram Determinant Inequality**: `det(Aᵀ A) ≤ ∏_{j=1}^r ‖A e_j‖₂²`. -/
theorem det_realGram_le_prod_colNormSq {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ) :
    (realGram A).det ≤ ∏ j : Fin r, colNormSq A j := (det_realGram_nonneg_and_hadamard A).2
/-- If `0 < det(Aᵀ A)`, then every column of `A` has strictly positive squared Euclidean norm. -/
theorem colNormSq_pos_of_det_realGram_pos {a r : ℕ} {A : Matrix (Fin a) (Fin r) ℝ}
    (hdet : 0 < (realGram A).det) (j : Fin r) : 0 < colNormSq A j := by
  have hprod : 0 < ∏ k : Fin r, colNormSq A k :=
    lt_of_lt_of_le hdet (det_realGram_le_prod_colNormSq A)
  rcases eq_or_lt_of_le (colNormSq_nonneg A j) with hj0 | hjpos
  · have hp0 : ∏ k : Fin r, colNormSq A k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj0.symm
    linarith
  · exact hjpos
/-- Nonnegativity `0 ≤ det(Bᵀ B)` for every integer matrix `B`. -/
theorem det_intGram_nonneg {a r : ℕ} (B : Matrix (Fin a) (Fin r) ℤ) : 0 ≤ (intGram B).det := by
  have hreal : (0 : ℝ) ≤ ((intGram B).det : ℝ) := by
    rw [← det_realMat, realMat_intGram]
    exact det_realGram_nonneg (realMat B)
  exact_mod_cast hreal
/-- Integer Hadamard Gram determinant inequality `det(Bᵀ B) ≤ ∏_{j=1}^r N₂(B, j)`. -/
theorem det_intGram_le_prod_intColSq {a r : ℕ} (B : Matrix (Fin a) (Fin r) ℤ) :
    (intGram B).det ≤ ∏ j : Fin r, (intColSq B j : ℤ) := by
  have hreal : ((intGram B).det : ℝ) ≤ ∏ j : Fin r, (intColSq B j : ℝ) := by
    rw [← det_realMat, realMat_intGram]
    simp_rw [coe_intColSq_real]
    exact det_realGram_le_prod_colNormSq (realMat B)
  exact_mod_cast hreal
/-- Integer Gram determinant bound via `ℓ¹` incidence degrees: `det(Bᵀ B) ≤ ∏_j deg₁(B, j)²`. -/
theorem det_intGram_le_prod_incidDeg_sq {a r : ℕ} (B : Matrix (Fin a) (Fin r) ℤ) :
    (intGram B).det ≤ ∏ j : Fin r, ((incidDeg B j : ℤ) ^ 2) := by
  refine (det_intGram_le_prod_intColSq B).trans ?_
  refine fin_prod_le_prod _ _ (fun j ↦ Nat.cast_nonneg _) fun j ↦ ?_
  exact_mod_cast intColSq_le_incidDeg_sq B j
/-- When `IsOrthogonal A` holds, `realGram A` equals `Matrix.diagonal (colNormSq A)`. -/
theorem realGram_eq_diagonal_of_isOrthogonal {a r : ℕ} {A : Matrix (Fin a) (Fin r) ℝ}
    (horth : IsOrthogonal A) : realGram A = Matrix.diagonal (colNormSq A) := by
  ext j k
  by_cases hjk : j = k
  · subst hjk
    rw [colNormSq_eq_realGram_diag, Matrix.diagonal_apply_eq]
  · rw [horth j k hjk, Matrix.diagonal_apply_ne _ hjk]
/-- Exact equality in Hadamard's inequality for pairwise orthogonal columns. -/
theorem det_realGram_eq_prod_of_isOrthogonal {a r : ℕ} {A : Matrix (Fin a) (Fin r) ℝ}
    (horth : IsOrthogonal A) : (realGram A).det = ∏ j : Fin r, colNormSq A j := by
  rw [realGram_eq_diagonal_of_isOrthogonal horth, Matrix.det_diagonal]
/-- Exact two-column Cauchy–Schwarz Gram determinant identity:
`det(Aᵀ A) = ‖A e₀‖₂² ‖A e₁‖₂² - ⟨A e₀, A e₁⟩²`. -/
theorem det_realGram_two_eq {a : ℕ} (A : Matrix (Fin a) (Fin 2) ℝ) :
    (realGram A).det = colNormSq A 0 * colNormSq A 1 - (realGram A 0 1) ^ 2 := by
  rw [Matrix.det_fin_two, colNormSq_eq_realGram_diag, colNormSq_eq_realGram_diag]
  have hsymm : realGram A 1 0 = realGram A 0 1 := congrFun (congrFun (realGram_transpose A) 0) 1
  rw [hsymm]
  ring
private theorem det_realGram_submatrix_equiv {a r : ℕ} (A : Matrix (Fin a) (Fin r) ℝ)
    (σ : Equiv.Perm (Fin r)) :
    (realGram (A.submatrix _root_.id σ)).det = (realGram A).det := by
  have hsub : realGram (A.submatrix _root_.id σ) = (realGram A).submatrix σ σ := by
    ext j k
    simp [realGram, Matrix.mul_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self]
private theorem strict_hadamard_from_tail {a r : ℕ} (A : Matrix (Fin a) (Fin (r + 2)) ℝ)
    (hpos : ∀ j : Fin (r + 2), 0 < colNormSq A j)
    (hinner : realGram A ⟨r, by omega⟩ ⟨r + 1, by omega⟩ ≠ 0) :
    (realGram A).det < ∏ j : Fin (r + 2), colNormSq A j := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_two, det_realGram_two_eq]
    have hsq : 0 < (realGram A 0 1) ^ 2 := sq_pos_of_ne_zero hinner
    linarith
  | succ r ih =>
    let A₀ : Matrix (Fin a) (Fin (r + 2)) ℝ := A.submatrix _root_.id Fin.succ
    have hpos₀ : ∀ j : Fin (r + 2), 0 < colNormSq A₀ j := fun j ↦ hpos j.succ
    have hinner₀ : realGram A₀ ⟨r, by omega⟩ ⟨r + 1, by omega⟩ ≠ 0 := by
      have heq : realGram A₀ ⟨r, by omega⟩ ⟨r + 1, by omega⟩ =
          realGram A ⟨r + 1, by omega⟩ ⟨r + 2, by omega⟩ := by
        simp [realGram, A₀, Matrix.mul_apply, Fin.succ]
      rw [heq]
      exact hinner
    have hlt₀ := ih A₀ hpos₀ hinner₀
    obtain ⟨hzero, hstep⟩ := schur_hadamard_step A
    rcases eq_or_lt_of_le (det_realGram_nonneg A₀) with hdet0 | hdetPos
    · rw [hzero hdet0.symm]
      exact Finset.prod_pos fun j _ ↦ hpos j
    · obtain ⟨z, hdet_eq, hz_le⟩ := hstep hdetPos
      rw [hdet_eq, Fin.prod_univ_succ]
      have hA0_col : ∀ j : Fin (r + 2), colNormSq A j.succ = colNormSq A₀ j := fun j ↦ by
        simp [colNormSq, A₀]
      simp_rw [hA0_col]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz_le (le_of_lt hdetPos))
        (mul_lt_mul_of_pos_left hlt₀ (hpos 0))
/-- **Strict Hadamard Gram Determinant Inequality**: if every column of `A` is nonzero and at least
one pair of distinct columns has nonzero Euclidean inner product, then
`det(Aᵀ A) < ∏_{j=1}^r ‖A e_j‖₂²`. -/
theorem det_realGram_lt_prod_of_inner_ne_zero {a r : ℕ} {A : Matrix (Fin a) (Fin r) ℝ}
    (hpos : ∀ j : Fin r, 0 < colNormSq A j)
    {j₀ j₁ : Fin r} (hjk : j₀ ≠ j₁) (hinner : realGram A j₀ j₁ ≠ 0) :
    (realGram A).det < ∏ j : Fin r, colNormSq A j := by
  have hr2 : 2 ≤ r := by
    by_contra hlt
    exact hjk (Fin.ext (by omega))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  let p₀ : Fin (m + 2) := ⟨m, by omega⟩
  let p₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
  let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap j₀ p₀
  let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (τ₁ j₁) p₁
  let σ : Equiv.Perm (Fin (m + 2)) := τ₂.trans τ₁
  have hσ_p0 : σ p₀ = j₀ := by
    have hne1 : p₀ ≠ τ₁ j₁ := fun h ↦
      hjk (τ₁.injective ((Equiv.swap_apply_left j₀ p₀).trans h))
    have hne2 : p₀ ≠ p₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [p₀, p₁] at hv
      omega
    change τ₁ (τ₂ p₀) = j₀
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
  have hσ_p1 : σ p₁ = j₁ := by
    change τ₁ (τ₂ p₁) = j₁
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self]
  let B : Matrix (Fin a) (Fin (m + 2)) ℝ := A.submatrix _root_.id σ
  have hB_pos : ∀ j : Fin (m + 2), 0 < colNormSq B j := fun j ↦ hpos (σ j)
  have hB_inner : realGram B p₀ p₁ ≠ 0 := by
    have heq : realGram B p₀ p₁ = realGram A (σ p₀) (σ p₁) := by
      simp [realGram, B, Matrix.mul_apply]
    rw [heq, hσ_p0, hσ_p1]
    exact hinner
  have hlt := strict_hadamard_from_tail B hB_pos hB_inner
  rw [det_realGram_submatrix_equiv A σ] at hlt
  change (realGram A).det < ∏ j : Fin (m + 2), colNormSq A (σ j) at hlt
  rwa [Equiv.prod_comp σ (colNormSq A)] at hlt
/-- For a real matrix `A` with nonzero columns, equality holds in Hadamard's Gram determinant
inequality if and only if the columns of `A` are pairwise orthogonal. -/
theorem det_realGram_eq_prod_iff_isOrthogonal {a r : ℕ} {A : Matrix (Fin a) (Fin r) ℝ}
    (hpos : ∀ j : Fin r, 0 < colNormSq A j) :
    (realGram A).det = ∏ j : Fin r, colNormSq A j ↔ IsOrthogonal A := by
  refine ⟨fun heq j k hjk ↦ ?_, det_realGram_eq_prod_of_isOrthogonal⟩
  by_contra hne
  have hlt := det_realGram_lt_prod_of_inner_ne_zero hpos hjk hne
  linarith
/-! ### 3. Smith normal form invariant factors and restricted Gram determinants -/
/-- Cardinality `|H_tors| = ∏_{k=1}^r d_k` of the torsion subgroup determined by `d : Fin r → ℕ`. -/
def torsionCard {r : ℕ} (d : Fin r → ℕ) : ℕ := ∏ k : Fin r, d k
/-- Evaluation of `torsionCard` as `∏ k, d k`. -/
@[scoped simp]
theorem torsionCard_apply {r : ℕ} (d : Fin r → ℕ) : torsionCard d = ∏ k : Fin r, d k := rfl
/-- Positivity `1 ≤ torsionCard d` when every invariant factor satisfies `1 ≤ d k`. -/
theorem one_le_torsionCard {r : ℕ} {d : Fin r → ℕ} (hd : ∀ k : Fin r, 1 ≤ d k) :
    1 ≤ torsionCard d := Finset.one_le_prod fun k _ ↦ hd k
/-- Strict real positivity `0 < (torsionCard d : ℝ)` when every invariant factor is `≥ 1`. -/
theorem torsionCard_pos_real {r : ℕ} {d : Fin r → ℕ} (hd : ∀ k : Fin r, 1 ≤ d k) :
    0 < (torsionCard d : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_torsionCard hd)
/-- Valid chain of positive Smith normal form invariant factors (`1 ≤ d_k` and `d_j ∣ d_k`). -/
def IsSmithChain {r : ℕ} (d : Fin r → ℕ) : Prop :=
  (∀ k : Fin r, 1 ≤ d k) ∧ (∀ j k : Fin r, j ≤ k → d j ∣ d k)
/-- Real diagonal Smith matrix `diag(d₁, …, dᵣ)` associated with `d : Fin r → ℕ`. -/
noncomputable def smithDiag {r : ℕ} (d : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun k ↦ (d k : ℝ)
/-- Entrywise evaluation of `smithDiag`. -/
@[scoped simp] theorem smithDiag_apply {r : ℕ} (d : Fin r → ℕ) (j k : Fin r) :
    smithDiag d j k = if j = k then (d j : ℝ) else 0 :=
  Matrix.diagonal_apply (fun i ↦ (d i : ℝ)) j k
/-- Symmetry `(smithDiag d)ᵀ = smithDiag d` of the diagonal Smith matrix. -/
theorem smithDiag_transpose {r : ℕ} (d : Fin r → ℕ) : (smithDiag d)ᵀ = smithDiag d :=
  Matrix.diagonal_transpose (fun k ↦ (d k : ℝ))
/-- The determinant of `smithDiag d` equals `(torsionCard d : ℝ)`. -/
theorem det_smithDiag {r : ℕ} (d : Fin r → ℕ) : (smithDiag d).det = (torsionCard d : ℝ) := by
  rw [smithDiag, Matrix.det_diagonal, torsionCard, Nat.cast_prod]
/-- Predicate asserting that an integer square matrix `V` is unimodular (`det V = ±1`). -/
def IsUnimodular {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ) : Prop := V.det = 1 ∨ V.det = -1
/-- The identity matrix `(1 : Matrix (Fin r) (Fin r) ℤ)` is unimodular. -/
theorem isUnimodular_one (r : ℕ) : IsUnimodular (1 : Matrix (Fin r) (Fin r) ℤ) :=
  Or.inl Matrix.det_one
/-- Every unimodular integer matrix satisfies `(V.det)² = 1`. -/
theorem det_sq_of_isUnimodular {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ} (hV : IsUnimodular V) :
    V.det ^ 2 = 1 := by
  rcases hV with h1 | hm1
  · rw [h1]
    norm_num
  · rw [hm1]
    norm_num
/-- **Orthonormal–Smith–Transition Gram Determinant Formula**: if `U` has orthonormal columns and
`realMat B = U * smithDiag d * realMat M`, then `det(Bᵀ B) = (M.det)² * (torsionCard d)²`. -/
theorem det_realGram_of_ortho_smith_mul {a r : ℕ} {B : Matrix (Fin a) (Fin r) ℤ}
    {U : Matrix (Fin a) (Fin r) ℝ} {d : Fin r → ℕ} {M : Matrix (Fin r) (Fin r) ℤ}
    (hU : IsOrthonormal U) (hfac : realMat B = U * smithDiag d * realMat M) :
    (realGram (realMat B)).det = (M.det : ℝ) ^ 2 * (torsionCard d : ℝ) ^ 2 := by
  have hgram : realGram (realMat B) =
      (realMat M)ᵀ * (smithDiag d * smithDiag d) * realMat M := by
    rw [realGram, hfac]
    simp only [Matrix.transpose_mul, smithDiag_transpose]
    calc
      (realMat M)ᵀ * (smithDiag d * Uᵀ) * (U * smithDiag d * realMat M)
        = (realMat M)ᵀ * (smithDiag d * (Uᵀ * U) * smithDiag d) * realMat M := by
          simp only [Matrix.mul_assoc]
      _ = (realMat M)ᵀ * (smithDiag d * smithDiag d) * realMat M := by rw [hU, Matrix.mul_one]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_realMat,
    det_smithDiag]
  ring
/-- **Unimodular Smith Restricted Gram Determinant Identity**: if `U` has orthonormal columns, `V`
is unimodular (`det V = ±1`), and `realMat B = U * smithDiag d * realMat V`, then
`det(Bᵀ B) = ∏_{k=1}^r d_k² = |H_tors|²`. -/
theorem det_realGram_eq_torsionCard_sq {a r : ℕ} {B : Matrix (Fin a) (Fin r) ℤ}
    {U : Matrix (Fin a) (Fin r) ℝ} {d : Fin r → ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (hU : IsOrthonormal U) (hV : IsUnimodular V)
    (hfac : realMat B = U * smithDiag d * realMat V) :
    (realGram (realMat B)).det = ∏ k : Fin r, (d k : ℝ) ^ 2 ∧
      (realGram (realMat B)).det = (torsionCard d : ℝ) ^ 2 := by
  have hdet := det_realGram_of_ortho_smith_mul hU hfac
  have hVsq : (V.det : ℝ) ^ 2 = 1 := by exact_mod_cast det_sq_of_isUnimodular hV
  rw [hVsq, one_mul] at hdet
  refine ⟨?_, hdet⟩
  rw [hdet, torsionCard, Nat.cast_prod, Finset.prod_pow]
/-- Exact integer Gram determinant identity `(intGram B).det = (torsionCard d : ℤ) ^ 2` and strict
positivity when `∀ k, 1 ≤ d k` under an orthonormal-unimodular Smith factorization. -/
theorem det_intGram_eq_torsionCard_sq {a r : ℕ} {B : Matrix (Fin a) (Fin r) ℤ}
    {U : Matrix (Fin a) (Fin r) ℝ} {d : Fin r → ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (hU : IsOrthonormal U) (hV : IsUnimodular V) (hd : ∀ k : Fin r, 1 ≤ d k)
    (hfac : realMat B = U * smithDiag d * realMat V) :
    (intGram B).det = (torsionCard d : ℤ) ^ 2 ∧ 0 < (intGram B).det := by
  have hreal := (det_realGram_eq_torsionCard_sq hU hV hfac).2
  rw [← realMat_intGram, det_realMat] at hreal
  have hint : (intGram B).det = (torsionCard d : ℤ) ^ 2 := by exact_mod_cast hreal
  refine ⟨hint, ?_⟩
  rw [hint]
  have h1 : (1 : ℤ) ≤ (torsionCard d : ℤ) := by exact_mod_cast one_le_torsionCard hd
  positivity
/-- Gabber–Soulé selected-column Smith subbasis data for an `a × b` cellular boundary matrix. -/
structure SmithSubbasis (a b r : ℕ) where
  /-- Ambient `a × b` cellular boundary matrix `D_{p+1}`. -/
  boundary : Matrix (Fin a) (Fin b) ℤ
  /-- Injective index map selecting `r` independent `(p+1)`-cells. -/
  colSel : Fin r → Fin b
  /-- Orthonormal basis `U ∈ M_{a × r}(ℝ)` for `im_ℝ(D_{p+1})`. -/
  orthoBasis : Matrix (Fin a) (Fin r) ℝ
  /-- Nonzero Smith normal form invariant factors `d₁, …, dᵣ`. -/
  invFactors : Fin r → ℕ
  /-- Nonsingular integer transition matrix `M ∈ M_{r × r}(ℤ)` from the saturated Smith basis. -/
  transMat : Matrix (Fin r) (Fin r) ℤ
/-- Extensionality for `SmithSubbasis`. -/
@[scoped ext] theorem smithSubbasis_ext {a b r : ℕ} {S₁ S₂ : SmithSubbasis a b r}
    (hb : S₁.boundary = S₂.boundary) (hc : S₁.colSel = S₂.colSel)
    (ho : S₁.orthoBasis = S₂.orthoBasis) (hi : S₁.invFactors = S₂.invFactors)
    (ht : S₁.transMat = S₂.transMat) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
/-- The `a × r` integer subbasis matrix `B` extracted from `S.boundary` along `S.colSel`. -/
def subbasisMat {a b r : ℕ} (S : SmithSubbasis a b r) : Matrix (Fin a) (Fin r) ℤ :=
  S.boundary.submatrix _root_.id S.colSel
/-- Entrywise evaluation of `subbasisMat`. -/
@[scoped simp]
theorem subbasisMat_apply {a b r : ℕ} (S : SmithSubbasis a b r) (i : Fin a) (j : Fin r) :
    subbasisMat S i j = S.boundary i (S.colSel j) := rfl
/-- Squared column norm compatibility between `subbasisMat S` and `S.boundary`. -/
theorem colNormSq_subbasisMat_eq {a b r : ℕ} (S : SmithSubbasis a b r) (j : Fin r) :
    colNormSq (realMat (subbasisMat S)) j = colNormSq (realMat S.boundary) (S.colSel j) := rfl
/-- Structural invariants for a Gabber–Soulé selected-column Smith subbasis `S`. -/
def IsSmithSubbasis {a b r : ℕ} (S : SmithSubbasis a b r) : Prop :=
  Function.Injective S.colSel ∧ IsOrthonormal S.orthoBasis ∧ IsSmithChain S.invFactors ∧
    S.transMat.det ≠ 0 ∧
    realMat (subbasisMat S) = S.orthoBasis * smithDiag S.invFactors * realMat S.transMat
/-- Refinement of `IsSmithSubbasis` in which `S.transMat` is unimodular (`det = ±1`). -/
def IsExactSubbasis {a b r : ℕ} (S : SmithSubbasis a b r) : Prop :=
  IsSmithSubbasis S ∧ IsUnimodular S.transMat
/-- Every `IsExactSubbasis` satisfies `IsSmithSubbasis`. -/
theorem isSmithSubbasis_of_isExactSubbasis {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsExactSubbasis S) : IsSmithSubbasis S := hS.1
/-- Rank bound `r ≤ b` deduced from injectivity of `S.colSel`. -/
theorem rank_le_cells_of_isSmithSubbasis {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) : r ≤ b := by
  simpa using Fintype.card_le_of_injective S.colSel hS.1
/-- Exact integer Gram determinant formula `det(Bᵀ B) = (transMat.det)² * |H_tors|²`. -/
theorem det_intGram_subbasisMat_eq {a b r : ℕ} {S : SmithSubbasis a b r} (hS : IsSmithSubbasis S) :
    (intGram (subbasisMat S)).det =
      S.transMat.det ^ 2 * (torsionCard S.invFactors : ℤ) ^ 2 := by
  have hreal := det_realGram_of_ortho_smith_mul hS.2.1 hS.2.2.2.2
  rw [← realMat_intGram, det_realMat] at hreal
  exact_mod_cast hreal
/-- Sublattice index domination `1 ≤ |H_tors|² ≤ det(Bᵀ B)` for any `IsSmithSubbasis`. -/
theorem torsionCard_sq_le_det_intGram {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) :
    (torsionCard S.invFactors : ℤ) ^ 2 ≤ (intGram (subbasisMat S)).det ∧
      0 < (realGram (realMat (subbasisMat S))).det := by
  have h1 : (1 : ℤ) ≤ S.transMat.det ^ 2 := by
    have hpos : 0 < S.transMat.det ^ 2 := sq_pos_of_ne_zero hS.2.2.2.1
    omega
  have htors_nn : (0 : ℤ) ≤ (torsionCard S.invFactors : ℤ) ^ 2 := sq_nonneg _
  have hle : (torsionCard S.invFactors : ℤ) ^ 2 ≤ (intGram (subbasisMat S)).det := by
    rw [det_intGram_subbasisMat_eq hS]
    nlinarith
  refine ⟨hle, ?_⟩
  rw [← realMat_intGram, det_realMat]
  have htors_pos := sq_pos_of_pos (torsionCard_pos_real hS.2.2.1.1)
  have hle_real : (torsionCard S.invFactors : ℝ) ^ 2 ≤ ((intGram (subbasisMat S)).det : ℝ) := by
    exact_mod_cast hle
  linarith
/-- For an `IsExactSubbasis`, `det(Bᵀ B) = |H_tors|²` holds with equality. -/
theorem torsionCard_sq_eq_det_of_exact {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsExactSubbasis S) :
    (intGram (subbasisMat S)).det = (torsionCard S.invFactors : ℤ) ^ 2 := by
  rw [det_intGram_subbasisMat_eq hS.1, det_sq_of_isUnimodular hS.2, one_mul]
/-- Every column of `subbasisMat S` has positive squared norm under `IsSmithSubbasis S`. -/
theorem colNormSq_subbasisMat_pos {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (j : Fin r) :
    0 < colNormSq (realMat (subbasisMat S)) j :=
  colNormSq_pos_of_det_realGram_pos (torsionCard_sq_le_det_intGram hS).2 j
/-- Every `IsExactSubbasis` carries a valid Smith invariant factor chain and unimodular matrix. -/
theorem isSmithChain_and_unimodular_of_exact {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsExactSubbasis S) : IsSmithChain S.invFactors ∧ IsUnimodular S.transMat :=
  ⟨hS.1.2.2.1, hS.2⟩
/-- Compatibility predicate pairing `C : ChainThree` with a Smith subbasis `S` of `C.upperDiff`. -/
def IsChainSubbasis {c₂ c₁ c₀ r : ℕ} (C : ChainThree c₂ c₁ c₀) (S : SmithSubbasis c₁ c₂ r) : Prop :=
  IsChainThree C ∧ S.boundary = C.upperDiff ∧ IsSmithSubbasis S
/-- Under `IsChainSubbasis C S`, `S.orthoBasis` lies inside `ker_ℝ(C.lowerDiff)`. -/
theorem orthoBasis_ker_of_chainSubbasis {c₂ c₁ c₀ r : ℕ} {C : ChainThree c₂ c₁ c₀}
    {S : SmithSubbasis c₁ c₂ r} (hCS : IsChainSubbasis C S) :
    realMat C.lowerDiff * S.orthoBasis = 0 := by
  have hchain' : C.lowerDiff * C.upperDiff = 0 := hCS.1
  have hDB_int : C.lowerDiff * subbasisMat S = 0 := by
    ext i j
    have hmul : (C.lowerDiff * subbasisMat S) i j =
        (C.lowerDiff * C.upperDiff) i (S.colSel j) := by
      simp [subbasisMat, hCS.2.1, Matrix.mul_apply]
    rw [Matrix.zero_apply, hmul, hchain', Matrix.zero_apply]
  have hDB_real : realMat C.lowerDiff * realMat (subbasisMat S) = 0 := by
    rw [← realMat_mul, hDB_int]
    ext i j
    simp [realMat]
  let P : Matrix (Fin r) (Fin r) ℝ := smithDiag S.invFactors * realMat S.transMat
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_mul, det_smithDiag, det_realMat]
    have h1 := torsionCard_pos_real hCS.2.2.2.2.1.1
    have h2 : (S.transMat.det : ℝ) ≠ 0 := by exact_mod_cast hCS.2.2.2.2.2.1
    exact mul_ne_zero (ne_of_gt h1) h2
  have hUP : (realMat C.lowerDiff * S.orthoBasis) * P = 0 := by
    calc
      (realMat C.lowerDiff * S.orthoBasis) * P
        = realMat C.lowerDiff * (S.orthoBasis * smithDiag S.invFactors * realMat S.transMat) := by
          simp only [P, Matrix.mul_assoc]
      _ = realMat C.lowerDiff * realMat (subbasisMat S) := by rw [← hCS.2.2.2.2.2.2]
      _ = 0 := hDB_real
  have hsmul : P.det • (realMat C.lowerDiff * S.orthoBasis) = 0 := by
    have hadj : ((realMat C.lowerDiff * S.orthoBasis) * P) * P.adjugate = 0 := by
      rw [hUP, Matrix.zero_mul]
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hadj
    exact hadj
  exact (smul_eq_zero.mp hsmul).resolve_left hP_det
/-! ### 4. Gabber–Soulé logarithmic torsion majorant, prime threshold, and graded complexes -/
/-- Logarithmic torsion order `log |H_tors| = log (∏_{k=1}^r d_k)`. -/
noncomputable def logTorsion {r : ℕ} (d : Fin r → ℕ) : ℝ := Real.log (torsionCard d : ℝ)
/-- Half-logarithm `(1/2) log det(Bᵀ B)` of the restricted integer Gram determinant. -/
noncomputable def halfLogDet {a r : ℕ} (B : Matrix (Fin a) (Fin r) ℤ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (realGram (realMat B)).det
/-- Half-sum of logarithmic squared Euclidean column norms `(1/2) ∑_{j=1}^r log ‖B e_j‖₂²`. -/
noncomputable def colLogSum {a r : ℕ} (B : Matrix (Fin a) (Fin r) ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin r, Real.log (colNormSq (realMat B) j)
/-- Gabber–Soulé cellular incidence logarithmic majorant
`(1/2) (#Σ_{p+1}) log (max_σ deg₁(D, σ)²)`. -/
noncomputable def cellMajorant {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℤ) : ℝ :=
  (1 / 2 : ℝ) * (b : ℝ) * Real.log ((maxIncidDeg D : ℝ) ^ 2)
/-- Nonnegativity and simplified form `(#Σ_{p+1}) * log (maxIncidDeg D)` of `cellMajorant D` when
`1 ≤ maxIncidDeg D`. -/
theorem cellMajorant_nonneg_and_eq {a b : ℕ} {D : Matrix (Fin a) (Fin b) ℤ}
    (hdeg : 1 ≤ maxIncidDeg D) :
    0 ≤ cellMajorant D ∧ cellMajorant D = (b : ℝ) * Real.log (maxIncidDeg D : ℝ) := by
  have heq : cellMajorant D = (b : ℝ) * Real.log (maxIncidDeg D : ℝ) := by
    rw [cellMajorant, Real.log_pow]
    ring
  refine ⟨?_, heq⟩
  rw [heq]
  have h1 : (1 : ℝ) ≤ (maxIncidDeg D : ℝ) := by exact_mod_cast hdeg
  exact mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg h1)
/-- First step of the Gabber–Soulé logarithmic chain: `log |H_tors| ≤ (1/2) log det(Bᵀ B)`. -/
theorem logTorsion_le_halfLogDet {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) : logTorsion S.invFactors ≤ halfLogDet (subbasisMat S) := by
  have hsq_pos := sq_pos_of_pos (torsionCard_pos_real hS.2.2.1.1)
  have hle_real : (torsionCard S.invFactors : ℝ) ^ 2 ≤
      (realGram (realMat (subbasisMat S))).det := by
    rw [← realMat_intGram, det_realMat]
    exact_mod_cast (torsionCard_sq_le_det_intGram hS).1
  have hlog := Real.log_le_log hsq_pos hle_real
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [logTorsion, halfLogDet]
  linarith
/-- Under `IsExactSubbasis S`, `log |H_tors| = (1/2) log det(Bᵀ B)` holds with equality. -/
theorem logTorsion_eq_halfLogDet_of_exact {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsExactSubbasis S) : logTorsion S.invFactors = halfLogDet (subbasisMat S) := by
  have hdet : (realGram (realMat (subbasisMat S))).det =
      (torsionCard S.invFactors : ℝ) ^ 2 := by
    rw [← realMat_intGram, det_realMat]
    exact_mod_cast torsionCard_sq_eq_det_of_exact hS
  rw [halfLogDet, hdet, Real.log_pow, logTorsion]
  ring
/-- Second step of the Gabber–Soulé logarithmic chain (Hadamard step):
`(1/2) log det(Bᵀ B) ≤ (1/2) ∑_{j=1}^r log ‖B e_j‖₂²`. -/
theorem halfLogDet_le_colLogSum {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) : halfLogDet (subbasisMat S) ≤ colLogSum (subbasisMat S) := by
  have hlog := Real.log_le_log (torsionCard_sq_le_det_intGram hS).2
    (det_realGram_le_prod_colNormSq (realMat (subbasisMat S)))
  have hcol_ne : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      colNormSq (realMat (subbasisMat S)) j ≠ 0 :=
    fun j _ ↦ ne_of_gt (colNormSq_subbasisMat_pos hS j)
  rw [Real.log_prod hcol_ne] at hlog
  rw [halfLogDet, colLogSum]
  linarith
/-- Third step of the Gabber–Soulé logarithmic chain (incidence degree majorant). -/
theorem colLogSum_le_cellMajorant {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg S.boundary) :
    colLogSum (subbasisMat S) ≤ cellMajorant S.boundary := by
  have hsum_le : ∑ j : Fin r, Real.log (colNormSq (realMat (subbasisMat S)) j) ≤
      (r : ℝ) * Real.log ((maxIncidDeg S.boundary : ℝ) ^ 2) := by
    calc
      ∑ j : Fin r, Real.log (colNormSq (realMat (subbasisMat S)) j)
        ≤ ∑ _j : Fin r, Real.log ((maxIncidDeg S.boundary : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle_j : colNormSq (realMat (subbasisMat S)) j ≤
              (maxIncidDeg S.boundary : ℝ) ^ 2 := by
            rw [colNormSq_subbasisMat_eq]
            exact colNormSq_le_maxIncidDeg_sq S.boundary (S.colSel j)
          exact Real.log_le_log (colNormSq_subbasisMat_pos hS j) hle_j
      _ = (r : ℝ) * Real.log ((maxIncidDeg S.boundary : ℝ) ^ 2) := by simp
  have hrb : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast rank_le_cells_of_isSmithSubbasis hS
  have hlog_nn : 0 ≤ Real.log ((maxIncidDeg S.boundary : ℝ) ^ 2) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (maxIncidDeg S.boundary : ℝ) := by exact_mod_cast hdeg
    nlinarith
  have hmul_le := mul_le_mul_of_nonneg_right hrb hlog_nn
  rw [colLogSum, cellMajorant]
  linarith
/-- **Gabber–Soulé Logarithmic Homology Torsion Majorant**: complete three-step chain of guarded
logarithmic inequalities bounding `log |H_p(C_*, ℤ)_tors|`. -/
theorem gabber_soule_log_torsion_chain {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg S.boundary) :
    logTorsion S.invFactors ≤ halfLogDet (subbasisMat S) ∧
      halfLogDet (subbasisMat S) ≤ colLogSum (subbasisMat S) ∧
      colLogSum (subbasisMat S) ≤ cellMajorant S.boundary :=
  ⟨logTorsion_le_halfLogDet hS, halfLogDet_le_colLogSum hS, colLogSum_le_cellMajorant hS hdeg⟩
/-- Unpacked explicit `Real.log` end-to-end Gabber–Soulé majorant. -/
theorem log_torsionCard_le_majorant {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg S.boundary) :
    Real.log (torsionCard S.invFactors : ℝ) ≤
      (1 / 2 : ℝ) * (b : ℝ) * Real.log ((maxIncidDeg S.boundary : ℝ) ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := gabber_soule_log_torsion_chain hS hdeg
  exact (h1.trans h2).trans h3
/-- Multiplicative Gabber–Soulé torsion cardinality bound:
`|H_tors| ≤ (maxIncidDeg D)^r ≤ (maxIncidDeg D)^b` for `1 ≤ maxIncidDeg D`. -/
theorem torsionCard_le_maxIncidDeg_pow {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg S.boundary) :
    torsionCard S.invFactors ≤ (maxIncidDeg S.boundary) ^ r ∧
      (maxIncidDeg S.boundary) ^ r ≤ (maxIncidDeg S.boundary) ^ b := by
  have hsq_real : (torsionCard S.invFactors : ℝ) ^ 2 ≤
      ((maxIncidDeg S.boundary : ℝ) ^ 2) ^ r := by
    calc
      (torsionCard S.invFactors : ℝ) ^ 2
        ≤ (realGram (realMat (subbasisMat S))).det := by
          rw [← realMat_intGram, det_realMat]
          exact_mod_cast (torsionCard_sq_le_det_intGram hS).1
      _ ≤ ∏ j : Fin r, colNormSq (realMat (subbasisMat S)) j :=
          det_realGram_le_prod_colNormSq (realMat (subbasisMat S))
      _ ≤ ∏ _j : Fin r, (maxIncidDeg S.boundary : ℝ) ^ 2 := by
          refine fin_prod_le_prod _ _ (fun j ↦ colNormSq_nonneg _ j) fun j ↦ ?_
          rw [colNormSq_subbasisMat_eq]
          exact colNormSq_le_maxIncidDeg_sq S.boundary (S.colSel j)
      _ = ((maxIncidDeg S.boundary : ℝ) ^ 2) ^ r := by simp
  have hrew : ((maxIncidDeg S.boundary : ℝ) ^ 2) ^ r =
      (((maxIncidDeg S.boundary) ^ r : ℕ) : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hrew] at hsq_real
  have hsq_nat : (torsionCard S.invFactors) ^ 2 ≤ ((maxIncidDeg S.boundary) ^ r) ^ 2 := by
    exact_mod_cast hsq_real
  have h1 : torsionCard S.invFactors ≤ (maxIncidDeg S.boundary) ^ r := by
    by_contra hlt
    have hpow := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) two_ne_zero
    omega
  exact ⟨h1, Nat.pow_le_pow_right hdeg (rank_le_cells_of_isSmithSubbasis hS)⟩
/-- **Gabber–Soulé Prime-Power Torsion Exponent Bound**: if `ℓ` is prime (`ℓ ≥ 2`) and
`ℓ ^ ν ∣ |H_p(C_*, ℤ)_tors|`, then `ν log ℓ ≤ (1/2) (#Σ_{p+1}) log (max_σ deg₁(D, σ)²)`. -/
theorem prime_pow_log_le_cellMajorant {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg S.boundary)
    {ℓ ν : ℕ} (hℓ : Nat.Prime ℓ) (hdvd : ℓ ^ ν ∣ torsionCard S.invFactors) :
    (ν : ℝ) * Real.log (ℓ : ℝ) ≤ cellMajorant S.boundary := by
  have htors_pos : 0 < torsionCard S.invFactors :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_torsionCard hS.2.2.1.1)
  have hle_real : (ℓ : ℝ) ^ ν ≤ (torsionCard S.invFactors : ℝ) := by
    exact_mod_cast Nat.le_of_dvd htors_pos hdvd
  have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ ν := pow_pos (by exact_mod_cast hℓ.pos) ν
  have hlog : (ν : ℝ) * Real.log (ℓ : ℝ) ≤ logTorsion S.invFactors := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpow_pos hle_real
  exact hlog.trans (log_torsionCard_le_majorant hS hdeg)
/-- **Gabber–Soulé Prime-Free Threshold**: no integer `m > (maxIncidDeg D)^b` divides
`torsionCard S.invFactors` when `1 ≤ maxIncidDeg D`. -/
theorem not_dvd_torsionCard_of_gt_pow {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg S.boundary)
    {m : ℕ} (hm : (maxIncidDeg S.boundary) ^ b < m) :
    ¬ (m ∣ torsionCard S.invFactors) := by
  intro hdvd
  have htors_pos : 0 < torsionCard S.invFactors :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_torsionCard hS.2.2.1.1)
  have hle1 : m ≤ torsionCard S.invFactors := Nat.le_of_dvd htors_pos hdvd
  obtain ⟨hr1, hr2⟩ := torsionCard_le_maxIncidDeg_pow hS hdeg
  have hle2 := hr1.trans hr2
  omega
/-- Every prime `ℓ > (maxIncidDeg D)^b` is coprime to `|H_p(C_*, ℤ)_tors|` and divides none of the
Smith invariant factors `d₁, …, dᵣ`. -/
theorem coprime_torsionCard_of_prime_gt {a b r : ℕ} {S : SmithSubbasis a b r}
    (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg S.boundary)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hgt : (maxIncidDeg S.boundary) ^ b < ℓ) :
    Nat.Coprime ℓ (torsionCard S.invFactors) ∧ ∀ k : Fin r, ¬ (ℓ ∣ S.invFactors k) := by
  have hndvd := not_dvd_torsionCard_of_gt_pow hS hdeg hgt
  refine ⟨hℓ.coprime_iff_not_dvd.mpr hndvd, fun k hk ↦ hndvd ?_⟩
  exact dvd_trans hk (Finset.dvd_prod_of_mem S.invFactors (Finset.mem_univ k))
/-- A finite-dimensional graded integral cellular chain complex of top cellular dimension `d` and
cell-orbit counts `σ : Fin (d + 1) → ℕ`. -/
structure GradedChain {d : ℕ} (σ : Fin (d + 1) → ℕ) where
  /-- Degreewise cellular boundary matrix `D_{p+1} : ℤ^{σ(p+1)} → ℤ^{σ(p)}` for `0 ≤ p < d`. -/
  diff : (p : Fin d) →
    Matrix (Fin (σ ⟨p.1, Nat.lt_succ_of_lt p.2⟩)) (Fin (σ ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) ℤ
/-- Extensionality for `GradedChain`. -/
@[scoped ext] theorem gradedChain_ext {d : ℕ} {σ : Fin (d + 1) → ℕ} {G₁ G₂ : GradedChain σ}
    (hdiff : G₁.diff = G₂.diff) : G₁ = G₂ := by
  cases G₁
  cases G₂
  congr
/-- Chain-complex relation `D_p D_{p+1} = 0` across every adjacent pair of homological degrees. -/
def IsGradedChain {d : ℕ} {σ : Fin (d + 1) → ℕ} (G : GradedChain σ) : Prop :=
  ∀ (p : ℕ) (hp : p + 2 ≤ d), G.diff ⟨p, by omega⟩ * G.diff ⟨p + 1, by omega⟩ = 0
/-- Three-term cellular chain slice at adjacent degrees `(p + 2, p + 1, p)` of `G : GradedChain σ`.
-/
def degreeSlice {d : ℕ} {σ : Fin (d + 1) → ℕ} (G : GradedChain σ) (p : ℕ) (hp : p + 2 ≤ d) :
    ChainThree (σ ⟨p + 2, by omega⟩) (σ ⟨p + 1, by omega⟩) (σ ⟨p, by omega⟩) where
  upperDiff := G.diff ⟨p + 1, by omega⟩
  lowerDiff := G.diff ⟨p, by omega⟩
/-- Every adjacent three-term slice `degreeSlice G p hp` of `IsGradedChain G` satisfies
`IsChainThree`. -/
theorem isChainThree_degreeSlice {d : ℕ} {σ : Fin (d + 1) → ℕ} {G : GradedChain σ}
    (hG : IsGradedChain G) (p : ℕ) (hp : p + 2 ≤ d) : IsChainThree (degreeSlice G p hp) := hG p hp
/-- Uniform Gabber–Soulé logarithmic torsion bound and prime-free threshold across every
homological degree `p : Fin d` of a graded cellular chain complex `G`. -/
theorem graded_log_torsion_and_prime_free {d : ℕ} {σ : Fin (d + 1) → ℕ} (G : GradedChain σ)
    (p : Fin d) {r : ℕ}
    {S : SmithSubbasis (σ ⟨p.1, Nat.lt_succ_of_lt p.2⟩) (σ ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩) r}
    (hbd : S.boundary = G.diff p) (hS : IsSmithSubbasis S) (hdeg : 1 ≤ maxIncidDeg (G.diff p))
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hgt : (maxIncidDeg (G.diff p)) ^ (σ ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩) < ℓ) :
    logTorsion S.invFactors ≤ cellMajorant (G.diff p) ∧
      Nat.Coprime ℓ (torsionCard S.invFactors) := by
  have hdeg' : 1 ≤ maxIncidDeg S.boundary := hbd.symm ▸ hdeg
  have hgt' : (maxIncidDeg S.boundary) ^ (σ ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩) < ℓ :=
    hbd.symm ▸ hgt
  refine ⟨?_, (coprime_torsionCard_of_prime_gt hS hdeg' hℓ hgt').1⟩
  rw [← hbd]
  exact log_torsionCard_le_majorant hS hdeg'
/-! ### 5. Sharpness counterexamples -/
private theorem isOrthonormal_of_int {a r : ℕ} {U : Matrix (Fin a) (Fin r) ℤ}
    (hU : Uᵀ * U = 1) : IsOrthonormal (realMat U) := by
  change (realMat U)ᵀ * realMat U = 1
  rw [← realMat_transpose, ← realMat_mul, hU]
  ext j k
  simp [realMat, Matrix.one_apply]
private theorem isOrthogonal_of_intGram {a r : ℕ} {B : Matrix (Fin a) (Fin r) ℤ}
    (hB : ∀ j k : Fin r, j ≠ k → (Bᵀ * B) j k = 0) : IsOrthogonal (realMat B) := by
  intro j k hjk
  have h0 : intGram B j k = 0 := hB j k hjk
  have hr := congrFun (congrFun (realMat_intGram B) j) k
  rw [realMat_apply, h0, Int.cast_zero] at hr
  exact hr.symm
/-- Non-scalar diagonal integer Smith boundary matrix `diag(2, 6)` realizing Hadamard equality. -/
def diagSmithMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 6]]
/-- Exact orthogonality, Gram determinant, and logarithmic equality for `diagSmithMat`. -/
theorem diagSmithMat_exact_equality : IsOrthogonal (realMat diagSmithMat) ∧
      (intGram diagSmithMat).det = 144 ∧
      halfLogDet diagSmithMat = colLogSum diagSmithMat := by
  have horth : IsOrthogonal (realMat diagSmithMat) := isOrthogonal_of_intGram (by decide)
  have hdet_i : (intGram diagSmithMat).det = 144 := by decide
  refine ⟨horth, hdet_i, ?_⟩
  have hdet_r : (realGram (realMat diagSmithMat)).det = 144 := by
    rw [← realMat_intGram, det_realMat, hdet_i]
    norm_num
  have hc0 : colNormSq (realMat diagSmithMat) 0 = 4 := by
    norm_num [colNormSq, diagSmithMat, realMat, Fin.sum_univ_two]
  have hc1 : colNormSq (realMat diagSmithMat) 1 = 36 := by
    norm_num [colNormSq, diagSmithMat, realMat, Fin.sum_univ_two]
  rw [halfLogDet, colLogSum, hdet_r, Fin.sum_univ_two, hc0, hc1]
  have h144 : (144 : ℝ) = 4 * 36 := by norm_num
  rw [h144, Real.log_mul (by norm_num) (by norm_num)]
/-- Non-diagonal orthogonal integer Hadamard boundary matrix realizing equality in both Hadamard's
inequality and the logarithmic torsion bound. -/
def orthoHadamardMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => -1
    | _, _ => 1
/-- Exact orthogonality, Gram determinant, and logarithmic equality for `orthoHadamardMat`. -/
theorem orthoHadamardMat_exact_equality : IsOrthogonal (realMat orthoHadamardMat) ∧
      (intGram orthoHadamardMat).det = 4 ∧
      halfLogDet orthoHadamardMat = colLogSum orthoHadamardMat := by
  have horth : IsOrthogonal (realMat orthoHadamardMat) := isOrthogonal_of_intGram (by decide)
  have hdet_i : (intGram orthoHadamardMat).det = 4 := by decide
  refine ⟨horth, hdet_i, ?_⟩
  have hdet_r : (realGram (realMat orthoHadamardMat)).det = 4 := by
    rw [← realMat_intGram, det_realMat, hdet_i]
    norm_num
  have hc0 : colNormSq (realMat orthoHadamardMat) 0 = 2 := by
    norm_num [colNormSq, orthoHadamardMat, realMat, Fin.sum_univ_two]
  have hc1 : colNormSq (realMat orthoHadamardMat) 1 = 2 := by
    norm_num [colNormSq, orthoHadamardMat, realMat, Fin.sum_univ_two]
  rw [halfLogDet, colLogSum, hdet_r, Fin.sum_univ_two, hc0, hc1]
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h4, Real.log_mul two_ne_zero two_ne_zero]
/-- Sheared `3 × 2` cellular `1`-boundary matrix whose columns share a vertex (`3 < 4`). -/
def shearedDiffMat : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, _ => 1
    | 1, 0 => -1
    | 2, 1 => -1
    | _, _ => 0
/-- Strict integer, real, and logarithmic Hadamard inequalities on `shearedDiffMat`. -/
theorem shearedDiffMat_strict_hadamard : (intGram shearedDiffMat).det = 3 ∧
      ∏ j : Fin 2, intColSq shearedDiffMat j = 4 ∧
      halfLogDet shearedDiffMat < colLogSum shearedDiffMat := by
  have hdet_i : (intGram shearedDiffMat).det = 3 := by decide
  have hprod_i : ∏ j : Fin 2, intColSq shearedDiffMat j = 4 := by decide
  refine ⟨hdet_i, hprod_i, ?_⟩
  have hdet_r : (realGram (realMat shearedDiffMat)).det = 3 := by
    rw [← realMat_intGram, det_realMat, hdet_i]
    norm_num
  have hc0 : colNormSq (realMat shearedDiffMat) 0 = 2 := by
    norm_num [colNormSq, shearedDiffMat, realMat, Fin.sum_univ_three]
  have hc1 : colNormSq (realMat shearedDiffMat) 1 = 2 := by
    norm_num [colNormSq, shearedDiffMat, realMat, Fin.sum_univ_three]
  rw [halfLogDet, colLogSum, hdet_r, Fin.sum_univ_two, hc0, hc1]
  have h4 : Real.log 2 + Real.log 2 = Real.log 4 := by
    rw [← Real.log_mul two_ne_zero two_ne_zero]
    norm_num
  rw [h4]
  have hlt : Real.log 3 < Real.log 4 := Real.log_lt_log (by positivity) (by norm_num)
  linarith
/-- Family of `2 × 2` cellular `1`-boundary matrices with fixed `#Σ₁ = 2` and multiplicity `k`. -/
def highMultDiff (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![0, (k : ℤ)]]
/-- Selected-column Smith subbasis for `highMultDiff k` with invariant factors `(1, k)`. -/
noncomputable def highMultSubbasis (k : ℕ) : SmithSubbasis 2 2 2 where
  boundary := highMultDiff k
  colSel := ![0, 1]
  orthoBasis := 1
  invFactors := ![1, k]
  transMat := Matrix.of ![![1, 2], ![0, 1]]
/-- For every `1 ≤ k`, `highMultSubbasis k` is an exact unimodular Smith subbasis with
`|H_0(C_*, ℤ)_tors| = k` and `maxIncidDeg = k + 2`. -/
theorem isExactSubbasis_highMult {k : ℕ} (hk : 1 ≤ k) : IsExactSubbasis (highMultSubbasis k) ∧
      torsionCard (highMultSubbasis k).invFactors = k ∧
      maxIncidDeg (highMultDiff k) = k + 2 := by
  have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 2) := by decide
  have horth : IsOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [IsOrthonormal]
  have hchain : IsSmithChain (![1, k] : Fin 2 → ℕ) := by
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases j
      · exact le_rfl
      · exact hk
    · fin_cases i
      · fin_cases j
        · exact dvd_rfl
        · exact one_dvd k
      · fin_cases j
        · exact False.elim (Nat.not_succ_le_zero 0 hij)
        · exact dvd_rfl
  have hunim : IsUnimodular (Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℤ) :=
    Or.inl (by decide)
  have hdet_ne : (Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by decide
  have hfac : realMat (subbasisMat (highMultSubbasis k)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * smithDiag ![1, k] *
        realMat (Matrix.of ![![1, 2], ![0, 1]]) := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [subbasisMat, highMultSubbasis, highMultDiff, smithDiag, realMat, Matrix.mul_apply,
          Fin.sum_univ_two]
      · simp [subbasisMat, highMultSubbasis, highMultDiff, smithDiag, realMat, Matrix.mul_apply,
          Fin.sum_univ_two]
    · fin_cases j
      · simp [subbasisMat, highMultSubbasis, highMultDiff, smithDiag, realMat, Matrix.mul_apply,
          Fin.sum_univ_two]
      · simp [subbasisMat, highMultSubbasis, highMultDiff, smithDiag, realMat, Matrix.mul_apply,
          Fin.sum_univ_two]
  have htors : torsionCard (highMultSubbasis k).invFactors = k := by
    simp [highMultSubbasis, torsionCard, Fin.prod_univ_two]
  have hdeg : maxIncidDeg (highMultDiff k) = k + 2 := by
    have hd0 : incidDeg (highMultDiff k) 0 = 1 := by simp [incidDeg, highMultDiff, Fin.sum_univ_two]
    have hd1 : incidDeg (highMultDiff k) 1 = 2 + k := by
      simp [incidDeg, highMultDiff, Fin.sum_univ_two]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [maxIncidDeg, huniv, Finset.sup_insert, Finset.sup_singleton, hd0, hd1]
    omega
  exact ⟨⟨⟨hinj, horth, hchain, hdet_ne, hfac⟩, hunim⟩, htors, hdeg⟩
/-- Necessity of bounded cellular incidence multiplicity: although `#Σ₁ = 2` is fixed across the
family `highMultSubbasis k`, `log |H_0(C_*, ℤ)_tors| = log k` exceeds every real bound `M`. -/
theorem unbounded_logTorsion_highMult (M : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧ M < logTorsion (highMultSubbasis k).invFactors := by
  let k : ℕ := Nat.ceil (Real.exp M) + 2
  refine ⟨k, by omega, ?_⟩
  have hk_gt : Real.exp M < (k : ℝ) := by
    have hle : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil (Real.exp M)
    have hcast : (k : ℝ) = (Nat.ceil (Real.exp M) : ℝ) + 2 := by exact_mod_cast rfl
    linarith
  have htors := (isExactSubbasis_highMult (by omega : 1 ≤ k)).2.1
  rw [logTorsion, htors, ← Real.log_exp M]
  exact Real.log_lt_log (Real.exp_pos M) hk_gt
/-- Three-term non-chain cellular pair `ℤ² → ℤ³ → ℤ²` violating `D₁ D₂ = 0`. -/
def brokenChain : ChainThree 2 3 2 where
  upperDiff := Matrix.of ![![1, 0], ![1, -1], ![0, 1]]
  lowerDiff := Matrix.of ![![1, 2, 0], ![0, 1, -1]]
/-- Explicit nonzero composite entry `(D₁ D₂)₀₀ = 3` of `brokenChain`. -/
@[scoped simp] theorem brokenChain_comp_entry :
    (ChainThree.lowerDiff brokenChain * ChainThree.upperDiff brokenChain) 0 0 = 3 := by decide
/-- When `D₁ D₂ ≠ 0`, `IsChainThree` fails and `im(D₂)` is not contained in `ker(D₁)`. -/
theorem brokenChain_not_range_le_ker : ¬ IsChainThree brokenChain ∧
      ¬ (LinearMap.range (boundaryMap brokenChain.upperDiff) ≤
          LinearMap.ker (boundaryMap brokenChain.lowerDiff)) := by
  have hnot : ¬ IsChainThree brokenChain := by
    change brokenChain.lowerDiff * brokenChain.upperDiff ≠ 0
    decide
  exact ⟨hnot, fun hle ↦ hnot ((isChainThree_iff_range_le_ker brokenChain).mpr hle)⟩
/-! ### 6. Closed multi-rank Voronoi and Soulé cellular chain realizations -/
/-- Closed three-term Voronoi-type chain complex `ℤ³ → ℤ⁴ → ℤ²` with invariant factors `(2, 6)`
and `|H_{1, tors}| = 12`. -/
def voronoiChain : ChainThree 3 4 2 where
  upperDiff := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 6 else if i.1 = 0 then 2
    else if i.1 = 2 ∧ j.1 = 0 then -12 else if i.1 = 2 ∧ j.1 = 1 then -6 else 0
  lowerDiff := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then 2 else if i.1 = 0 ∧ j.1 = 3 then -1
    else if i.1 = 1 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 3 then 3 else 0
/-- Closed selected-column Smith subbasis for `voronoiChain.upperDiff` with `(2, 6)`. -/
noncomputable def voronoiSubbasis : SmithSubbasis 4 3 2 where
  boundary := voronoiChain.upperDiff
  colSel := ![0, 1]
  orthoBasis := realMat (Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 2 ∧ j.1 = 1 then -1 else 0)
  invFactors := ![2, 6]
  transMat := Matrix.of ![![3, 1], ![2, 1]]
/-- Closed two-dimensional graded cellular chain complex realizing `voronoiChain`. -/
def voronoiGraded : GradedChain (fun k : Fin 3 ↦ if k.1 = 0 then 2 else if k.1 = 1 then 4 else 3)
    where
  diff p := match p with | ⟨0, _⟩ => voronoiChain.lowerDiff | ⟨1, _⟩ => voronoiChain.upperDiff
/-- Canonical `Inhabited` instance on `ChainThree 3 4 2` via `voronoiChain`. -/
scoped instance instInhabitedChain : Inhabited (ChainThree 3 4 2) := ⟨voronoiChain⟩
/-- Canonical `Inhabited` instance on `SmithSubbasis 4 3 2` via `voronoiSubbasis`. -/
noncomputable scoped instance instInhabitedSubbasis : Inhabited (SmithSubbasis 4 3 2) :=
  ⟨voronoiSubbasis⟩
/-- Canonical `Inhabited` instance on `GradedChain` via `voronoiGraded`. -/
scoped instance instInhabitedGraded :
    Inhabited (GradedChain (fun k : Fin 3 ↦ if k.1 = 0 then 2 else if k.1 = 1 then 4 else 3)) :=
  ⟨voronoiGraded⟩
/-- `voronoiChain` and `voronoiGraded` satisfy the integral chain-complex relation `D₁ D₂ = 0`. -/
theorem isChainThree_voronoi : IsChainThree voronoiChain ∧ IsGradedChain voronoiGraded := by
  have hc : IsChainThree voronoiChain := by
    change voronoiChain.lowerDiff * voronoiChain.upperDiff = 0
    decide
  refine ⟨hc, fun p hp ↦ ?_⟩
  have hp0 : p = 0 := by omega
  subst hp0
  exact hc
/-- Exact cycle-kernel lattice characterization `ker(D₁) = {v | v₁ = 0 ∧ v₃ = 0}` for
`voronoiChain`. -/
theorem voronoi_ker_iff (v : Fin 4 → ℤ) :
    v ∈ LinearMap.ker (boundaryMap voronoiChain.lowerDiff) ↔ v 1 = 0 ∧ v 3 = 0 := by
  rw [LinearMap.mem_ker, boundaryMap_apply]
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [voronoiChain, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Pi.zero_apply] at h0 h1
    change 0 * v 0 + 2 * v 1 + 0 * v 2 + -1 * v 3 = 0 at h0
    change 0 * v 0 + 1 * v 1 + 0 * v 2 + 3 * v 3 = 0 at h1
    omega
  · rintro ⟨hv1, hv3⟩
    ext i
    fin_cases i
    · simp [voronoiChain, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv3]
    · simp [voronoiChain, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv3]
/-- Exact boundary-image lattice characterization for `voronoiChain`, identifying
`H₁(voronoiChain, ℤ) = ker(D₁)/im(D₂)` with `(ℤ/2ℤ) ⊕ (ℤ/6ℤ)`. -/
theorem voronoi_range_iff (v : Fin 4 → ℤ) :
    v ∈ LinearMap.range (boundaryMap voronoiChain.upperDiff) ↔
      v 1 = 0 ∧ v 3 = 0 ∧ (2 : ℤ) ∣ v 0 ∧ (6 : ℤ) ∣ v 2 := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_, ⟨3 * u 0 + u 1 + u 2, ?_⟩, ⟨-(2 * u 0 + u 1), ?_⟩⟩
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct]
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct]
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · rintro ⟨hv1, hv3, ⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![0, -b, a + b], ?_⟩
    ext i
    fin_cases i
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ha]
      ring
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct, hv1]
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hb]
    · simp [boundaryMap, voronoiChain, Matrix.mulVec, dotProduct, hv3]
/-- `voronoiSubbasis` is a valid exact chain subbasis of `voronoiChain`. -/
theorem isExactSubbasis_voronoi :
    IsExactSubbasis voronoiSubbasis ∧ IsChainSubbasis voronoiChain voronoiSubbasis := by
  have hinj : Function.Injective voronoiSubbasis.colSel := by decide
  have horth : IsOrthonormal voronoiSubbasis.orthoBasis := isOrthonormal_of_int (by decide)
  have hchain : IsSmithChain voronoiSubbasis.invFactors := by
    change (∀ k : Fin 2, 1 ≤ (![2, 6] : Fin 2 → ℕ) k) ∧
      ∀ j k : Fin 2, j ≤ k → (![2, 6] : Fin 2 → ℕ) j ∣ (![2, 6] : Fin 2 → ℕ) k
    decide
  have hunim : IsUnimodular voronoiSubbasis.transMat := Or.inl (by decide)
  have hdet_ne : voronoiSubbasis.transMat.det ≠ 0 := by decide
  have hfac : realMat (subbasisMat voronoiSubbasis) =
      voronoiSubbasis.orthoBasis * smithDiag voronoiSubbasis.invFactors *
        realMat voronoiSubbasis.transMat := by
    let U₀ : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 2 ∧ j.1 = 1 then -1 else 0
    have hint : subbasisMat voronoiSubbasis =
        U₀ * Matrix.diagonal (![2, 6] : Fin 2 → ℤ) * voronoiSubbasis.transMat := by decide
    have hdiag : realMat (Matrix.diagonal (![2, 6] : Fin 2 → ℤ)) =
        smithDiag voronoiSubbasis.invFactors := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        fin_cases j
        · simp [realMat, smithDiag, voronoiSubbasis]
        · simp [realMat, smithDiag, voronoiSubbasis]
      · simp [realMat, smithDiag, Matrix.diagonal_apply_ne _ hjk]
    have hmap := congrArg realMat hint
    rw [realMat_mul, realMat_mul, hdiag] at hmap
    exact hmap
  have hS : IsSmithSubbasis voronoiSubbasis := ⟨hinj, horth, hchain, hdet_ne, hfac⟩
  exact ⟨⟨hS, hunim⟩, ⟨isChainThree_voronoi.1, rfl, hS⟩⟩
/-- Closed quantitative invariants and prime-free threshold for `voronoiSubbasis`:
`|H_{1, tors}| = 12`, `det(B₂ᵀ B₂) = 144`, `maxIncidDeg = 18`, and prime-freeness for `ℓ > 5832`. -/
theorem voronoi_torsion_and_threshold : torsionCard voronoiSubbasis.invFactors = 12 ∧
      (intGram (subbasisMat voronoiSubbasis)).det = 144 ∧
      (∀ ℓ : ℕ, Nat.Prime ℓ → 5832 < ℓ →
        Nat.Coprime ℓ (torsionCard voronoiSubbasis.invFactors)) := by
  have htors : torsionCard voronoiSubbasis.invFactors = 12 := by decide
  have hdet : (intGram (subbasisMat voronoiSubbasis)).det = 144 := by decide
  have hdeg : maxIncidDeg voronoiSubbasis.boundary = 18 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hd0 : incidDeg voronoiSubbasis.boundary 0 = 18 := by decide
    have hd1 : incidDeg voronoiSubbasis.boundary 1 = 8 := by decide
    have hd2 : incidDeg voronoiSubbasis.boundary 2 = 2 := by decide
    rw [maxIncidDeg, huniv, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
      hd0, hd1, hd2]
    decide
  refine ⟨htors, hdet, fun ℓ hℓ hgt ↦ ?_⟩
  have hdeg1 : 1 ≤ maxIncidDeg voronoiSubbasis.boundary := hdeg.symm ▸ (by decide : 1 ≤ 18)
  have hgt' : (maxIncidDeg voronoiSubbasis.boundary) ^ 3 < ℓ := hdeg.symm ▸ hgt
  exact (coprime_torsionCard_of_prime_gt isExactSubbasis_voronoi.1.1 hdeg1 hℓ hgt').1
/-- Closed three-term Soulé-type `3`-primary cellular chain complex `ℤ⁴ → ℤ⁵ → ℤ²` with Smith
invariant factors `(3, 3, 9)` and `|H_{1, tors}| = 81`. -/
def souleChain : ChainThree 4 5 2 where
  upperDiff := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 ≤ 1 then 3 else if i.1 = 2 ∧ 1 ≤ j.1 then 3
    else if i.1 = 4 ∧ j.1 = 2 then -9 else 0
  lowerDiff := Matrix.of ![![0, 1, 0, -2, 0], ![0, 2, 0, 1, 0]]
/-- Closed selected-column Smith subbasis for `souleChain.upperDiff` with `(3, 3, 9)`. -/
noncomputable def souleSubbasis : SmithSubbasis 5 4 3 where
  boundary := souleChain.upperDiff
  colSel := ![0, 1, 2]
  orthoBasis := realMat (Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 2 ∧ j.1 = 1 then 1
    else if i.1 = 4 ∧ j.1 = 2 then -1 else 0)
  invFactors := ![3, 3, 9]
  transMat := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
/-- Closed three-dimensional graded cellular chain complex `ℤ² → ℤ⁴ → ℤ⁵ → ℤ²` extending
`souleChain`. -/
def souleGraded : GradedChain (fun k : Fin 4 ↦
    if k.1 = 0 then 2 else if k.1 = 1 then 5 else if k.1 = 2 then 4 else 2) where
  diff p := match p with
    | ⟨0, _⟩ => souleChain.lowerDiff
    | ⟨1, _⟩ => souleChain.upperDiff
    | ⟨2, _⟩ => Matrix.of fun i j ↦
        if i.1 = 0 ∨ i.1 = 3 then (j.1 + 1 : ℤ) else if i.1 = 1 then -(j.1 + 1 : ℤ) else 0
/-- Both `souleChain`, `souleGraded`, and its degree-`1` slice satisfy `D_p D_{p+1} = 0`. -/
theorem isChainThree_soule : IsChainThree souleChain ∧ IsGradedChain souleGraded ∧
      IsChainThree (degreeSlice souleGraded 1 (Nat.le_refl 3)) := by
  have hc : IsChainThree souleChain := by
    change souleChain.lowerDiff * souleChain.upperDiff = 0
    decide
  have hg : IsGradedChain souleGraded := fun p hp ↦ by
    have hp_cases : p = 0 ∨ p = 1 := by omega
    rcases hp_cases with rfl | rfl
    · exact hc
    · change souleGraded.diff ⟨1, by decide⟩ * souleGraded.diff ⟨2, by decide⟩ = 0
      decide
  have hs : IsChainThree (degreeSlice souleGraded 1 (Nat.le_refl 3)) :=
    isChainThree_degreeSlice hg 1 (Nat.le_refl 3)
  exact ⟨hc, hg, hs⟩
/-- `souleSubbasis` is a valid exact chain subbasis of `souleChain`. -/
theorem isExactSubbasis_soule :
    IsExactSubbasis souleSubbasis ∧ IsChainSubbasis souleChain souleSubbasis := by
  have hinj : Function.Injective souleSubbasis.colSel := by decide
  have horth : IsOrthonormal souleSubbasis.orthoBasis := isOrthonormal_of_int (by decide)
  have hchain : IsSmithChain souleSubbasis.invFactors := by
    change (∀ k : Fin 3, 1 ≤ (![3, 3, 9] : Fin 3 → ℕ) k) ∧
      ∀ j k : Fin 3, j ≤ k → (![3, 3, 9] : Fin 3 → ℕ) j ∣ (![3, 3, 9] : Fin 3 → ℕ) k
    decide
  have hunim : IsUnimodular souleSubbasis.transMat := Or.inl (by decide)
  have hdet_ne : souleSubbasis.transMat.det ≠ 0 := by decide
  have hfac : realMat (subbasisMat souleSubbasis) =
      souleSubbasis.orthoBasis * smithDiag souleSubbasis.invFactors *
        realMat souleSubbasis.transMat := by
    let U₀ : Matrix (Fin 5) (Fin 3) ℤ := Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 2 ∧ j.1 = 1 then 1
      else if i.1 = 4 ∧ j.1 = 2 then -1 else 0
    have hint : subbasisMat souleSubbasis =
        U₀ * Matrix.diagonal (![3, 3, 9] : Fin 3 → ℤ) * souleSubbasis.transMat := by decide
    have hdiag : realMat (Matrix.diagonal (![3, 3, 9] : Fin 3 → ℤ)) =
        smithDiag souleSubbasis.invFactors := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        fin_cases j
        · simp [realMat, smithDiag, souleSubbasis]
        · simp [realMat, smithDiag, souleSubbasis]
        · simp [realMat, smithDiag, souleSubbasis]
      · simp [realMat, smithDiag, Matrix.diagonal_apply_ne _ hjk]
    have hmap := congrArg realMat hint
    rw [realMat_mul, realMat_mul, hdiag] at hmap
    exact hmap
  have hS : IsSmithSubbasis souleSubbasis := ⟨hinj, horth, hchain, hdet_ne, hfac⟩
  exact ⟨⟨hS, hunim⟩, ⟨isChainThree_soule.1, rfl, hS⟩⟩
/-- Maximum incidence degree `maxIncidDeg = 12` and prime-free threshold `ℓ > 20736 = 12^4` for
`souleSubbasis`. -/
theorem soule_prime_free_threshold : maxIncidDeg souleSubbasis.boundary = 12 ∧
      ∀ ℓ : ℕ, Nat.Prime ℓ → 20736 < ℓ →
        Nat.Coprime ℓ (torsionCard souleSubbasis.invFactors) := by
  have hdeg : maxIncidDeg souleSubbasis.boundary = 12 := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have hd0 : incidDeg souleSubbasis.boundary 0 = 3 := by decide
    have hd1 : incidDeg souleSubbasis.boundary 1 = 6 := by decide
    have hd2 : incidDeg souleSubbasis.boundary 2 = 12 := by decide
    have hd3 : incidDeg souleSubbasis.boundary 3 = 3 := by decide
    rw [maxIncidDeg, huniv, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert,
      Finset.sup_singleton, hd0, hd1, hd2, hd3]
    decide
  refine ⟨hdeg, fun ℓ hℓ hgt ↦ ?_⟩
  have hdeg1 : 1 ≤ maxIncidDeg souleSubbasis.boundary := hdeg.symm ▸ (by decide : 1 ≤ 12)
  have hgt' : (maxIncidDeg souleSubbasis.boundary) ^ 4 < ℓ := hdeg.symm ▸ hgt
  exact (coprime_torsionCard_of_prime_gt isExactSubbasis_soule.1.1 hdeg1 hℓ hgt').1
/-- Closed `3`-primary Soulé torsion invariants (`|H_tors| = 81`, `det = 6561`) and `3^4`
logarithmic exponent bound. -/
theorem soule_torsion_and_exponent : torsionCard souleSubbasis.invFactors = 81 ∧
      (intGram (subbasisMat souleSubbasis)).det = 6561 ∧
      (4 : ℝ) * Real.log 3 ≤ cellMajorant souleSubbasis.boundary := by
  have htors : torsionCard souleSubbasis.invFactors = 81 := by decide
  have hdet : (intGram (subbasisMat souleSubbasis)).det = 6561 := by decide
  have hdeg1 : 1 ≤ maxIncidDeg souleSubbasis.boundary :=
    soule_prime_free_threshold.1.symm ▸ (by decide : 1 ≤ 12)
  have hdvd3 : 3 ^ 4 ∣ torsionCard souleSubbasis.invFactors :=
    htors.symm ▸ (by decide : 3 ^ 4 ∣ 81)
  refine ⟨htors, hdet, ?_⟩
  simpa using prime_pow_log_le_cellMajorant isExactSubbasis_soule.1.1 hdeg1 Nat.prime_three hdvd3

end Algebra.KTheory.CellularDiffNorm
