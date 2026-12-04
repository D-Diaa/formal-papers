/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicCharacter
public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier
public import PaperLib.NumberTheory.AdelicTheta.AdelicHarmonic
public import PaperLib.NumberTheory.AdelicTheta.SchwartzBruhat
public import Mathlib.Topology.Instances.Matrix

/-!
# Adelic Matrix Trace Pairing and Matrix Schwartz–Bruhat Fourier Inversion

For a number field `K` and matrix size `n : ℕ`, under standard Lean axioms, this module develops
the self-dual matrix trace pairing on `Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)`, the global
additive character `X ↦ ψ_K(tr X)`, factorized global adelic matrix Schwartz–Bruhat pure tensors
and their `ℂ`-linear span, the `n^2`-fold iterated global Haar integral, and exact global matrix
Fourier inversion.

## Main declarations

* `GodementJacquet.matrixTracePairing`, `GodementJacquet.matrixTracePairing_symm`,
  `GodementJacquet.matrixTracePairing_transpose`,
  `GodementJacquet.matrixTracePairing_single_right`,
  `GodementJacquet.matrixTracePairing_eq_zero_iff`,
  `GodementJacquet.matrixTracePairing_biTranslate`,
  `GodementJacquet.matrixTracePairing_biTranslate_inv`,
  `GodementJacquet.matrixTracePairing_transpose_biTranslate`: symmetry, nondegeneracy, and
  two-sided `GL_n`-equivariance of the matrix trace pairing `tr(X * Y)`.
* `GodementJacquet.matrixAdelicChar`, `GodementJacquet.norm_matrixAdelicChar`,
  `GodementJacquet.continuous_matrixAdelicChar`, `GodementJacquet.matrixAdelicChar_algebraMap`,
  `GodementJacquet.matrixAdelicChar_neg_trace_mul`: the global additive character
  `X ↦ ψ_K(tr X)` on `Mat_n(𝔸_K)`, its continuity, triviality on `Mat_n(K)`, and coordinatewise
  product factorization.
* `GodementJacquet.matrixPureTensor`, `GodementJacquet.matrixFourierPureTensor`,
  `GodementJacquet.matrixFourierDotPureTensor`, `GodementJacquet.matrixFourierPureTensor_inversion`:
  factorized adelic matrix Schwartz–Bruhat tensors, their trace and dot-pairing Fourier transforms,
  and pure-tensor Fourier inversion.
* `GodementJacquet.iteratedAdelicIntegral`, `GodementJacquet.iteratedAdelicIntegral_prod`,
  `GodementJacquet.IsIteratedAdelicIntegrable`, `GodementJacquet.finProdEquivFinSq`,
  `GodementJacquet.flatVecToMatrix`, `GodementJacquet.prod_flatVecToMatrix`,
  `GodementJacquet.prod_finSq_symm`: iterated `m`-fold global adelic Haar integration and matrix
  coordinate flattening.
* `GodementJacquet.matrixAdelicIntegral`, `GodementJacquet.matrixAdelicIntegral_prod`,
  `GodementJacquet.matrixFourierFun`, `GodementJacquet.matrixFourierDotFun`,
  `GodementJacquet.AdelicMatrixSchwartzSpan`, `GodementJacquet.matrixFourierFun_matrixPureTensor`,
  `GodementJacquet.matrixFourierFun_add_mem`, `GodementJacquet.matrixFourierFun_sub_mem`,
  `GodementJacquet.matrixFourierFun_mem_span`,
  `GodementJacquet.matrixFourierFun_matrixFourierFun_mem`: global matrix Haar integration, the
  `ℂ`-linear span of matrix pure tensors, preservation under the matrix Fourier transform, and
  exact matrix Fourier inversion `matrixFourierFun K n (matrixFourierFun K n F) X = F (-X)`.

## Source correspondence

* Textbook references: R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture
  Notes in Math. 260, Springer (1972), §§12–13, and D. Bump, *Automorphic Forms and
  Representations*, Cambridge Studies Adv. Math. 55 (1997), §§3.1–3.3.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain Matrix MeasureTheory Module NumberField
  NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
  Set Topology TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ENNReal NNReal Pointwise Real SchwartzMap
  nonZeroDivisors NumberField.AdeleRing NumberField.AdelicTheta.Global

namespace PaperLib.GodementJacquet

/-- Classical `Fintype` instance on real infinite places of a number field `K`. -/
noncomputable local instance instFintypeIsRealMatrixFourier
    {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of a number field `K`. -/
noncomputable local instance instFintypeIsComplexMatrixFourier
    {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Self-Dual Matrix Trace Pairing and Two-Sided `GL_n` Equivariance -/

section TracePairing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix trace bilinear pairing `⟨X, Y⟩_tr := tr(X * Y)` on `Matrix (Fin n) (Fin n) R`. -/
@[expose]
def matrixTracePairing (X Y : Matrix (Fin n) (Fin n) R) : R :=
  Matrix.trace (X * Y)

/-- Definitional expansion of `matrixTracePairing X Y` as `Matrix.trace (X * Y)`. -/
theorem matrixTracePairing_def (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing X Y = Matrix.trace (X * Y) := rfl

/-- Explicit entrywise sum formula for `matrixTracePairing X Y`. -/
theorem matrixTracePairing_eq_sum (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing X Y = ∑ i : Fin n, ∑ j : Fin n, X i j * Y j i := by
  rw [matrixTracePairing_def, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]

/-- Reindexed entrywise sum formula pairing `(j, i)` of `X` with `(i, j)` of `Y`. -/
theorem matrixTracePairing_eq_sum_swap (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing X Y = ∑ i : Fin n, ∑ j : Fin n, X j i * Y i j := by
  rw [matrixTracePairing_eq_sum, Finset.sum_comm]

/-- Symmetry of the matrix trace pairing: `tr(X * Y) = tr(Y * X)`. -/
theorem matrixTracePairing_symm (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing X Y = matrixTracePairing Y X :=
  Matrix.trace_mul_comm X Y

/-- Left additivity of `matrixTracePairing`. -/
theorem matrixTracePairing_add_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing (X₁ + X₂) Y = matrixTracePairing X₁ Y + matrixTracePairing X₂ Y := by
  rw [matrixTracePairing_def, add_mul, Matrix.trace_add]
  rfl

/-- Right additivity of `matrixTracePairing`. -/
theorem matrixTracePairing_add_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing X (Y₁ + Y₂) = matrixTracePairing X Y₁ + matrixTracePairing X Y₂ := by
  rw [matrixTracePairing_def, mul_add, Matrix.trace_add]
  rfl

/-- Left negation under `matrixTracePairing`. -/
theorem matrixTracePairing_neg_left (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing (-X) Y = -matrixTracePairing X Y := by
  rw [matrixTracePairing_def, neg_mul, Matrix.trace_neg]
  rfl

/-- Right negation under `matrixTracePairing`. -/
theorem matrixTracePairing_neg_right (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing X (-Y) = -matrixTracePairing X Y := by
  rw [matrixTracePairing_def, mul_neg, Matrix.trace_neg]
  rfl

/-- Left zero annihilation under `matrixTracePairing`. -/
theorem matrixTracePairing_zero_left (Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing 0 Y = 0 := by
  rw [matrixTracePairing_def, zero_mul, Matrix.trace_zero]

/-- Right zero annihilation under `matrixTracePairing`. -/
theorem matrixTracePairing_zero_right (X : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing X 0 = 0 := by
  rw [matrixTracePairing_def, mul_zero, Matrix.trace_zero]

/-- Transpose invariance of `matrixTracePairing`: `tr(Xᵀ * Yᵀ) = tr(X * Y)`. -/
theorem matrixTracePairing_transpose (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing Xᵀ Yᵀ = matrixTracePairing X Y := by
  rw [matrixTracePairing_def, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm, matrixTracePairing_def]

/-- Pairing `X` against the elementary matrix unit `Matrix.single j i 1` extracts `X i j`. -/
theorem matrixTracePairing_single_right (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    matrixTracePairing X (Matrix.single j i 1) = X i j := by
  rw [matrixTracePairing_eq_sum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro k _ hkj
      have h0 : (Matrix.single j i (1 : R)) k i = 0 := by simp [Matrix.single, hkj.symm]
      rw [h0, mul_zero]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  · intro k _ hki
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have h0 : (Matrix.single j i (1 : R)) m k = 0 := by simp [Matrix.single, hki.symm]
    rw [h0, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- **Nondegeneracy of the Matrix Trace Pairing**: `X = 0` if and only if `tr(X * Y) = 0` for all
matrices `Y`. -/
theorem matrixTracePairing_eq_zero_iff (X : Matrix (Fin n) (Fin n) R) :
    (∀ Y : Matrix (Fin n) (Fin n) R, matrixTracePairing X Y = 0) ↔ X = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun hX Y ↦ ?_⟩
  · rw [← matrixTracePairing_single_right X i j, h (Matrix.single j i 1), Matrix.zero_apply]
  · rw [hX, matrixTracePairing_zero_left]

/-- **Two-Sided `GL_n` Trace Equivariance**:
`tr((g⁻¹ * X * h) * Y) = tr(X * (h * Y * g⁻¹))`. -/
theorem matrixTracePairing_biTranslate (g h : Matrix.GeneralLinearGroup (Fin n) R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing
        (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
          (h : Matrix (Fin n) (Fin n) R)) Y =
      matrixTracePairing X
        ((h : Matrix (Fin n) (Fin n) R) * Y *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) := by
  rw [matrixTracePairing_def, matrixTracePairing_def]
  set gi : Matrix (Fin n) (Fin n) R :=
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  set hm : Matrix (Fin n) (Fin n) R := (h : Matrix (Fin n) (Fin n) R)
  calc
    Matrix.trace ((gi * X * hm) * Y) = Matrix.trace (gi * (X * (hm * Y))) := by
      simp [Matrix.mul_assoc]
    _ = Matrix.trace ((X * (hm * Y)) * gi) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (X * (hm * Y * gi)) := by simp [Matrix.mul_assoc]

/-- Two-sided `GL_n` trace equivariance for `g * X * h⁻¹`. -/
theorem matrixTracePairing_biTranslate_inv (g h : Matrix.GeneralLinearGroup (Fin n) R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing
        ((g : Matrix (Fin n) (Fin n) R) * X *
          ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) Y =
      matrixTracePairing X
        (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) * Y *
          (g : Matrix (Fin n) (Fin n) R)) := by
  simpa using matrixTracePairing_biTranslate g⁻¹ h⁻¹ X Y

/-- Transpose dot-pairing equivariance:
`tr((g⁻¹ * X * h)ᵀ * Y) = tr(Xᵀ * ((g⁻¹)ᵀ * Y * hᵀ))`. -/
theorem matrixTracePairing_transpose_biTranslate (g h : Matrix.GeneralLinearGroup (Fin n) R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    matrixTracePairing
        ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) * X *
          (h : Matrix (Fin n) (Fin n) R))ᵀ) Y =
      matrixTracePairing Xᵀ
        ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R))ᵀ * Y *
          ((h : Matrix (Fin n) (Fin n) R))ᵀ) := by
  set gi : Matrix (Fin n) (Fin n) R :=
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)
  set hm : Matrix (Fin n) (Fin n) R := (h : Matrix (Fin n) (Fin n) R)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, matrixTracePairing_def, matrixTracePairing_def]
  calc
    Matrix.trace (hmᵀ * (Xᵀ * giᵀ) * Y) = Matrix.trace (hmᵀ * (Xᵀ * giᵀ * Y)) := by
      simp [Matrix.mul_assoc]
    _ = Matrix.trace ((Xᵀ * giᵀ * Y) * hmᵀ) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Xᵀ * (giᵀ * Y * hmᵀ)) := by simp [Matrix.mul_assoc]

end TracePairing

/-! ### 2. Global Adelic Matrix Additive Character and Matrix Schwartz–Bruhat Space -/

section MatrixAdelicCharAndPureTensors

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

/-- The global adelic additive character on `Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)`, sending
`X` to `adelicChar K (Matrix.trace X)`. -/
@[expose]
def matrixAdelicChar (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) : ℂ :=
  adelicChar K (Matrix.trace X)

variable {K n}

/-- Definitional expansion of `matrixAdelicChar K n X`. -/
theorem matrixAdelicChar_def (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixAdelicChar K n X = adelicChar K (Matrix.trace X) := rfl

/-- `matrixAdelicChar K n` maps `0` to `1`. -/
theorem matrixAdelicChar_zero : matrixAdelicChar K n 0 = 1 := by
  rw [matrixAdelicChar_def, Matrix.trace_zero, adelicChar_zero]

/-- `matrixAdelicChar K n` converts matrix addition into multiplication in `ℂ`. -/
theorem matrixAdelicChar_add (X Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixAdelicChar K n (X + Y) = matrixAdelicChar K n X * matrixAdelicChar K n Y := by
  rw [matrixAdelicChar_def, Matrix.trace_add, adelicChar_add]
  rfl

/-- `matrixAdelicChar K n` maps negation to multiplicative inversion. -/
theorem matrixAdelicChar_neg (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixAdelicChar K n (-X) = (matrixAdelicChar K n X)⁻¹ := by
  rw [matrixAdelicChar_def, Matrix.trace_neg, adelicChar_neg]
  rfl

/-- Every value of `matrixAdelicChar K n` has complex norm `1`. -/
theorem norm_matrixAdelicChar (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    ‖matrixAdelicChar K n X‖ = 1 :=
  norm_adelicChar K (Matrix.trace X)

/-- `matrixAdelicChar K n` is invariant under matrix transposition. -/
@[simp]
theorem matrixAdelicChar_transpose (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixAdelicChar K n Xᵀ = matrixAdelicChar K n X := by
  rw [matrixAdelicChar_def, Matrix.trace_transpose, matrixAdelicChar_def]

/-- Continuity of `matrixAdelicChar K n`. -/
theorem continuous_matrixAdelicChar : Continuous (matrixAdelicChar K n) :=
  (continuous_adelicChar K).comp
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_id.matrix_elem i i)

/-- **Rational Triviality**: `matrixAdelicChar K n` is identically `1` on `Mat_n(K)`. -/
theorem matrixAdelicChar_algebraMap (γ : Matrix (Fin n) (Fin n) K) :
    matrixAdelicChar K n (γ.map (algebraMap K (AdeleRing (𝓞 K) K))) = 1 := by
  have htr : Matrix.trace (γ.map (algebraMap K (AdeleRing (𝓞 K) K))) =
      algebraMap K (AdeleRing (𝓞 K) K) (Matrix.trace γ) := by
    simp [Matrix.trace, _root_.map_sum]
  rw [matrixAdelicChar_def, htr, adelicChar_algebraMap]

private lemma adelicChar_sum {ι : Type*} (s : Finset ι) (f : ι → AdeleRing (𝓞 K) K) :
    adelicChar K (∑ i ∈ s, f i) = ∏ i ∈ s, adelicChar K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, adelicChar_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, adelicChar_add, ih]

/-- Entrywise factorization of the Fourier kernel `adelicChar K (-Matrix.trace (X * Y))`. -/
theorem matrixAdelicChar_neg_trace_mul (X Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixAdelicChar K n (-(X * Y)) =
      ∏ i : Fin n, ∏ j : Fin n, adelicChar K (-(X j i * Y i j)) := by
  rw [matrixAdelicChar_def, Matrix.trace_neg, ← matrixTracePairing_def,
    matrixTracePairing_eq_sum_swap, ← Finset.sum_neg_distrib, adelicChar_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib, adelicChar_sum]

/-- Factorized global adelic matrix Schwartz–Bruhat pure tensor
`X ↦ ∏ i, ∏ j, Φ i j (X i j)`. -/
@[expose]
def matrixPureTensor (Φ : Fin n → Fin n → AdelicSchwartz K)
    (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, Φ i j (X i j)

/-- Definitional expansion of `matrixPureTensor Φ X`. -/
theorem matrixPureTensor_def (Φ : Fin n → Fin n → AdelicSchwartz K)
    (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixPureTensor Φ X = ∏ i : Fin n, ∏ j : Fin n, Φ i j (X i j) := rfl

/-- Matrix Fourier transform of a factorized pure tensor with respect to `tr(X * Y)`:
`Y ↦ ∏ i, ∏ j, adelicFourier (Φ j i) (Y i j)`. -/
@[expose]
def matrixFourierPureTensor (Φ : Fin n → Fin n → AdelicSchwartz K)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, adelicFourier (Φ j i) (Y i j)

/-- Definitional expansion of `matrixFourierPureTensor Φ Y`. -/
theorem matrixFourierPureTensor_def (Φ : Fin n → Fin n → AdelicSchwartz K)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixFourierPureTensor Φ Y = ∏ i : Fin n, ∏ j : Fin n, adelicFourier (Φ j i) (Y i j) := rfl

/-- `matrixFourierPureTensor Φ` equals `matrixPureTensor (fun i j ↦ adelicFourier (Φ j i))`. -/
theorem matrixFourierPureTensor_eq_matrixPureTensor (Φ : Fin n → Fin n → AdelicSchwartz K) :
    matrixFourierPureTensor Φ = matrixPureTensor (fun i j ↦ adelicFourier (Φ j i)) := rfl

/-- Transpose dot-pairing matrix Fourier transform of a pure tensor (`tr(Xᵀ * Y)` convention):
`Y ↦ ∏ i, ∏ j, adelicFourier (Φ i j) (Y i j)`. -/
@[expose]
def matrixFourierDotPureTensor (Φ : Fin n → Fin n → AdelicSchwartz K)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, adelicFourier (Φ i j) (Y i j)

/-- `matrixFourierDotPureTensor Φ Y` equals `matrixFourierPureTensor Φ Yᵀ`. -/
theorem matrixFourierDotPureTensor_eq_transpose (Φ : Fin n → Fin n → AdelicSchwartz K)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixFourierDotPureTensor Φ Y = matrixFourierPureTensor Φ Yᵀ := by
  rw [matrixFourierDotPureTensor, matrixFourierPureTensor_def, Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ rfl

/-- **Exact Matrix Fourier Inversion on Pure Tensors**: applying the matrix Fourier transform
twice reflects the argument `X ↦ -X`. -/
theorem matrixFourierPureTensor_inversion (Φ : Fin n → Fin n → AdelicSchwartz K)
    (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixFourierPureTensor (fun i j ↦ adelicFourier (Φ j i)) X = matrixPureTensor Φ (-X) := by
  rw [matrixFourierPureTensor_def, matrixPureTensor_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [adelicFourier_adelicFourier, Matrix.neg_apply]

end MatrixAdelicCharAndPureTensors

section IteratedAdelicIntegral

private lemma prod_finCons {α : Type*} {m : ℕ} (h : Fin (m + 1) → α → ℂ)
    (x₀ : α) (xs : Fin m → α) :
    (∏ k : Fin (m + 1), h k ((Fin.cons x₀ xs : Fin (m + 1) → α) k)) =
      h 0 x₀ * ∏ j : Fin m, h j.succ (xs j) := by
  rw [Fin.prod_univ_succ]
  rfl

/-- Iterated `m`-fold global adelic Haar integral on `(Fin m → AdeleRing (𝓞 K) K) → ℂ`. -/
@[expose]
def iteratedAdelicIntegral (K : Type*) [Field K] [NumberField K] :
    (m : ℕ) → ((Fin m → AdeleRing (𝓞 K) K) → ℂ) → ℂ
  | 0, g => g Fin.elim0
  | m + 1, g =>
      ∫ x₀ : AdeleRing (𝓞 K) K,
        iteratedAdelicIntegral K m
          (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K)) ∂(adelicHaar K)

/-- Recursive slicewise integrability predicate for `(Fin m → AdeleRing (𝓞 K) K) → ℂ`. -/
@[expose]
def IsIteratedAdelicIntegrable (K : Type*) [Field K] [NumberField K] :
    (m : ℕ) → ((Fin m → AdeleRing (𝓞 K) K) → ℂ) → Prop
  | 0, _ => True
  | m + 1, g =>
      (∀ x₀ : AdeleRing (𝓞 K) K,
        IsIteratedAdelicIntegrable K m
          (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))) ∧
      Integrable (fun x₀ : AdeleRing (𝓞 K) K ↦
        iteratedAdelicIntegral K m
          (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))) (adelicHaar K)

variable {K : Type*} [Field K] [NumberField K]

/-- Base case `m = 0` of `iteratedAdelicIntegral`. -/
@[simp]
theorem iteratedAdelicIntegral_zero (g : (Fin 0 → AdeleRing (𝓞 K) K) → ℂ) :
    iteratedAdelicIntegral K 0 g = g Fin.elim0 := rfl

/-- Recursive step `m + 1` of `iteratedAdelicIntegral`. -/
theorem iteratedAdelicIntegral_succ (m : ℕ) (g : (Fin (m + 1) → AdeleRing (𝓞 K) K) → ℂ) :
    iteratedAdelicIntegral K (m + 1) g =
      ∫ x₀ : AdeleRing (𝓞 K) K,
        iteratedAdelicIntegral K m
          (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K)) ∂(adelicHaar K) := rfl

/-- `iteratedAdelicIntegral K m` maps `0` to `0`. -/
@[simp]
theorem iteratedAdelicIntegral_zero_fun (m : ℕ) :
    iteratedAdelicIntegral K m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedAdelicIntegral_succ]
    have h0 : (fun x₀ : AdeleRing (𝓞 K) K ↦
        iteratedAdelicIntegral K m
          (fun xs ↦ (0 : (Fin (m + 1) → AdeleRing (𝓞 K) K) → ℂ)
            (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))) = 0 :=
      funext fun _ ↦ ih
    rw [h0, Pi.zero_def, integral_zero]

/-- `iteratedAdelicIntegral K m` commutes with complex scalar multiplication. -/
theorem iteratedAdelicIntegral_smul (m : ℕ) (c : ℂ) (g : (Fin m → AdeleRing (𝓞 K) K) → ℂ) :
    iteratedAdelicIntegral K m (c • g) = c * iteratedAdelicIntegral K m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedAdelicIntegral_succ, iteratedAdelicIntegral_succ]
    have hstep : (fun x₀ : AdeleRing (𝓞 K) K ↦
        iteratedAdelicIntegral K m
          (fun xs ↦ (c • g) (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))) =
        fun x₀ ↦ c * iteratedAdelicIntegral K m
          (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K)) :=
      funext fun x₀ ↦ ih (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))
    rw [hstep, integral_const_mul]

/-- Exact Fubini product evaluation for `iteratedAdelicIntegral` on coordinatewise products. -/
theorem iteratedAdelicIntegral_prod (m : ℕ) (h : Fin m → AdeleRing (𝓞 K) K → ℂ) :
    iteratedAdelicIntegral K m (fun xs ↦ ∏ k : Fin m, h k (xs k)) =
      ∏ k : Fin m, ∫ x : AdeleRing (𝓞 K) K, h k x ∂(adelicHaar K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedAdelicIntegral_succ, Fin.prod_univ_succ]
    have hstep : (fun x₀ : AdeleRing (𝓞 K) K ↦
        iteratedAdelicIntegral K m
          (fun xs ↦ ∏ k : Fin (m + 1),
            h k ((Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K) k))) =
        fun x₀ ↦ h 0 x₀ * ∏ k : Fin m, ∫ x : AdeleRing (𝓞 K) K, h k.succ x ∂(adelicHaar K) := by
      funext x₀
      have hcons : (fun xs : Fin m → AdeleRing (𝓞 K) K ↦
          ∏ k : Fin (m + 1), h k ((Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K) k)) =
          h 0 x₀ • (fun xs : Fin m → AdeleRing (𝓞 K) K ↦ ∏ k : Fin m, h k.succ (xs k)) := by
        funext xs
        rw [prod_finCons, Pi.smul_apply, smul_eq_mul]
      rw [hcons, iteratedAdelicIntegral_smul, ih (fun k ↦ h k.succ)]
    rw [hstep, integral_mul_const]

private lemma isIteratedAdelicIntegrable_zero (m : ℕ) :
    IsIteratedAdelicIntegrable K m 0 := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨fun _ ↦ ih, ?_⟩
    have h0 : (fun x₀ : AdeleRing (𝓞 K) K ↦
        iteratedAdelicIntegral K m
          (fun xs ↦ (0 : (Fin (m + 1) → AdeleRing (𝓞 K) K) → ℂ)
            (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))) = 0 :=
      funext fun _ ↦ iteratedAdelicIntegral_zero_fun m
    rw [h0]
    exact integrable_zero _ _ _

private lemma iteratedAdelicIntegral_add_of_integrable {m : ℕ}
    {g₁ g₂ : (Fin m → AdeleRing (𝓞 K) K) → ℂ}
    (hg₁ : IsIteratedAdelicIntegrable K m g₁)
    (hg₂ : IsIteratedAdelicIntegrable K m g₂) :
    IsIteratedAdelicIntegrable K m (g₁ + g₂) ∧
      iteratedAdelicIntegral K m (g₁ + g₂) =
        iteratedAdelicIntegral K m g₁ + iteratedAdelicIntegral K m g₂ := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    have hslice (x₀ : AdeleRing (𝓞 K) K) := ih (hg₁.1 x₀) (hg₂.1 x₀)
    have hfun : (fun x₀ : AdeleRing (𝓞 K) K ↦
        iteratedAdelicIntegral K m
          (fun xs ↦ (g₁ + g₂) (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))) =
        fun x₀ ↦ iteratedAdelicIntegral K m
          (fun xs ↦ g₁ (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K)) +
          iteratedAdelicIntegral K m
            (fun xs ↦ g₂ (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K)) :=
      funext fun x₀ ↦ (hslice x₀).2
    refine ⟨⟨fun x₀ ↦ (hslice x₀).1, ?_⟩, ?_⟩
    · rw [hfun]
      exact hg₁.2.add hg₂.2
    · rw [iteratedAdelicIntegral_succ, hfun, integral_add hg₁.2 hg₂.2]
      rfl

private lemma isIteratedAdelicIntegrable_smul {m : ℕ} (c : ℂ)
    {g : (Fin m → AdeleRing (𝓞 K) K) → ℂ}
    (hg : IsIteratedAdelicIntegrable K m g) :
    IsIteratedAdelicIntegrable K m (c • g) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨fun x₀ ↦ ih (hg.1 x₀), ?_⟩
    have hfun : (fun x₀ : AdeleRing (𝓞 K) K ↦
        iteratedAdelicIntegral K m
          (fun xs ↦ (c • g) (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))) =
        fun x₀ ↦ c * iteratedAdelicIntegral K m
          (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K)) :=
      funext fun x₀ ↦ iteratedAdelicIntegral_smul m c
        (fun xs ↦ g (Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K))
    rw [hfun]
    exact hg.2.const_mul c

/-- Every coordinatewise product of `adelicHaar K`-integrable functions is iteratedly integrable
over `𝔸_K^m`. -/
theorem isIteratedAdelicIntegrable_prod {m : ℕ} {h : Fin m → AdeleRing (𝓞 K) K → ℂ}
    (hh : ∀ k : Fin m, Integrable (h k) (adelicHaar K)) :
    IsIteratedAdelicIntegrable K m (fun xs ↦ ∏ k : Fin m, h k (xs k)) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    have hcons (x₀ : AdeleRing (𝓞 K) K) :
        (fun xs : Fin m → AdeleRing (𝓞 K) K ↦
          ∏ k : Fin (m + 1), h k ((Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K) k)) =
          h 0 x₀ • (fun xs : Fin m → AdeleRing (𝓞 K) K ↦ ∏ k : Fin m, h k.succ (xs k)) := by
      funext xs
      rw [prod_finCons, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun x₀ ↦ ?_, ?_⟩
    · rw [hcons x₀]
      exact isIteratedAdelicIntegrable_smul (h 0 x₀) (ih fun k ↦ hh k.succ)
    · have hstep : (fun x₀ : AdeleRing (𝓞 K) K ↦
          iteratedAdelicIntegral K m
            (fun xs ↦ ∏ k : Fin (m + 1),
              h k ((Fin.cons x₀ xs : Fin (m + 1) → AdeleRing (𝓞 K) K) k))) =
          fun x₀ ↦ h 0 x₀ * ∏ k : Fin m, ∫ x : AdeleRing (𝓞 K) K, h k.succ x ∂(adelicHaar K) := by
        funext x₀
        rw [hcons x₀, iteratedAdelicIntegral_smul, iteratedAdelicIntegral_prod m (fun k ↦ h k.succ)]
      rw [hstep]
      exact (hh 0).mul_const _

/-- Canonical equivalence enumerating `Fin n × Fin n` by `Fin (n * n)`. -/
@[expose]
def finProdEquivFinSq (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) :=
  finProdFinEquiv

/-- Reconstructing an `n × n` matrix from a flat vector in `Fin (n * n) → α`. -/
@[expose]
def flatVecToMatrix {α : Type*} (n : ℕ) (xs : Fin (n * n) → α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j ↦ xs (finProdEquivFinSq n (i, j))

/-- Entrywise evaluation of `flatVecToMatrix`. -/
@[simp]
theorem flatVecToMatrix_apply {α : Type*} {n : ℕ} (xs : Fin (n * n) → α) (i j : Fin n) :
    flatVecToMatrix n xs i j = xs (finProdEquivFinSq n (i, j)) := rfl

/-- Reindexing a double product over `Fin n` via `flatVecToMatrix` into a single product over
`Fin (n * n)`. -/
theorem prod_flatVecToMatrix {α β : Type*} [CommMonoid β] {n : ℕ}
    (h : Fin n → Fin n → α → β) (xs : Fin (n * n) → α) :
    (∏ i : Fin n, ∏ j : Fin n, h i j (flatVecToMatrix n xs i j)) =
      ∏ k : Fin (n * n),
        h ((finProdEquivFinSq n).symm k).1 ((finProdEquivFinSq n).symm k).2 (xs k) := by
  let hp : Fin n × Fin n → β := fun p ↦ h p.1 p.2 (xs (finProdEquivFinSq n p))
  have h1 : (∏ i : Fin n, ∏ j : Fin n, h i j (flatVecToMatrix n xs i j)) =
      ∏ p : Fin n × Fin n, hp p := (Fintype.prod_prod_type hp).symm
  rw [h1, ← (finProdEquivFinSq n).prod_comp]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp only [hp, Function.comp_apply]
  rw [Equiv.symm_apply_apply]

/-- Reindexing a single product over `Fin (n * n)` back into a double product over `Fin n`. -/
theorem prod_finSq_symm {β : Type*} [CommMonoid β] {n : ℕ} (g : Fin n → Fin n → β) :
    (∏ k : Fin (n * n),
        g ((finProdEquivFinSq n).symm k).1 ((finProdEquivFinSq n).symm k).2) =
      ∏ i : Fin n, ∏ j : Fin n, g i j := by
  rw [← (finProdEquivFinSq n).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp

variable (K) (n : ℕ)

/-- **Global Matrix Haar Integral** of a function on `Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)`
via the `n^2`-fold iterated `adelicHaar K` integral across matrix entries. -/
@[expose]
def matrixAdelicIntegral (F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ) : ℂ :=
  iteratedAdelicIntegral K (n * n) (fun xs ↦ F (flatVecToMatrix n xs))

/-- **Global Adelic Matrix Fourier Transform** on functions `Mat_n(𝔸_K) → ℂ`:
`Y ↦ ∫_{Mat_n(𝔸_K)} ψ_K(-tr(X * Y)) F(X) dX`. -/
@[expose]
def matrixFourierFun (F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) : ℂ :=
  matrixAdelicIntegral K n (fun X ↦ matrixAdelicChar K n (-(X * Y)) * F X)

/-- Transpose dot-pairing variant of `matrixFourierFun` (`Y ↦ matrixFourierFun K n F Yᵀ`). -/
@[expose]
def matrixFourierDotFun (F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) : ℂ :=
  matrixFourierFun K n F Yᵀ

/-- **The Global Adelic Matrix Schwartz–Bruhat Span**: the `ℂ`-submodule of functions on
`Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)` spanned by all factorized Schwartz–Bruhat pure
tensors `matrixPureTensor Φ`. -/
@[expose]
def AdelicMatrixSchwartzSpan :
    Submodule ℂ (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ) :=
  Submodule.span ℂ (Set.range (matrixPureTensor (K := K) (n := n)))

variable {K n}

/-- Definitional relation between `matrixFourierDotFun` and `matrixFourierFun`. -/
theorem matrixFourierDotFun_def (F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixFourierDotFun K n F Y = matrixFourierFun K n F Yᵀ := rfl

/-- Evaluation of `matrixFourierFun K n F` at `0` recovers `matrixAdelicIntegral K n F`. -/
theorem matrixFourierFun_zero_arg (F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ) :
    matrixFourierFun K n F 0 = matrixAdelicIntegral K n F := by
  simp [matrixFourierFun, matrixAdelicChar_def, adelicChar_zero]

/-- Every pure tensor `matrixPureTensor Φ` belongs to `AdelicMatrixSchwartzSpan K n`. -/
theorem matrixPureTensor_mem_span (Φ : Fin n → Fin n → AdelicSchwartz K) :
    matrixPureTensor Φ ∈ AdelicMatrixSchwartzSpan K n :=
  Submodule.subset_span ⟨Φ, rfl⟩

/-- Entrywise Fubini evaluation of `matrixAdelicIntegral` on a coordinatewise product. -/
theorem matrixAdelicIntegral_prod (h : Fin n → Fin n → AdeleRing (𝓞 K) K → ℂ) :
    matrixAdelicIntegral K n (fun X ↦ ∏ i : Fin n, ∏ j : Fin n, h i j (X i j)) =
      ∏ i : Fin n, ∏ j : Fin n, ∫ x : AdeleRing (𝓞 K) K, h i j x ∂(adelicHaar K) := by
  rw [matrixAdelicIntegral]
  have hrew : (fun xs : Fin (n * n) → AdeleRing (𝓞 K) K ↦
      ∏ i : Fin n, ∏ j : Fin n, h i j (flatVecToMatrix n xs i j)) =
      fun xs ↦ ∏ k : Fin (n * n),
        h ((finProdEquivFinSq n).symm k).1 ((finProdEquivFinSq n).symm k).2 (xs k) :=
    funext (prod_flatVecToMatrix h)
  rw [hrew, iteratedAdelicIntegral_prod]
  exact prod_finSq_symm (fun i j ↦ ∫ x : AdeleRing (𝓞 K) K, h i j x ∂(adelicHaar K))

/-- **Integral Formula for `matrixFourierPureTensor`**: `matrixFourierFun` of a factorized pure
tensor `matrixPureTensor Φ` equals `matrixFourierPureTensor Φ`. -/
theorem matrixFourierFun_matrixPureTensor (Φ : Fin n → Fin n → AdelicSchwartz K) :
    matrixFourierFun K n (matrixPureTensor Φ) = matrixFourierPureTensor Φ := by
  funext Y
  rw [matrixFourierFun]
  let h : Fin n → Fin n → AdeleRing (𝓞 K) K → ℂ :=
    fun i j x ↦ adelicChar K (-(x * Y j i)) * Φ i j x
  have hker : (fun X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) ↦
      matrixAdelicChar K n (-(X * Y)) * matrixPureTensor Φ X) =
      fun X ↦ ∏ i : Fin n, ∏ j : Fin n, h i j (X i j) := by
    funext X
    rw [matrixAdelicChar_neg_trace_mul, matrixPureTensor_def]
    have hswap : (∏ i : Fin n, ∏ j : Fin n, adelicChar K (-(X j i * Y i j))) =
        ∏ i : Fin n, ∏ j : Fin n, adelicChar K (-(X i j * Y j i)) := Finset.prod_comm
    rw [hswap, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_distrib).symm
  rw [hker, matrixAdelicIntegral_prod h, matrixFourierPureTensor_def, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  exact (adelicFourier_apply (Φ j i) (Y i j)).symm

private lemma integrable_adelicChar_mul_schwartz (f : AdelicSchwartz K) (y : AdeleRing (𝓞 K) K) :
    Integrable (fun x : AdeleRing (𝓞 K) K ↦ adelicChar K (-(x * y)) * f x) (adelicHaar K) :=
  f.integrable.norm.mono'
    ((((continuous_adelicChar K).comp (continuous_neg.comp (continuous_mul_const y))).mul
      f.continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, norm_adelicChar, one_mul])

/-- Every function in `AdelicMatrixSchwartzSpan K n` twisted by the global additive matrix
character `X ↦ ψ_K(-tr(X Y))` is iteratedly integrable over `𝔸_K^{n²}`. -/
theorem isIteratedAdelicIntegrable_fourier_span
    {F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hF : F ∈ AdelicMatrixSchwartzSpan K n)
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    IsIteratedAdelicIntegrable K (n * n)
      (fun xs ↦ matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) * F (flatVecToMatrix n xs)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨Φ, rfl⟩
    let hentry : Fin n → Fin n → AdeleRing (𝓞 K) K → ℂ :=
      fun i j x ↦ adelicChar K (-(x * Y j i)) * Φ i j x
    let hflat : Fin (n * n) → AdeleRing (𝓞 K) K → ℂ := fun k x ↦
      hentry ((finProdEquivFinSq n).symm k).1 ((finProdEquivFinSq n).symm k).2 x
    have hrew : (fun xs : Fin (n * n) → AdeleRing (𝓞 K) K ↦
        matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) *
          matrixPureTensor Φ (flatVecToMatrix n xs)) =
        fun xs ↦ ∏ k : Fin (n * n), hflat k (xs k) := by
      funext xs
      rw [matrixAdelicChar_neg_trace_mul, matrixPureTensor_def]
      have hswap : (∏ i : Fin n, ∏ j : Fin n,
          adelicChar K (-(flatVecToMatrix n xs j i * Y i j))) =
          ∏ i : Fin n, ∏ j : Fin n,
            adelicChar K (-(flatVecToMatrix n xs i j * Y j i)) := Finset.prod_comm
      rw [hswap, ← Finset.prod_mul_distrib]
      have h1 : (∏ i : Fin n, (∏ j : Fin n, adelicChar K (-(flatVecToMatrix n xs i j * Y j i))) *
          ∏ j : Fin n, Φ i j (flatVecToMatrix n xs i j)) =
          ∏ i : Fin n, ∏ j : Fin n, hentry i j (flatVecToMatrix n xs i j) :=
        Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_distrib).symm
      rw [h1]
      exact prod_flatVecToMatrix hentry xs
    rw [hrew]
    exact isIteratedAdelicIntegrable_prod fun _ ↦ integrable_adelicChar_mul_schwartz _ _
  · simp only [Pi.zero_apply, mul_zero]
    exact isIteratedAdelicIntegrable_zero (n * n)
  · intro F₁ F₂ _ _ ih₁ ih₂
    have hadd : (fun xs : Fin (n * n) → AdeleRing (𝓞 K) K ↦
        matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) * (F₁ + F₂) (flatVecToMatrix n xs)) =
        (fun xs ↦ matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) * F₁ (flatVecToMatrix n xs)) +
          (fun xs ↦ matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) *
            F₂ (flatVecToMatrix n xs)) :=
      funext fun _ ↦ mul_add _ _ _
    rw [hadd]
    exact (iteratedAdelicIntegral_add_of_integrable ih₁ ih₂).1
  · intro c F₁ _ ih₁
    have hsmul : (fun xs : Fin (n * n) → AdeleRing (𝓞 K) K ↦
        matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) * (c • F₁) (flatVecToMatrix n xs)) =
        c • (fun xs ↦ matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) *
          F₁ (flatVecToMatrix n xs)) :=
      funext fun _ ↦ mul_left_comm _ c _
    rw [hsmul]
    exact isIteratedAdelicIntegrable_smul c ih₁

/-- Additivity of `matrixFourierFun K n` on `AdelicMatrixSchwartzSpan K n`. -/
theorem matrixFourierFun_add_mem {F₁ F₂ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (h₁ : F₁ ∈ AdelicMatrixSchwartzSpan K n) (h₂ : F₂ ∈ AdelicMatrixSchwartzSpan K n) :
    matrixFourierFun K n (F₁ + F₂) = matrixFourierFun K n F₁ + matrixFourierFun K n F₂ := by
  funext Y
  have hi₁ := isIteratedAdelicIntegrable_fourier_span h₁ Y
  have hi₂ := isIteratedAdelicIntegrable_fourier_span h₂ Y
  have hadd : (fun xs : Fin (n * n) → AdeleRing (𝓞 K) K ↦
      matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) * (F₁ + F₂) (flatVecToMatrix n xs)) =
      (fun xs ↦ matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) * F₁ (flatVecToMatrix n xs)) +
        (fun xs ↦ matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) *
          F₂ (flatVecToMatrix n xs)) :=
    funext fun _ ↦ mul_add _ _ _
  change iteratedAdelicIntegral K (n * n) _ = _
  rw [hadd, (iteratedAdelicIntegral_add_of_integrable hi₁ hi₂).2]
  rfl

/-- Scalar homogeneity of `matrixFourierFun K n`. -/
@[simp]
theorem matrixFourierFun_smul (c : ℂ) (F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ) :
    matrixFourierFun K n (c • F) = c • matrixFourierFun K n F := by
  funext Y
  change iteratedAdelicIntegral K (n * n) _ = c * iteratedAdelicIntegral K (n * n) _
  have hsmul : (fun xs : Fin (n * n) → AdeleRing (𝓞 K) K ↦
      matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) * (c • F) (flatVecToMatrix n xs)) =
      c • (fun xs ↦ matrixAdelicChar K n (-(flatVecToMatrix n xs * Y)) *
        F (flatVecToMatrix n xs)) :=
    funext fun _ ↦ mul_left_comm _ c _
  rw [hsmul, iteratedAdelicIntegral_smul]

/-- `matrixFourierFun K n` maps `0` to `0`. -/
@[simp]
theorem matrixFourierFun_zero :
    matrixFourierFun K n 0 = 0 := by
  simpa using matrixFourierFun_smul (0 : ℂ) (0 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ)

/-- `matrixFourierFun K n` preserves subtraction on `AdelicMatrixSchwartzSpan K n`. -/
theorem matrixFourierFun_sub_mem {F₁ F₂ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (h₁ : F₁ ∈ AdelicMatrixSchwartzSpan K n) (h₂ : F₂ ∈ AdelicMatrixSchwartzSpan K n) :
    matrixFourierFun K n (F₁ - F₂) = matrixFourierFun K n F₁ - matrixFourierFun K n F₂ := by
  have hneg : -F₂ = (-1 : ℂ) • F₂ := by
    ext X
    simp
  rw [sub_eq_add_neg, hneg,
    matrixFourierFun_add_mem h₁ ((AdelicMatrixSchwartzSpan K n).smul_mem (-1) h₂),
    matrixFourierFun_smul]
  ext Y
  simp [sub_eq_add_neg]

/-- `matrixFourierFun K n` preserves `AdelicMatrixSchwartzSpan K n`. -/
theorem matrixFourierFun_mem_span {F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hF : F ∈ AdelicMatrixSchwartzSpan K n) :
    matrixFourierFun K n F ∈ AdelicMatrixSchwartzSpan K n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨Φ, rfl⟩
    rw [matrixFourierFun_matrixPureTensor, matrixFourierPureTensor_eq_matrixPureTensor]
    exact matrixPureTensor_mem_span _
  · rw [matrixFourierFun_zero]
    exact (AdelicMatrixSchwartzSpan K n).zero_mem
  · intro F₁ F₂ h₁ h₂ ih₁ ih₂
    rw [matrixFourierFun_add_mem h₁ h₂]
    exact (AdelicMatrixSchwartzSpan K n).add_mem ih₁ ih₂
  · intro c F₁ _ ih₁
    rw [matrixFourierFun_smul]
    exact (AdelicMatrixSchwartzSpan K n).smul_mem c ih₁

/-- **Exact Global Matrix Fourier Inversion** on `AdelicMatrixSchwartzSpan K n`:
`matrixFourierFun K n (matrixFourierFun K n F) X = F (-X)`. -/
theorem matrixFourierFun_matrixFourierFun_mem
    {F : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hF : F ∈ AdelicMatrixSchwartzSpan K n)
    (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) :
    matrixFourierFun K n (matrixFourierFun K n F) X = F (-X) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨Φ, rfl⟩
    rw [matrixFourierFun_matrixPureTensor, matrixFourierPureTensor_eq_matrixPureTensor,
      matrixFourierFun_matrixPureTensor, matrixFourierPureTensor_inversion]
  · simp
  · intro F₁ F₂ h₁ h₂ ih₁ ih₂
    rw [matrixFourierFun_add_mem h₁ h₂,
      matrixFourierFun_add_mem (matrixFourierFun_mem_span h₁) (matrixFourierFun_mem_span h₂),
      Pi.add_apply, Pi.add_apply, ih₁, ih₂]
  · intro c F₁ _ ih₁
    rw [matrixFourierFun_smul, matrixFourierFun_smul, Pi.smul_apply, Pi.smul_apply, ih₁]

end IteratedAdelicIntegral

end PaperLib.GodementJacquet

end
