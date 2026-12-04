/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CaraianiLocalGlobal
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CompatibleSystemAssembly
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.FrobeniusTraceRationality
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.RamanujanPurityDescent
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SolvableBaseChange
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weil–Deligne Representations, Monodromy–Weight Purity, and Unramified Local-Global Rigidity

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
finite-dimensional Weil–Deligne representations, functorial operations, local Euler factors,
Deligne monodromy–weight purity, and unramified local-global rigidity across weakly compatible
polarized Galois systems (Deligne 1973, §8; Tate 1979, §4; Taylor–Yoshida 2007, §1; Caraiani 2012,
§2), bridging `RamanujanPurityDescent`, `CaraianiLocalGlobal`, and `CompatibleSystemAssembly`.

## Main definitions

- `WeilDeligneRep`, `WeilDeligneEquiv`, `inertiaSubgroup`, `unramifiedDiagWD`,
  `steinbergWeilDeligne`, `WeilDeligneRep.map`, `WeilDeligneRep.twist`, `WeilDeligneRep.dual`,
  `WeilDeligneRep.directSum`, `WeilDeligneRep.tensor`, `WeilDeligneRep.restrictSubgroup`.
- `WeilDeligneRep.IsInertiaUnramified`, `WeilDeligneRep.IsUnramified`,
  `WeilDeligneRep.IsFrobSemisimple`, `WeilDeligneRep.monodromyInertiaInvariant`,
  `WeilDeligneRep.localEulerPoly`, `IsWeilPureMatrix`, `WeilDeligneRep.IsWeilPureAt`.

## Main results

- `monodromy_mapsTo_genEigenspace`, `exists_eigenvalue_mul_zpow_of_monodromy_ne_zero`,
  `monodromy_eq_zero_of_weilPure_frob`, `monodromy_eq_zero_of_isWeilPureFrobPoly`.
- Purity and `N = 0` closure under isomorphism, dual (`-w`), Tate twist (`w - 2m` at geometric
  Frobenius), polarization, direct sum (`w`), tensor product (`w₁ + w₂`), and base change (`q^f`).
- `unramified_weilDeligne_equiv_of_charpolyRev_eq`, `unramified_localGlobal_weilDeligne_rigidity`,
  `polarized_compatibleSystem_weilDeligne_rigidity_and_purity`, `steinbergWeilDeligne_sharpness`,
  `trivial_rankOne_localGlobal_weilDeligne_realization`.

## Source correspondence

Citing `WeilDelignePurity.tex` (`\label{sec:pra-wdlg-overview}`): `\label{def:pra-wdlg-rep}`,
`\label{def:pra-wdlg-lfactor}`, `\label{thm:pra-wdlg-functorial}`,
`\label{thm:pra-wdlg-purity-monodromy}`, and `\label{thm:pra-wdlg-local-global-rigidity}`.

## References

- P. Deligne, LNM **349** (1973), 501–597, §8; J. Tate, PSPM **33** (1979), 3–26, §4.
- R. Taylor and T. Yoshida, J. Amer. Math. Soc. **20** (2007), 467–493, §1; A. Caraiani, Duke
  Math. J. **161** (2012), 2311–2413, §2.
-/

public noncomputable section

open PaperLib.AutomorphicForm hiding PadicPrimeIndex
open Complex IsDedekindDomain NumberField Polynomial
open PaperLib.CaraianiLocalGlobal PaperLib.GaloisRep PaperLib.RamanujanPurityDescent
open scoped BigOperators ComplexConjugate Kronecker Matrix MatrixGroups NumberField

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Matrix, General Linear Group, and Eigenvalue Primitives -/

/-- Scalar multiplication homomorphism `Kˣ →* GL (Fin n) K` sending `u` to `u • 1`. -/
@[expose] def scalarGL {K : Type*} [CommRing K] (n : ℕ) : Kˣ →* GL (Fin n) K where
  toFun u :=
    { val := (u : K) • (1 : Matrix (Fin n) (Fin n) K)
      inv := ((u⁻¹ : Kˣ) : K) • (1 : Matrix (Fin n) (Fin n) K)
      val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Units.mul_inv,
        one_smul]
      inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Units.inv_mul,
        one_smul] }
  map_one' := Units.ext (by simp)
  map_mul' u v := Units.ext (by
    change ((u * v : Kˣ) : K) • (1 : Matrix (Fin n) (Fin n) K) =
      ((u : K) • (1 : Matrix (Fin n) (Fin n) K)) * ((v : K) • (1 : Matrix (Fin n) (Fin n) K))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Units.val_mul])
/-- Underlying matrix of `scalarGL n u`. -/
@[simp] theorem coe_scalarGL {K : Type*} [CommRing K] (n : ℕ) (u : Kˣ) :
    (scalarGL n u : Matrix (Fin n) (Fin n) K) = (u : K) • (1 : Matrix (Fin n) (Fin n) K) := rfl
/-- Inverse-transpose automorphism `g ↦ (g⁻¹)ᵀ` on `GL (Fin n) K`. -/
@[expose] def invTransposeGL {K : Type*} [CommRing K] {n : ℕ} :
    GL (Fin n) K →* GL (Fin n) K where
  toFun g :=
    { val := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      inv := (g : Matrix (Fin n) (Fin n) K)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one] }
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by
    change (((g * h)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *
        ((h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_rev])
/-- Underlying matrix of `invTransposeGL g`. -/
@[simp] theorem coe_invTransposeGL {K : Type*} [CommRing K] {n : ℕ} (g : GL (Fin n) K) :
    (invTransposeGL g : Matrix (Fin n) (Fin n) K) =
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl
/-- `invTransposeGL` is an involution. -/
@[simp] theorem invTransposeGL_invTransposeGL {K : Type*} [CommRing K] {n : ℕ} (g : GL (Fin n) K) :
    invTransposeGL (invTransposeGL g) = g := Units.ext (Matrix.transpose_transpose g.val)
/-- Block-diagonal direct sum of `n₁ × n₁` and `n₂ × n₂` matrices on `Fin (n₁ + n₂)`. -/
@[expose] def blockDiagFin {K : Type*} [Zero K] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
/-- Block-diagonal product in `GL (Fin (n₁ + n₂)) K`. -/
@[expose] def blockDiagGL {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (g₁ : GL (Fin n₁) K) (g₂ : GL (Fin n₂) K) : GL (Fin (n₁ + n₂)) K where
  val := blockDiagFin g₁.val g₂.val
  inv := blockDiagFin (g₁⁻¹ : GL (Fin n₁) K).val (g₂⁻¹ : GL (Fin n₂) K).val
  val_inv := by simp [blockDiagFin, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one]
  inv_val := by simp [blockDiagFin, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one]
private lemma blockDiagFin_one {K : Type*} [Semiring K] (n₁ n₂ : ℕ) :
    blockDiagFin (1 : Matrix (Fin n₁) (Fin n₁) K) (1 : Matrix (Fin n₂) (Fin n₂) K) = 1 := by
  simp [blockDiagFin, Matrix.fromBlocks_one]
private lemma blockDiagFin_mul {K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) K) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) K) :
    blockDiagFin A₁ B₁ * blockDiagFin A₂ B₂ = blockDiagFin (A₁ * A₂) (B₁ * B₂) := by
  simp [blockDiagFin, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
private lemma blockDiagFin_pow {K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    ∀ k : ℕ, (blockDiagFin A B) ^ k = blockDiagFin (A ^ k) (B ^ k)
  | 0 => (blockDiagFin_one n₁ n₂).symm
  | k + 1 => by rw [pow_succ, pow_succ, pow_succ, blockDiagFin_pow A B k, blockDiagFin_mul]
private lemma blockDiagFin_smul {K : Type*} [CommRing K] {n₁ n₂ : ℕ} (c : K)
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    c • blockDiagFin A B = blockDiagFin (c • A) (c • B) := by
  ext i j; simp only [blockDiagFin, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with _ | _ <;> rcases finSumFinEquiv.symm j with _ | _ <;> simp
private lemma blockDiagFin_map {K L : Type*} [CommRing K] [CommRing L] {n₁ n₂ : ℕ}
    (φ : K →+* L) (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    (blockDiagFin A B).map φ = blockDiagFin (A.map φ) (B.map φ) := by
  ext i j; simp only [blockDiagFin, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with _ | _ <;> rcases finSumFinEquiv.symm j with _ | _ <;> simp
/-- Kronecker product reindexed onto `Fin (n₁ * n₂)`. -/
@[expose] def kronFin {K : Type*} [Mul K] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)
private lemma kronFin_one {K : Type*} [CommRing K] (n₁ n₂ : ℕ) :
    kronFin (1 : Matrix (Fin n₁) (Fin n₁) K) (1 : Matrix (Fin n₂) (Fin n₂) K) = 1 := by
  rw [kronFin, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
private lemma kronFin_mul {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) K) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) K) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  rw [kronFin, kronFin, kronFin, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
private lemma kronFin_pow {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    ∀ k : ℕ, (kronFin A B) ^ k = kronFin (A ^ k) (B ^ k)
  | 0 => (kronFin_one n₁ n₂).symm
  | k + 1 => by rw [pow_succ, pow_succ, pow_succ, kronFin_pow A B k, kronFin_mul]
private lemma kronFin_smul_left {K : Type*} [CommRing K] {n₁ n₂ : ℕ} (c : K)
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    kronFin (c • A) B = c • kronFin A B := by
  ext i j; simp [kronFin, Matrix.kroneckerMap_apply, mul_assoc]
private lemma kronFin_smul_right {K : Type*} [CommRing K] {n₁ n₂ : ℕ} (c : K)
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    kronFin A (c • B) = c • kronFin A B := by
  ext i j; simp [kronFin, Matrix.kroneckerMap_apply, mul_left_comm]
private lemma kronFin_map {K L : Type*} [CommRing K] [CommRing L] {n₁ n₂ : ℕ}
    (φ : K →+* L) (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    (kronFin A B).map φ = kronFin (A.map φ) (B.map φ) := by
  ext i j; simp [kronFin, Matrix.kroneckerMap_apply]
/-- Kronecker product in `GL (Fin (n₁ * n₂)) K`. -/
@[expose] def kronGL {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (g₁ : GL (Fin n₁) K) (g₂ : GL (Fin n₂) K) : GL (Fin (n₁ * n₂)) K where
  val := kronFin g₁.val g₂.val
  inv := kronFin (g₁⁻¹ : GL (Fin n₁) K).val (g₂⁻¹ : GL (Fin n₂) K).val
  val_inv := by rw [kronFin_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel,
    Units.val_one, Units.val_one, kronFin_one]
  inv_val := by rw [kronFin_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel,
    Units.val_one, Units.val_one, kronFin_one]
private lemma charpolyRev_smul {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (M : Matrix (Fin n) (Fin n) K) : (c • M).charpolyRev = M.charpolyRev.comp (C c * X) := by
  rw [charpolyRev_comp, Matrix.charpolyRev,
    show (c • M).map C = C c • M.map C by ext i j; simp, smul_smul, mul_comm X (C c)]
private lemma charpolyRev_inv_eq_dualEulerPoly {K : Type*} [Field K] {n : ℕ} (g : GL (Fin n) K) :
    ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpolyRev =
      dualEulerPoly n 1 g.val.charpolyRev := by
  rw [dualEulerPoly_def, map_one, one_mul, Polynomial.comp_X]
  let gX : GL (Fin n) K[X] := Matrix.GeneralLinearGroup.map C g
  have hdet := congrArg Matrix.det (show gX.val * (1 - (X : K[X]) • (gX⁻¹).val) =
    gX.val - (X : K[X]) • 1 by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Units.mul_inv])
  have hdet_gX : gX.val.det = C g.val.det := (RingHom.map_det C g.val).symm
  have hrhs : (gX.val - (X : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X])).det =
      (-1 : K[X]) ^ n * g.val.charpoly := by
    rw [show gX.val - (X : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) =
      -(Matrix.scalar (Fin n) X - g.val.map C) by ext i j; by_cases hij : i = j <;> simp [gX, hij],
      Matrix.det_neg, Fintype.card_fin]; rfl
  rw [Matrix.det_mul, hdet_gX,
    show (1 - (X : K[X]) • (gX⁻¹).val).det = (g⁻¹).val.charpolyRev from rfl, hrhs] at hdet
  have hrefl : g.val.charpolyRev.reflect n = g.val.charpoly := by
    have h1 := Matrix.charpolyRev_eq_reflect g.val; rw [Fintype.card_fin] at h1
    exact (congrArg (Polynomial.reflect n) h1).trans reflect_reflect
  have hcard := Matrix.coeff_charpolyRev_card g.val; rw [Fintype.card_fin] at hcard
  have hc_ne : g.val.charpolyRev.coeff n ≠ 0 := by
    rw [hcard]; exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
      ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  have hmul := congrArg (C (g.val.charpolyRev.coeff n)⁻¹ * ·)
    (show C (g.val.charpolyRev.coeff n) * (g⁻¹).val.charpolyRev = g.val.charpolyRev.reflect n by
      rw [hcard, map_mul, map_pow, map_neg, map_one, mul_assoc, hdet, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul, hrefl])
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hmul
private abbrev endOf {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Module.End K (Fin n → K) := Matrix.toLin' A
private lemma hasEigenvalue_endOf_iff_exists {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (endOf A).HasEigenvalue μ ↔ ∃ v : Fin n → K, v ≠ 0 ∧ A.mulVec v = μ • v := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, Module.End.mem_eigenspace_iff.mp hv⟩,
    fun ⟨v, hne, hv⟩ ↦ ⟨v, Module.End.mem_eigenspace_iff.mpr hv, hne⟩⟩
private lemma hasEigenvalue_endOf_iff_isRoot_charpoly {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (endOf A).HasEigenvalue μ ↔ A.charpoly.IsRoot μ := by
  rw [hasEigenvalue_endOf_iff_exists, Polynomial.IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, h0, hv⟩ ↦ ⟨v, h0, funext fun i ↦ by
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, hv]⟩,
    fun ⟨v, h0, hzv⟩ ↦ ⟨v, h0, funext fun i ↦ ?_⟩⟩
  have hi := congrFun hzv i
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
    Pi.zero_apply, sub_eq_zero] at hi; exact hi.symm
private lemma isRoot_charpolyRev_inv_iff {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {μ : K} (hμ : μ ≠ 0) :
    A.charpolyRev.IsRoot μ⁻¹ ↔ A.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Polynomial.IsRoot, Matrix.eval_charpolyRev_eq_det_one_sub_smul,
    Matrix.eval_charpoly,
    show Matrix.scalar (Fin n) μ - A = μ • ((1 : Matrix (Fin n) (Fin n) K) - μ⁻¹ • A) by
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_sub, mul_inv_cancel_left₀ hμ]
      · simp [hij, mul_inv_cancel_left₀ hμ],
    Matrix.det_smul, Fintype.card_fin]
  exact ⟨fun h0 ↦ by rw [h0, mul_zero],
    fun h0 ↦ (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hμ)⟩
private lemma hasEigenvalue_endOf_ne_zero_of_gl {K : Type*} [Field K] {n : ℕ}
    (g : GL (Fin n) K) {μ : K} (hμ : (endOf g.val).HasEigenvalue μ) : μ ≠ 0 := by
  rintro rfl; obtain ⟨v, hv0, hv⟩ := (hasEigenvalue_endOf_iff_exists _ _).mp hμ
  rw [zero_smul] at hv; have hv' := congrArg ((g⁻¹ : GL (Fin n) K).val.mulVec) hv
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hv'; exact hv0 hv'
private lemma hasEigenvalue_endOf_inv_iff {K : Type*} [Field K] {n : ℕ}
    (g : GL (Fin n) K) (μ : K) :
    (endOf (g⁻¹ : GL (Fin n) K).val).HasEigenvalue μ ↔
      μ ≠ 0 ∧ (endOf g.val).HasEigenvalue μ⁻¹ := by
  rw [hasEigenvalue_endOf_iff_exists, hasEigenvalue_endOf_iff_exists]
  constructor
  · rintro ⟨v, hv0, hv⟩
    have hμ := hasEigenvalue_endOf_ne_zero_of_gl g⁻¹
      ((hasEigenvalue_endOf_iff_exists _ _).mpr ⟨v, hv0, hv⟩)
    have h1 := congrArg (μ⁻¹ • g.val.mulVec ·) hv
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul] at h1
    exact ⟨hμ, v, hv0, h1.symm⟩
  · rintro ⟨hμ, v, hv0, hv⟩
    have h1 := congrArg (μ • (g⁻¹ : GL (Fin n) K).val.mulVec ·) hv
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul] at h1
    exact ⟨v, hv0, h1.symm⟩
private lemma hasEigenvalue_endOf_smul_iff {K : Type*} [Field K] {n : ℕ}
    {c : K} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (endOf (c • A)).HasEigenvalue μ ↔ (endOf A).HasEigenvalue (c⁻¹ * μ) := by
  rw [hasEigenvalue_endOf_iff_exists, hasEigenvalue_endOf_iff_exists]
  refine ⟨fun ⟨v, hv0, hv⟩ ↦ ⟨v, hv0, ?_⟩, fun ⟨v, hv0, hv⟩ ↦ ⟨v, hv0, ?_⟩⟩
  · rw [Matrix.smul_mulVec] at hv; have h1 := congrArg (c⁻¹ • ·) hv
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul] at h1
  · rw [Matrix.smul_mulVec, hv, smul_smul, mul_inv_cancel_left₀ hc]
private lemma exists_eigenvalue_mul_of_kronFin {K : Type*} [Field K] [IsAlgClosed K] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) {μ : K}
    (hμ : (endOf (kronFin A B)).HasEigenvalue μ) :
    ∃ a b : K, (endOf A).HasEigenvalue a ∧ (endOf B).HasEigenvalue b ∧ a * b = μ := by
  obtain ⟨v₀, hv₀_ne, hv₀⟩ := (hasEigenvalue_endOf_iff_exists _ _).mp hμ
  let v : Fin n₁ × Fin n₂ → K := fun p ↦ v₀ (finProdFinEquiv p)
  have hv_ne : v ≠ 0 := fun h0 ↦ hv₀_ne (funext fun i ↦ by
    have h := congrFun h0 (finProdFinEquiv.symm i); dsimp only [v] at h
    rwa [Equiv.apply_symm_apply] at h)
  let X : Matrix (Fin n₁) (Fin n₂) K := Matrix.of fun i j ↦ v (i, j)
  have hAXB : A * X * Bᵀ = μ • X := by
    ext i j; have hij := congrFun hv₀ (finProdFinEquiv (i, j))
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv] at hij
    have hlhs : (∑ p : Fin n₁ × Fin n₂,
        kronFin A B (finProdFinEquiv (i, j)) (finProdFinEquiv p) * v₀ (finProdFinEquiv p)) =
        (A * X * Bᵀ) i j := by
      simp only [kronFin, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        change A i k * B j l * X k l = A i k * X k l * B j l; ring
    simpa [hlhs, X, v] using hij
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hv_ne; have _ : Nonempty (Fin n₁) := ⟨p.1⟩
  have hu₀ : X.mulVec (Pi.single p.2 1) ≠ 0 := fun h0 ↦ hp (by
    simpa [X, Matrix.mulVec, dotProduct_single] using congrFun h0 p.1)
  let fA := endOf A; let fB := endOf Bᵀ; let fX := Matrix.toLin' X
  obtain ⟨b, u₁, hu₁, hfu₁⟩ : ∃ b : K, ∃ u ∈ fB.maxGenEigenspace b, fX u ≠ 0 := by
    by_contra hno; push Not at hno
    have hle : (⨆ b : K, fB.maxGenEigenspace b) ≤ LinearMap.ker fX :=
      iSup_le fun b u hu ↦ LinearMap.mem_ker.mpr (hno b u hu)
    rw [Module.End.iSup_maxGenEigenspace_eq_top fB] at hle
    exact hu₀ (LinearMap.mem_ker.mp (hle Submodule.mem_top))
  obtain ⟨k₁, hk₁⟩ := (Module.End.mem_maxGenEigenspace fB b u₁).mp hu₁; classical
  have hPex : ∃ k : ℕ, ∃ u : Fin n₂ → K, ((fB - b • 1) ^ k) u = 0 ∧ fX u ≠ 0 := ⟨k₁, u₁, hk₁, hfu₁⟩
  let k₀ : ℕ := Nat.find hPex; obtain ⟨u, hu_ker, hfu_ne⟩ := Nat.find_spec hPex
  change ((fB - b • 1) ^ k₀) u = 0 at hu_ker
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k₀ ≠ 0 from fun h0 ↦ by
    rw [h0, pow_zero, one_apply_eq_self] at hu_ker; exact hfu_ne (by rw [hu_ker, map_zero]))
  have hb_B : (endOf B).HasEigenvalue b := by
    have hbT : fB.HasEigenvalue b := Module.End.HasUnifEigenvalue.lt (k := (k₀ : ℕ∞)) zero_lt_one
      (by rw [Module.End.HasUnifEigenvalue, Submodule.ne_bot_iff]
          exact ⟨u, Module.End.mem_genEigenspace_nat.mpr hu_ker,
            fun h0 ↦ hfu_ne (by rw [h0, map_zero])⟩)
    rw [hasEigenvalue_endOf_iff_isRoot_charpoly] at hbT ⊢; rwa [Matrix.charpoly_transpose] at hbT
  let w : Fin n₂ → K := (fB - b • 1) u
  have hw_ker : ((fB - b • 1) ^ m) w = 0 := by
    rw [hm] at hu_ker
    exact (show ((fB - b • 1) ^ (m + 1)) u = ((fB - b • 1) ^ m) w by rw [pow_succ]; rfl).symm.trans
      hu_ker
  have hfw : fX w = 0 := by_contra fun hne ↦ Nat.find_min hPex (by omega : m < k₀) ⟨w, hw_ker, hne⟩
  have hcomp : fA (fX (fB u)) = μ • fX u := by
    change A.mulVec (X.mulVec (Bᵀ.mulVec u)) = μ • (X.mulVec u)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAXB, Matrix.smul_mulVec]
  rw [show fB u = b • u + w by simp [w, LinearMap.sub_apply, one_apply_eq_self],
    map_add, map_smul, hfw, add_zero, map_smul] at hcomp
  by_cases hb0 : b = 0
  · subst hb0; rw [zero_smul] at hcomp; have _ : Nontrivial (Fin n₁ → K) := Function.nontrivial
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue fA
    exact ⟨a, 0, ha, hb_B, by simp [(smul_eq_zero.mp hcomp.symm).resolve_right hfu_ne]⟩
  · have h1 := congrArg (b⁻¹ • ·) hcomp
    rw [smul_smul, inv_mul_cancel₀ hb0, one_smul, smul_smul] at h1
    exact ⟨b⁻¹ * μ, b, (hasEigenvalue_endOf_iff_exists A _).mpr ⟨fX u, hfu_ne, h1⟩,
      hb_B, by rw [mul_comm, mul_inv_cancel_left₀ hb0]⟩
private lemma exists_eigenvalue_pow_eq {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (f : ℕ) {μ : K}
    (hμ : (endOf (A ^ f)).HasEigenvalue μ) : ∃ a : K, (endOf A).HasEigenvalue a ∧ a ^ f = μ := by
  let fA := endOf A
  have hpow_lin : ∀ k : ℕ, endOf (A ^ k) = fA ^ k := fun k ↦ by
    induction k with
    | zero => ext v i; simp [fA, endOf]
    | succ k ih => rw [pow_succ, pow_succ]; exact (Matrix.toLin'_mul _ _).trans (by rw [← ih]; rfl)
  rw [hpow_lin f] at hμ; let U : Submodule K (Fin n → K) := LinearMap.ker (fA ^ f - μ • 1)
  have hU_inv : ∀ x ∈ U, fA x ∈ U := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      sub_eq_zero] at hx ⊢
    calc (fA ^ f) (fA x) = (fA * fA ^ f) x := by
          change (fA ^ f * fA) x = _; rw [Commute.pow_left rfl f]
      _ = μ • fA x := by change fA ((fA ^ f) x) = _; rw [hx, map_smul]
  have _ : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr <| by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector; rw [Submodule.ne_bot_iff]
    exact ⟨v, LinearMap.mem_ker.mpr (by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hv.apply_eq_smul,
        sub_self]), hv.2⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (fA.restrict hU_inv)
  obtain ⟨⟨u, hu⟩, hux⟩ := ha.exists_hasEigenvector
  have hu0 : u ≠ 0 := fun h0 ↦ hux.2 (Subtype.ext h0)
  have hAu : fA u = a • u := congrArg Subtype.val hux.apply_eq_smul
  have hpow_u : (fA ^ f) u = a ^ f • u :=
    (show fA.HasEigenvector a u from ⟨Module.End.mem_eigenspace_iff.mpr hAu, hu0⟩).pow_apply f
  have hμ_u : (fA ^ f) u = μ • u := by
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      sub_eq_zero] at hu
  exact ⟨a, (hasEigenvalue_endOf_iff_exists A a).mpr ⟨u, hu0, hAu⟩,
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hpow_u, ← hμ_u, sub_self])).resolve_right
      hu0)⟩
private lemma reflect_prod_X_sub_C {K : Type*} [Field K] {n : ℕ} (s : Finset (Fin n))
    (β : Fin n → K) :
    (∏ j ∈ s, (X - C (β j))).reflect s.card = ∏ j ∈ s, (1 - C (β j) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have hdeg2 : (∏ j ∈ t, (X - C (β j))).natDegree ≤ t.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (β j)]; simp
    rw [add_comm t.card 1, Polynomial.reflect_mul _ _ (by simp) hdeg2, ih]
    congr 1; ext d; rcases d with _ | _ | d <;> simp

/-! ### 2. Weil–Deligne Representations and Functorial Operations -/
/-- The inertia subgroup $I_W = \ker(\mathrm{deg} : W \to \mathbb{Z})$ of a local Weil group. -/
@[expose] def inertiaSubgroup {W : Type*} [Group W] (deg : W →* Multiplicative ℤ) : Subgroup W :=
  deg.ker
/-- Membership in `inertiaSubgroup deg` is equivalent to `Multiplicative.toAdd (deg w) = 0`. -/
theorem mem_inertiaSubgroup_iff {W : Type*} [Group W] (deg : W →* Multiplicative ℤ) (w : W) :
    w ∈ inertiaSubgroup deg ↔ Multiplicative.toAdd (deg w) = 0 :=
  ⟨fun h ↦ by change deg w = 1 at h; rw [h]; rfl, fun h ↦ Multiplicative.toAdd.injective h⟩
/-- Textbook $n$-dimensional **Weil–Deligne representation** $(r, N)$ of a local Weil group $W$
with norm-exponent $\mathrm{deg} : W \to \mathbb{Z}$ at residue cardinality $q$ over $K$
(Deligne 1973, §8; Tate 1979, §4; Taylor–Yoshida 2007, §1; Caraiani 2012, §2). -/
@[ext] structure WeilDeligneRep {W : Type*} [Group W] (deg : W →* Multiplicative ℤ)
    (q : ℕ) (K : Type*) [Field K] (n : ℕ) where
  /-- Underlying group representation $r : W \to \mathrm{GL}_n(K)$. -/
  rep : W →* GL (Fin n) K
  /-- Monodromy endomorphism $N \in M_n(K)$. -/
  monodromy : Matrix (Fin n) (Fin n) K
  /-- Nilpotency $N^n = 0$ in dimension $n$. -/
  monodromy_pow_eq_zero : monodromy ^ n = 0
  /-- Exact Weil–Deligne intertwining relation $r(w) N r(w)^{-1} = q^{\mathrm{deg}(w)} \cdot N$. -/
  intertwine : ∀ w : W,
    (rep w : Matrix (Fin n) (Fin n) K) * monodromy * ((rep w)⁻¹ : GL (Fin n) K).val =
      ((q : K) ^ Multiplicative.toAdd (deg w)) • monodromy
section BasicWD
variable {W K : Type*} [Group W] [Field K] {deg : W →* Multiplicative ℤ} {q n : ℕ}
/-- Multiplicative Weil–Deligne relation: $r(w) N = q^{\mathrm{deg}(w)} \cdot N r(w)$. -/
theorem WeilDeligneRep.mul_monodromy_eq (WD : WeilDeligneRep deg q K n) (w : W) :
    (WD.rep w : Matrix (Fin n) (Fin n) K) * WD.monodromy =
      ((q : K) ^ Multiplicative.toAdd (deg w)) •
        (WD.monodromy * (WD.rep w : Matrix (Fin n) (Fin n) K)) := by
  have h := congrArg (· * (WD.rep w : Matrix (Fin n) (Fin n) K)) (WD.intertwine w)
  simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
    Matrix.smul_mul] at h; exact h
/-- $\mathrm{GL}_n(K)$-isomorphism between two $n$-dimensional Weil–Deligne representations. -/
structure WeilDeligneEquiv (WD₁ WD₂ : WeilDeligneRep deg q K n) where
  /-- Intertwining change-of-basis matrix $P \in \mathrm{GL}_n(K)$. -/
  matrix : GL (Fin n) K
  /-- Conjugacy $P r_1(w) P^{-1} = r_2(w)$ for all $w \in W$. -/
  conj_rep : ∀ w : W, matrix * WD₁.rep w * matrix⁻¹ = WD₂.rep w
  /-- Conjugacy $P N_1 P^{-1} = N_2$. -/
  conj_monodromy :
    (matrix : Matrix (Fin n) (Fin n) K) * WD₁.monodromy * (matrix⁻¹ : GL (Fin n) K).val =
      WD₂.monodromy
/-- Reflexivity of `WeilDeligneEquiv`. -/
@[expose] def WeilDeligneEquiv.refl (WD : WeilDeligneRep deg q K n) : WeilDeligneEquiv WD WD :=
  ⟨1, fun _ ↦ by simp, by simp⟩
/-- Symmetry of `WeilDeligneEquiv`. -/
@[expose] def WeilDeligneEquiv.symm {WD₁ WD₂ : WeilDeligneRep deg q K n}
    (e : WeilDeligneEquiv WD₁ WD₂) : WeilDeligneEquiv WD₂ WD₁ :=
  ⟨e.matrix⁻¹, fun w ↦ by rw [← e.conj_rep w]; group, by
    rw [inv_inv, ← e.conj_monodromy]
    calc (e.matrix⁻¹ : GL (Fin n) K).val * (e.matrix.val * WD₁.monodromy *
          (e.matrix⁻¹ : GL (Fin n) K).val) * e.matrix.val
        = ((e.matrix⁻¹ : GL (Fin n) K).val * e.matrix.val) * WD₁.monodromy *
            ((e.matrix⁻¹ : GL (Fin n) K).val * e.matrix.val) := by simp only [Matrix.mul_assoc]
      _ = WD₁.monodromy := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]⟩
/-- Transitivity of `WeilDeligneEquiv`. -/
@[expose] def WeilDeligneEquiv.trans {WD₁ WD₂ WD₃ : WeilDeligneRep deg q K n}
    (e₁ : WeilDeligneEquiv WD₁ WD₂) (e₂ : WeilDeligneEquiv WD₂ WD₃) :
    WeilDeligneEquiv WD₁ WD₃ :=
  ⟨e₂.matrix * e₁.matrix, fun w ↦ by rw [← e₂.conj_rep w, ← e₁.conj_rep w]; group, by
    rw [← e₂.conj_monodromy, ← e₁.conj_monodromy, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]⟩
/-- Isomorphic Weil–Deligne representations have identical reversed characteristic polynomials. -/
theorem WeilDeligneEquiv.charpolyRev_eq {WD₁ WD₂ : WeilDeligneRep deg q K n}
    (e : WeilDeligneEquiv WD₁ WD₂) (w : W) :
    (WD₁.rep w : Matrix (Fin n) (Fin n) K).charpolyRev =
      (WD₂.rep w : Matrix (Fin n) (Fin n) K).charpolyRev := by
  rw [← e.conj_rep w, Units.val_mul, Units.val_mul, Matrix.charpolyRev_mul_comm, ← Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
/-- Scalar extension of a Weil–Deligne representation along $\varphi : K \to+* L$. -/
@[expose] def WeilDeligneRep.map {L : Type*} [Field L]
    (WD : WeilDeligneRep deg q K n) (φ : K →+* L) : WeilDeligneRep deg q L n where
  rep := (Matrix.GeneralLinearGroup.map φ).comp WD.rep
  monodromy := WD.monodromy.map φ
  monodromy_pow_eq_zero := by
    change (φ.mapMatrix WD.monodromy) ^ n = 0; rw [← map_pow, WD.monodromy_pow_eq_zero, map_zero]
  intertwine w := by
    have h := congrArg (Matrix.map · φ) (WD.intertwine w)
    have hinv : ((Matrix.GeneralLinearGroup.map φ (WD.rep w))⁻¹ : GL (Fin n) L).val =
        ((WD.rep w)⁻¹ : GL (Fin n) K).val.map φ := by rw [← map_inv]; rfl
    change (WD.rep w).val.map φ * WD.monodromy.map φ *
        ((Matrix.GeneralLinearGroup.map φ (WD.rep w))⁻¹ : GL (Fin n) L).val =
      ((q : L) ^ Multiplicative.toAdd (deg w)) • WD.monodromy.map φ
    rw [hinv, ← Matrix.map_mul, ← Matrix.map_mul, h]; ext i j; simp [map_zpow₀, map_natCast]
/-- The $m$-th **Tate twist** `WD.twist hqK m` scaling $r(w)$ by $q^{m \cdot \mathrm{deg}(w)}$. -/
@[expose] def WeilDeligneRep.twist (WD : WeilDeligneRep deg q K n) (hqK : (q : K) ≠ 0) (m : ℤ) :
    WeilDeligneRep deg q K n where
  rep :=
    { toFun := fun w ↦
        scalarGL n (Units.mk0 (q : K) hqK ^ (m * Multiplicative.toAdd (deg w))) * WD.rep w
      map_one' := by simp
      map_mul' := fun w₁ w₂ ↦ Units.ext (by
        simp only [Units.val_mul, coe_scalarGL, map_mul, toAdd_mul, mul_add, zpow_add,
          Units.val_zpow_eq_zpow_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          smul_smul]) }
  monodromy := WD.monodromy
  monodromy_pow_eq_zero := WD.monodromy_pow_eq_zero
  intertwine w := by
    let c : Kˣ := Units.mk0 (q : K) hqK ^ (m * Multiplicative.toAdd (deg w))
    change (scalarGL n c * WD.rep w).val * WD.monodromy *
        ((scalarGL n c * WD.rep w)⁻¹ : GL (Fin n) K).val =
      ((q : K) ^ Multiplicative.toAdd (deg w)) • WD.monodromy
    rw [mul_inv_rev, ← map_inv (scalarGL n) c, Units.val_mul, Units.val_mul, coe_scalarGL,
      coe_scalarGL]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Units.inv_mul, one_smul]; exact WD.intertwine w
/-- Matrix value of `(WD.twist hqK m).rep w`. -/
@[simp] theorem WeilDeligneRep.coe_twist_rep (WD : WeilDeligneRep deg q K n)
    (hqK : (q : K) ≠ 0) (m : ℤ) (w : W) :
    ((WD.twist hqK m).rep w : Matrix (Fin n) (Fin n) K) =
      ((q : K) ^ (m * Multiplicative.toAdd (deg w))) • (WD.rep w : Matrix (Fin n) (Fin n) K) := by
  change (scalarGL n (Units.mk0 (q : K) hqK ^ (m * Multiplicative.toAdd (deg w))) * WD.rep w).val =
    _
  simp only [Units.val_mul, coe_scalarGL, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    Matrix.smul_mul, Matrix.one_mul]

/-- Zero Tate twist is the identity. -/
@[simp] theorem WeilDeligneRep.twist_zero (WD : WeilDeligneRep deg q K n) (hqK : (q : K) ≠ 0) :
    WD.twist hqK 0 = WD := by
  ext w i j
  · simp
  · rfl
/-- Additivity of iterated Tate twists. -/
theorem WeilDeligneRep.twist_twist (WD : WeilDeligneRep deg q K n) (hqK : (q : K) ≠ 0)
    (m₁ m₂ : ℤ) : (WD.twist hqK m₁).twist hqK m₂ = WD.twist hqK (m₁ + m₂) := by
  ext w i j
  · simp only [coe_twist_rep, Matrix.smul_apply, smul_eq_mul, add_mul, zpow_add₀ hqK]; ring
  · rfl
/-- Effect of Tate twist on the reversed characteristic polynomial. -/
theorem WeilDeligneRep.charpolyRev_twist (WD : WeilDeligneRep deg q K n) (hqK : (q : K) ≠ 0)
    (m : ℤ) (w : W) :
    ((WD.twist hqK m).rep w : Matrix (Fin n) (Fin n) K).charpolyRev =
      (WD.rep w : Matrix (Fin n) (Fin n) K).charpolyRev.comp
        (C ((q : K) ^ (m * Multiplicative.toAdd (deg w))) * X) := by
  rw [coe_twist_rep, charpolyRev_smul]
/-- Contragredient **dual** `WD.dual` sending $w \mapsto (r(w)^{-1})^\top$ and $N \mapsto -N^\top$.
-/
@[expose] def WeilDeligneRep.dual (WD : WeilDeligneRep deg q K n) : WeilDeligneRep deg q K n where
  rep := invTransposeGL.comp WD.rep
  monodromy := -WD.monodromyᵀ
  monodromy_pow_eq_zero := by
    rw [neg_pow, ← Matrix.transpose_pow, WD.monodromy_pow_eq_zero, Matrix.transpose_zero, mul_zero]
  intertwine w := by
    change ((WD.rep w)⁻¹ : GL (Fin n) K).valᵀ * (-WD.monodromyᵀ) * (WD.rep w).valᵀ =
      ((q : K) ^ Multiplicative.toAdd (deg w)) • (-WD.monodromyᵀ)
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← Matrix.mul_assoc, WD.intertwine w, Matrix.transpose_smul, smul_neg]
/-- Matrix value of `WD.dual.rep w`. -/
@[simp] theorem WeilDeligneRep.coe_dual_rep (WD : WeilDeligneRep deg q K n) (w : W) :
    (WD.dual.rep w : Matrix (Fin n) (Fin n) K) = ((WD.rep w)⁻¹ : GL (Fin n) K).valᵀ := rfl
/-- Double dual recovers `WD` identically. -/
@[simp] theorem WeilDeligneRep.dual_dual (WD : WeilDeligneRep deg q K n) : WD.dual.dual = WD := by
  ext w i j
  · change (invTransposeGL (invTransposeGL (WD.rep w))).val i j = _
    rw [invTransposeGL_invTransposeGL]
  · simp [WeilDeligneRep.dual]
/-- Compatibility of dual and Tate twist: `(WD.twist hqK m).dual = WD.dual.twist hqK (-m)`. -/
theorem WeilDeligneRep.dual_twist (WD : WeilDeligneRep deg q K n) (hqK : (q : K) ≠ 0) (m : ℤ) :
    (WD.twist hqK m).dual = WD.dual.twist hqK (-m) := by
  ext w i j
  · let c : Kˣ := Units.mk0 (q : K) hqK ^ (m * Multiplicative.toAdd (deg w))
    have hinv : ((WD.twist hqK m).rep w)⁻¹ = (WD.rep w)⁻¹ * scalarGL n c⁻¹ := by
      change (scalarGL n c * WD.rep w)⁻¹ = _; rw [mul_inv_rev, ← map_inv (scalarGL n) c]
    rw [coe_dual_rep, hinv, Units.val_mul, coe_scalarGL, Matrix.mul_smul, Matrix.mul_one,
      Matrix.transpose_smul, coe_twist_rep, coe_dual_rep,
      show ((c⁻¹ : Kˣ) : K) = (q : K) ^ (-m * Multiplicative.toAdd (deg w)) by
        simp [c, neg_mul, zpow_neg]]
  · rfl
/-- Reversed characteristic polynomial of `WD.dual` via `CaraianiLocalGlobal.dualEulerPoly`. -/
theorem WeilDeligneRep.charpolyRev_dual (WD : WeilDeligneRep deg q K n) (w : W) :
    (WD.dual.rep w : Matrix (Fin n) (Fin n) K).charpolyRev =
      dualEulerPoly n 1 (WD.rep w : Matrix (Fin n) (Fin n) K).charpolyRev := by
  rw [coe_dual_rep, Matrix.charpolyRev_transpose, charpolyRev_inv_eq_dualEulerPoly]
/-- **Base change / restriction** of a Weil–Deligne representation to $W' \le W$ of residual
inertia degree $f$ (scaling $q \mapsto q^f$, with $\mathrm{deg}(w') = f \cdot \mathrm{deg}'(w')$).
-/
@[expose] def WeilDeligneRep.restrictSubgroup (WD : WeilDeligneRep deg q K n) (W' : Subgroup W)
    (f : ℕ) (deg' : W' →* Multiplicative ℤ)
    (hdeg : ∀ w' : W',
      Multiplicative.toAdd (deg (w' : W)) = (f : ℤ) * Multiplicative.toAdd (deg' w')) :
    WeilDeligneRep deg' (q ^ f) K n where
  rep := WD.rep.comp W'.subtype
  monodromy := WD.monodromy
  monodromy_pow_eq_zero := WD.monodromy_pow_eq_zero
  intertwine w' := by
    have h := WD.intertwine (w' : W); rw [hdeg w'] at h
    simpa [Nat.cast_pow, ← zpow_natCast, ← zpow_mul] using h
end BasicWD
section BinaryWD
variable {W K : Type*} [Group W] [Field K] {deg : W →* Multiplicative ℤ} {q n₁ n₂ : ℕ}
/-- Block-diagonal **direct sum** `WD₁.directSum WD₂`. -/
@[expose] def WeilDeligneRep.directSum
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂) :
    WeilDeligneRep deg q K (n₁ + n₂) where
  rep :=
    { toFun := fun w ↦ blockDiagGL (WD₁.rep w) (WD₂.rep w)
      map_one' := Units.ext (by simp [blockDiagGL, blockDiagFin_one])
      map_mul' := fun _ _ ↦ Units.ext (by simp [blockDiagGL, blockDiagFin_mul]) }
  monodromy := blockDiagFin WD₁.monodromy WD₂.monodromy
  monodromy_pow_eq_zero := by
    have h1 : WD₁.monodromy ^ (n₁ + n₂) = 0 := by rw [pow_add, WD₁.monodromy_pow_eq_zero, zero_mul]
    have h2 : WD₂.monodromy ^ (n₁ + n₂) = 0 := by
      rw [add_comm, pow_add, WD₂.monodromy_pow_eq_zero, zero_mul]
    rw [blockDiagFin_pow, h1, h2]; simp [blockDiagFin]
  intertwine w := by
    change blockDiagFin (WD₁.rep w).val (WD₂.rep w).val *
        blockDiagFin WD₁.monodromy WD₂.monodromy *
        blockDiagFin ((WD₁.rep w)⁻¹ : GL (Fin n₁) K).val ((WD₂.rep w)⁻¹ : GL (Fin n₂) K).val =
      ((q : K) ^ Multiplicative.toAdd (deg w)) • blockDiagFin WD₁.monodromy WD₂.monodromy
    rw [blockDiagFin_mul, blockDiagFin_mul, WD₁.intertwine w, WD₂.intertwine w, blockDiagFin_smul]
/-- Underlying matrix of `(WD₁.directSum WD₂).rep w`. -/
@[simp] theorem WeilDeligneRep.coe_directSum_rep
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂) (w : W) :
    ((WD₁.directSum WD₂).rep w : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K) =
      blockDiagFin (WD₁.rep w).val (WD₂.rep w).val := rfl
/-- Multiplicativity of reversed characteristic polynomials under direct sums. -/
theorem WeilDeligneRep.charpolyRev_directSum
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂) (w : W) :
    ((WD₁.directSum WD₂).rep w : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K).charpolyRev =
      (WD₁.rep w : Matrix (Fin n₁) (Fin n₁) K).charpolyRev *
        (WD₂.rep w : Matrix (Fin n₂) (Fin n₂) K).charpolyRev := by
  rw [coe_directSum_rep, blockDiagFin, Matrix.charpolyRev_reindex,
    Matrix.charpolyRev_fromBlocks_zero₂₁]
/-- Kronecker **tensor product** `WD₁.tensor WD₂` with representation $r_1 \otimes r_2$ and
nilpotent monodromy $N_1 \otimes I + I \otimes N_2$. -/
@[expose] def WeilDeligneRep.tensor
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂) :
    WeilDeligneRep deg q K (n₁ * n₂) where
  rep :=
    { toFun := fun w ↦ kronGL (WD₁.rep w) (WD₂.rep w)
      map_one' := Units.ext (by simp [kronGL, kronFin_one])
      map_mul' := fun _ _ ↦ Units.ext (by simp [kronGL, kronFin_mul]) }
  monodromy := kronFin WD₁.monodromy 1 + kronFin 1 WD₂.monodromy
  monodromy_pow_eq_zero := by
    by_cases h1 : n₁ = 0; · subst h1; ext i; simp only [Nat.zero_mul] at i; exact Fin.elim0 i
    by_cases h2 : n₂ = 0; · subst h2; ext i; simp only [Nat.mul_zero] at i; exact Fin.elim0 i
    let A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) K := kronFin WD₁.monodromy 1
    let B : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) K := kronFin 1 WD₂.monodromy
    have hcomm : Commute A B := by
      dsimp only [Commute, SemiconjBy, A, B]
      rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hcomm.add_pow]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n₁ * n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hge : n₁ ≤ i
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [show A ^ (n₁ + d) = 0 by
        rw [pow_add, kronFin_pow, WD₁.monodromy_pow_eq_zero, kronFin, Matrix.zero_kronecker]; simp,
        zero_mul, zero_mul]
    · have hge2 : n₂ ≤ n₁ * n₂ - i := by
        have : n₁ + n₂ ≤ n₁ * n₂ + 1 := by
          have := Nat.zero_le ((n₁ - 1) * (n₂ - 1))
          zify [Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2] at this ⊢; nlinarith
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge2
      rw [show B ^ (n₁ * n₂ - i) = 0 by
        rw [hd, pow_add, kronFin_pow, WD₂.monodromy_pow_eq_zero, kronFin, Matrix.kronecker_zero]
        simp, mul_zero, zero_mul]
  intertwine w := by
    change kronFin (WD₁.rep w).val (WD₂.rep w).val *
        (kronFin WD₁.monodromy 1 + kronFin 1 WD₂.monodromy) *
        kronFin ((WD₁.rep w)⁻¹ : GL (Fin n₁) K).val ((WD₂.rep w)⁻¹ : GL (Fin n₂) K).val =
      ((q : K) ^ Multiplicative.toAdd (deg w)) •
        (kronFin WD₁.monodromy 1 + kronFin 1 WD₂.monodromy)
    rw [Matrix.mul_add, Matrix.add_mul, kronFin_mul, kronFin_mul, kronFin_mul, kronFin_mul,
      Matrix.mul_one, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, WD₁.intertwine w, WD₂.intertwine w,
      kronFin_smul_left, kronFin_smul_right, smul_add]
/-- Underlying matrix of `(WD₁.tensor WD₂).rep w`. -/
@[simp] theorem WeilDeligneRep.coe_tensor_rep
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂) (w : W) :
    ((WD₁.tensor WD₂).rep w : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) K) =
      kronFin (WD₁.rep w).val (WD₂.rep w).val := rfl
/-- Trace of the tensor product `WD₁.tensor WD₂` is the product of traces. -/
theorem WeilDeligneRep.trace_tensor
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂) (w : W) :
    ((WD₁.tensor WD₂).rep w : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) K).trace =
      (WD₁.rep w : Matrix (Fin n₁) (Fin n₁) K).trace *
        (WD₂.rep w : Matrix (Fin n₂) (Fin n₂) K).trace := by
  rw [coe_tensor_rep, kronFin, Matrix.trace, ← Equiv.sum_comp finProdFinEquiv]
  simpa [Matrix.trace, Matrix.diag_apply] using
    Matrix.trace_kronecker (WD₁.rep w).val (WD₂.rep w).val
/-- Determinant of `WD₁.tensor WD₂` is `det(r₁(w)) ^ n₂ * det(r₂(w)) ^ n₁`. -/
theorem WeilDeligneRep.det_tensor
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂) (w : W) :
    ((WD₁.tensor WD₂).rep w : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) K).det =
      (WD₁.rep w : Matrix (Fin n₁) (Fin n₁) K).det ^ n₂ *
        (WD₂.rep w : Matrix (Fin n₂) (Fin n₂) K).det ^ n₁ := by
  rw [coe_tensor_rep, kronFin, Matrix.det_reindex_self, Matrix.det_kronecker,
    Fintype.card_fin, Fintype.card_fin]
end BinaryWD

/-- Canonical diagonal unramified Weil–Deligne representation $w \mapsto
\mathrm{diag}(\gamma_j^{\mathrm{deg}(w)})$ with $N = 0$. -/
@[expose] def unramifiedDiagWD {W K : Type*} [Group W] [Field K]
    (deg : W →* Multiplicative ℤ) (q : ℕ) {n : ℕ} (γ : Fin n → Kˣ) :
    WeilDeligneRep deg q K n where
  rep :=
    { toFun := fun w ↦ diagonalGL (fun j ↦ γ j ^ Multiplicative.toAdd (deg w))
      map_one' := Units.ext (by ext i j; by_cases hij : i = j <;> simp [coe_diagonalGL, hij])
      map_mul' := fun w₁ w₂ ↦ Units.ext (by
        rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
          Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j <;> simp [hij, zpow_add]) }
  monodromy := 0
  monodromy_pow_eq_zero := by
    cases n with
    | zero => ext i; exact Fin.elim0 i
    | succ m => exact zero_pow (Nat.succ_ne_zero m)
  intertwine _ := by simp
/-- Underlying matrix of `(unramifiedDiagWD deg q γ).rep w`. -/
@[simp] theorem coe_unramifiedDiagWD_rep {W K : Type*} [Group W] [Field K]
    (deg : W →* Multiplicative ℤ) (q : ℕ) {n : ℕ} (γ : Fin n → Kˣ) (w : W) :
    ((unramifiedDiagWD deg q γ).rep w : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal (fun j ↦ ((γ j : K) ^ Multiplicative.toAdd (deg w))) := by
  ext i j; by_cases hij : i = j <;> simp [unramifiedDiagWD, coe_diagonalGL, hij]
/-! ### 3. Frobenius-Semisimplification and Local Euler $L$-Factors -/
section SemisimplificationAndLFactor
variable {W K : Type*} [Group W] [Field K] {deg : W →* Multiplicative ℤ} {q n : ℕ}
/-- Inertia-unramified predicate: $I_W = \ker(\mathrm{deg})$ acts trivially on $r$. -/
@[expose] def WeilDeligneRep.IsInertiaUnramified (WD : WeilDeligneRep deg q K n) : Prop :=
  inertiaSubgroup deg ≤ WD.rep.ker
/-- Unramified Weil–Deligne representation: $r|_{I_W} = 1$ and $N = 0$. -/
@[expose] def WeilDeligneRep.IsUnramified (WD : WeilDeligneRep deg q K n) : Prop :=
  WD.IsInertiaUnramified ∧ WD.monodromy = 0
/-- Frobenius-semisimplicity of a Weil–Deligne representation (Deligne 1973, §8.5). -/
@[expose] def WeilDeligneRep.IsFrobSemisimple (WD : WeilDeligneRep deg q K n) : Prop :=
  (glRepresentation WD.rep).IsSemisimpleRepresentation
/-- Every diagonal representation `unramifiedDiagWD deg q γ` is Frobenius-semisimple. -/
theorem isFrobSemisimple_unramifiedDiagWD (deg : W →* Multiplicative ℤ) (q : ℕ)
    (γ : Fin n → Kˣ) : (unramifiedDiagWD deg q γ).IsFrobSemisimple := by
  classical
  refine ⟨fun V ↦ ?_⟩
  let e : Fin n → (Fin n → K) := fun j ↦ Pi.single j (1 : K)
  let spanOf (s : Finset (Fin n)) := Submodule.span K (e '' (s : Set (Fin n)))
  have hspan_inv : ∀ (s : Finset (Fin n)) (w : W) (v : Fin n → K),
      v ∈ spanOf s → glRepresentation (unramifiedDiagWD deg q γ).rep w v ∈ spanOf s := by
    intro s w v hv; refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨j, hj, rfl⟩
    rw [show glRepresentation (unramifiedDiagWD deg q γ).rep w (e j) =
      ((γ j : K) ^ Multiplicative.toAdd (deg w)) • e j from funext fun i ↦ by
        rw [glRepresentation_apply, coe_unramifiedDiagWD_rep, Matrix.mulVec_diagonal]
        by_cases hij : i = j <;> simp [e, hij]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  let good := Finset.univ.filter fun s : Finset (Fin n) ↦ Disjoint V.toSubmodule (spanOf s)
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image good Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [spanOf]⟩⟩
  have hs_disj : Disjoint V.toSubmodule (spanOf s) := (Finset.mem_filter.mp hs_mem).2
  let U : Subrepresentation (glRepresentation (unramifiedDiagWD deg q γ).rep) :=
    ⟨spanOf s, hspan_inv s⟩
  have hcodisj : V.toSubmodule ⊔ spanOf s = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [show x = ∑ j : Fin n, x j • e j from
      funext fun i ↦ by simp [e, Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (x j) ?_
    by_cases hjs : j ∈ s
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, hjs, rfl⟩)
    · have hnot : ¬ Disjoint V.toSubmodule (spanOf (insert j s)) := fun hd ↦ by
        have hle := hs_max (insert j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
        rw [Finset.card_insert_of_notMem hjs] at hle; omega
      rw [Submodule.disjoint_def] at hnot; push Not at hnot; obtain ⟨y, hyV, hyIns, hy0⟩ := hnot
      rw [show spanOf (insert j s) = K ∙ e j ⊔ spanOf s by
        simp [spanOf, Set.image_insert_eq, Submodule.span_insert], Submodule.mem_sup] at hyIns
      obtain ⟨_, hz, u, hu, hzu⟩ := hyIns; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hc0 : c ≠ 0 := fun hc ↦ by
        rw [hc, zero_smul, zero_add] at hzu
        exact hy0 (Submodule.disjoint_def.mp hs_disj y hyV (hzu ▸ hu))
      rw [show e j = c⁻¹ • y + (-c⁻¹) • u by
        calc e j = c⁻¹ • (c • e j) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = _ := by rw [eq_sub_of_add_eq hzu, smul_sub, neg_smul, sub_eq_add_neg]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (V.toSubmodule.smul_mem c⁻¹ hyV))
        (Submodule.mem_sup_right ((spanOf s).smul_mem (-c⁻¹) hu))
  refine ⟨U, disjoint_iff_inf_le.mpr fun _ hx ↦ hs_disj.le_bot hx,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  obtain ⟨_, ha, _, hb, rfl⟩ := Submodule.mem_sup.mp (hcodisj.symm ▸ Submodule.mem_top :
    x ∈ V.toSubmodule ⊔ spanOf s)
  exact (V ⊔ U).toSubmodule.add_mem ((le_sup_left : V ≤ V ⊔ U) ha) ((le_sup_right : U ≤ V ⊔ U) hb)
/-- The inertia-invariant monodromy kernel $(\ker N)^{I_W} \le K^n$ (Deligne 1973, §8.6). -/
@[expose] def WeilDeligneRep.monodromyInertiaInvariant (WD : WeilDeligneRep deg q K n) :
    Submodule K (Fin n → K) where
  carrier := { v | WD.monodromy.mulVec v = 0 ∧
    ∀ i ∈ inertiaSubgroup deg, (WD.rep i : Matrix (Fin n) (Fin n) K).mulVec v = v }
  zero_mem' := ⟨Matrix.mulVec_zero _, fun _ _ ↦ Matrix.mulVec_zero _⟩
  add_mem' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦
    ⟨by rw [Matrix.mulVec_add, a₁, b₁, add_zero],
     fun i hi ↦ by rw [Matrix.mulVec_add, a₂ i hi, b₂ i hi]⟩
  smul_mem' := fun _ _ ⟨hN, hI⟩ ↦
    ⟨by rw [Matrix.mulVec_smul, hN, smul_zero], fun i hi ↦ by rw [Matrix.mulVec_smul, hI i hi]⟩
/-- Every $w \in W$ stabilizes `WD.monodromyInertiaInvariant` whenever $(q : K) \neq 0$. -/
theorem WeilDeligneRep.mem_monodromyInertiaInvariant_of_mem (WD : WeilDeligneRep deg q K n)
    (hqK : (q : K) ≠ 0) (w : W) {v : Fin n → K} (hv : v ∈ WD.monodromyInertiaInvariant) :
    glRepresentation WD.rep w v ∈ WD.monodromyInertiaInvariant := by
  rw [glRepresentation_apply]; refine ⟨?_, fun i hi ↦ ?_⟩
  · have hmul := congrArg (·.mulVec v) (WD.mul_monodromy_eq w)
    rw [← Matrix.mulVec_mulVec, hv.1, Matrix.mulVec_zero, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec] at hmul
    exact (smul_eq_zero.mp hmul.symm).resolve_left (zpow_ne_zero _ hqK)
  · have hconj : w⁻¹ * i * w ∈ inertiaSubgroup deg := by
      rw [mem_inertiaSubgroup_iff] at hi ⊢; simp [hi]
    have h1 : WD.rep i * WD.rep w = WD.rep w * WD.rep (w⁻¹ * i * w) := by
      rw [← map_mul, ← map_mul]; group
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, h1, Units.val_mul, ← Matrix.mulVec_mulVec,
      hv.2 (w⁻¹ * i * w) hconj]
/-- Restriction of `r(frob)` to the invariant subspace $(\ker N)^{I_W}$. -/
@[expose] def WeilDeligneRep.frobOnInvariant (WD : WeilDeligneRep deg q K n)
    (hqK : (q : K) ≠ 0) (frob : W) : Module.End K WD.monodromyInertiaInvariant :=
  (glRepresentation WD.rep frob).restrict
    (fun _ hv ↦ WD.mem_monodromyInertiaInvariant_of_mem hqK frob hv)
/-- Local inverse Euler $L$-factor $\det(1 - X \cdot r(\mathrm{Frob}) \mid (\ker N)^{I_W})$. -/
@[expose] def WeilDeligneRep.localEulerPoly (WD : WeilDeligneRep deg q K n)
    (hqK : (q : K) ≠ 0) (frob : W) : K[X] :=
  (WD.frobOnInvariant hqK frob).projectiveCharpolyRev
/-- Constant-term normalization `(WD.localEulerPoly hqK frob).coeff 0 = 1`. -/
@[simp] theorem WeilDeligneRep.coeff_zero_localEulerPoly (WD : WeilDeligneRep deg q K n)
    (hqK : (q : K) ≠ 0) (frob : W) : (WD.localEulerPoly hqK frob).coeff 0 = 1 :=
  LinearMap.coeff_projectiveCharpolyRev_zero _
/-- Independence of `WD.localEulerPoly` from the choice of Frobenius lift of the same degree. -/
theorem WeilDeligneRep.localEulerPoly_eq_of_deg_eq (WD : WeilDeligneRep deg q K n)
    (hqK : (q : K) ≠ 0) {frob₁ frob₂ : W} (hdeg : deg frob₁ = deg frob₂) :
    WD.localEulerPoly hqK frob₁ = WD.localEulerPoly hqK frob₂ := by
  have heq : WD.frobOnInvariant hqK frob₁ = WD.frobOnInvariant hqK frob₂ := by
    ext ⟨v, hv⟩ i
    have hi : frob₁⁻¹ * frob₂ ∈ inertiaSubgroup deg := by rw [mem_inertiaSubgroup_iff]; simp [hdeg]
    simp only [WeilDeligneRep.frobOnInvariant, LinearMap.restrict_apply, glRepresentation_apply]
    rw [show frob₂ = frob₁ * (frob₁⁻¹ * frob₂) by group, map_mul, Units.val_mul,
      ← Matrix.mulVec_mulVec, hv.2 _ hi]
  rw [WeilDeligneRep.localEulerPoly, WeilDeligneRep.localEulerPoly, heq]
/-- For an unramified Weil–Deligne representation, `localEulerPoly = (WD.rep frob).val.charpolyRev`.
-/
theorem WeilDeligneRep.localEulerPoly_eq_charpolyRev_of_isUnramified
    {WD : WeilDeligneRep deg q K n} (hqK : (q : K) ≠ 0) (hunram : WD.IsUnramified) (frob : W) :
    WD.localEulerPoly hqK frob = (WD.rep frob : Matrix (Fin n) (Fin n) K).charpolyRev := by
  have htop : WD.monodromyInertiaInvariant = ⊤ := eq_top_iff.mpr fun v _ ↦
    ⟨by rw [hunram.2, Matrix.zero_mulVec],
     fun i hi ↦ by rw [hunram.1 hi, Units.val_one, Matrix.one_mulVec]⟩
  have hrev := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id K)
    (θ' := RingHom.id K) (LinearEquiv.ofTop WD.monodromyInertiaInvariant htop)
    (f := WD.frobOnInvariant hqK frob) (g := glRepresentation WD.rep frob) fun _ ↦ rfl
  rw [Polynomial.map_id, projectiveCharpolyRev_glRepresentation] at hrev; exact hrev.symm
end SemisimplificationAndLFactor

/-! ### 4. Deligne–Caraiani Monodromy–Weight Purity and Functorial Closure -/
/-- **Weil Purity of a Matrix** at scale $q$ and weight $w \in \mathbb{Z}$ under $\iota$. -/
@[expose] def IsWeilPureMatrix {K : Type*} [Field K] {n : ℕ}
    (q : ℕ) (w : ℤ) (ι : K →+* ℂ) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map ι)) μ →
    ‖μ‖ = (q : ℝ) ^ ((w : ℝ) / 2)
/-- **Weil Purity of a Weil–Deligne Representation** at `frob` of weight $w$ under $\iota$. -/
@[expose] def WeilDeligneRep.IsWeilPureAt {W K : Type*} [Group W] [Field K]
    {deg : W →* Multiplicative ℤ} {q n : ℕ}
    (WD : WeilDeligneRep deg q K n) (w : ℤ) (ι : K →+* ℂ) (frob : W) : Prop :=
  IsWeilPureMatrix q w ι (WD.rep frob).val
private lemma rpow_zpow_ne_one {q : ℕ} (hq : 2 ≤ q) {d : ℤ} (hd : d ≠ 0) :
    (q : ℝ) ^ d ≠ 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hgt := one_lt_zpow₀ hq1 (neg_pos.mpr hneg); rw [zpow_neg] at hgt
    exact ((one_lt_inv_iff₀.mp hgt).2).ne
  · exact (one_lt_zpow₀ hq1 hpos).ne'
section PurityTheorems
variable {W K : Type*} [Group W] [Field K] {deg : W →* Multiplicative ℤ} {q n : ℕ}
/-- **Generalized Eigenspace Shift by Monodromy** (Deligne 1973, §8; Caraiani 2012, §2). -/
theorem monodromy_mapsTo_genEigenspace (WD : WeilDeligneRep deg q K n) (w : W) (μ : K) (k : ℕ)
    {v : Fin n → K} (hv : v ∈ (Module.End.genEigenspace (Matrix.toLin' (WD.rep w).val) μ) k) :
    WD.monodromy.mulVec v ∈
      (Module.End.genEigenspace (Matrix.toLin' (WD.rep w).val)
        (((q : K) ^ Multiplicative.toAdd (deg w)) * μ)) k := by
  let fR := endOf (WD.rep w).val; let fN := endOf WD.monodromy
  let c : K := (q : K) ^ Multiplicative.toAdd (deg w)
  have hstep : ∀ x : Fin n → K, (fR - (c * μ) • 1) (fN x) = c • fN ((fR - μ • 1) x) := fun x ↦ by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      smul_sub, smul_smul]
    rw [show fR (fN x) = c • fN (fR x) by
      change (WD.rep w).val.mulVec (WD.monodromy.mulVec x) =
        c • WD.monodromy.mulVec ((WD.rep w).val.mulVec x)
      rw [Matrix.mulVec_mulVec, WD.mul_monodromy_eq w, Matrix.smul_mulVec, Matrix.mulVec_mulVec]]
  have hind : ∀ (m : ℕ) (x : Fin n → K),
      ((fR - (c * μ) • 1) ^ m) (fN x) = c ^ m • fN (((fR - μ • 1) ^ m) x) := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih => intro x; rw [pow_succ' (fR - (c * μ) • 1), pow_succ' (fR - μ • 1),
        mul_apply_eq_comp, mul_apply_eq_comp, ih, map_smul, hstep, smul_smul, ← pow_succ]
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv ⊢
  change ((fR - (c * μ) • 1) ^ k) (fN v) = 0; rw [hind k v, hv, map_zero, smul_zero]
/-- **Algebraic Core of Monodromy–Weight Shift**: `N ≠ 0` yields eigenvalues $\mu$ and
$q^{\mathrm{deg}(w)} \mu$ of $r(w)$. -/
theorem exists_eigenvalue_mul_zpow_of_monodromy_ne_zero [IsAlgClosed K]
    (WD : WeilDeligneRep deg q K n) (hN : WD.monodromy ≠ 0) (w : W) :
    ∃ μ : K, Module.End.HasEigenvalue (Matrix.toLin' (WD.rep w).val) μ ∧
      Module.End.HasEigenvalue (Matrix.toLin' (WD.rep w).val)
        (((q : K) ^ Multiplicative.toAdd (deg w)) * μ) := by
  let fR := endOf (WD.rep w).val; let fN := endOf WD.monodromy
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin n → K, fN u₀ ≠ 0 := by
    have ⟨i, j, hij⟩ : ∃ i j : Fin n, WD.monodromy i j ≠ 0 := by
      by_contra h0; push Not at h0; exact hN (Matrix.ext fun i j ↦ h0 i j)
    exact ⟨Pi.single j 1, fun hz ↦ hij (by
      simpa [fN, endOf, Matrix.mulVec, dotProduct_single] using congrFun hz i)⟩
  obtain ⟨μ, u, hu, hfu⟩ : ∃ μ : K, ∃ u ∈ fR.maxGenEigenspace μ, fN u ≠ 0 := by
    by_contra hno; push Not at hno
    have hle : (⨆ μ : K, fR.maxGenEigenspace μ) ≤ LinearMap.ker fN :=
      iSup_le fun μ u hu ↦ LinearMap.mem_ker.mpr (hno μ u hu)
    rw [Module.End.iSup_maxGenEigenspace_eq_top fR] at hle
    exact hu₀ (LinearMap.mem_ker.mp (hle Submodule.mem_top))
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace fR μ u).mp hu
  have hu_gen : u ∈ fR.genEigenspace μ k := Module.End.mem_genEigenspace_nat.mpr hk
  exact ⟨μ,
    Module.End.HasUnifEigenvalue.lt (k := (k : ℕ∞)) zero_lt_one (by
      rw [Module.End.HasUnifEigenvalue, Submodule.ne_bot_iff]
      exact ⟨u, hu_gen, fun h0 ↦ hfu (by rw [h0, map_zero])⟩),
    Module.End.HasUnifEigenvalue.lt (k := (k : ℕ∞)) zero_lt_one (by
      rw [Module.End.HasUnifEigenvalue, Submodule.ne_bot_iff]
      exact ⟨fN u, monodromy_mapsTo_genEigenspace WD w μ k hu_gen, hfu⟩)⟩
/-- **Deligne–Caraiani Monodromy Vanishing Theorem**: Weil purity at $q \ge 2$ forces `N = 0`. -/
theorem monodromy_eq_zero_of_weilPure_frob (hq : 2 ≤ q) (WD : WeilDeligneRep deg q K n)
    (w : ℤ) (ι : K →+* ℂ) (frob : W) (hdeg : Multiplicative.toAdd (deg frob) ≠ 0)
    (hpure : WD.IsWeilPureAt w ι frob) : WD.monodromy = 0 := by
  by_contra hN
  have hN_C : (WD.map ι).monodromy ≠ 0 := fun h0 ↦ hN (Matrix.ext fun i j ↦
    ι.injective ((congrFun (congrFun h0 i) j).trans (map_zero ι).symm))
  obtain ⟨μ, hμ₁, hμ₂⟩ := exists_eigenvalue_mul_zpow_of_monodromy_ne_zero (WD.map ι) hN_C frob
  have hnorm₂ := hpure _ hμ₂
  rw [norm_mul, norm_zpow, Complex.norm_natCast, hpure μ hμ₁] at hnorm₂
  exact rpow_zpow_ne_one hq hdeg (mul_right_cancel₀
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne' (hnorm₂.trans (one_mul _).symm))
/-- **$\ell$-Adic Deligne–Caraiani Monodromy Vanishing via `IsWeilPureFrobPoly`**. -/
theorem monodromy_eq_zero_of_isWeilPureFrobPoly [IsAlgClosed K] [CharZero K] {wt : ℕ}
    (hq : 2 ≤ q) (j : AlgebraicClosure ℚ →+* K) (WD : WeilDeligneRep deg q K n) (frob : W)
    (hdeg : Multiplicative.toAdd (deg frob) ≠ 0) {P : (AlgebraicClosure ℚ)[X]}
    (hchar : (WD.rep frob : Matrix (Fin n) (Fin n) K).charpolyRev = P.map j)
    (hpure : IsWeilPureFrobPoly q wt P) : WD.monodromy = 0 := by
  by_contra hN
  obtain ⟨μ, hμ₁, hμ₂⟩ := exists_eigenvalue_mul_zpow_of_monodromy_ne_zero WD hN frob
  have hμ₁_ne := hasEigenvalue_endOf_ne_zero_of_gl (WD.rep frob) hμ₁
  have hroot_lift : ∀ z : K, z ≠ 0 → (endOf (WD.rep frob).val).HasEigenvalue z →
      ∃ α : AlgebraicClosure ℚ, α ≠ 0 ∧ j α = z ∧ P.IsRoot α⁻¹ := fun z hz_ne hz ↦ by
    have hroot_rev : (P.map j).IsRoot z⁻¹ := by
      rw [← hchar, isRoot_charpolyRev_inv_iff _ hz_ne]
      exact (hasEigenvalue_endOf_iff_isRoot_charpoly _ _).mp hz
    have hP0 : P ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hc := congrArg (fun Q : K[X] ↦ Q.coeff 0) hchar
      rwa [Matrix.coeff_charpolyRev_zero, h0, Polynomial.map_zero, Polynomial.coeff_zero] at hc
    obtain ⟨ms, hms⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits P)
    rw [Polynomial.IsRoot, hms, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.map_multiset_prod, Multiset.map_map,
      Polynomial.eval_multiset_prod, Multiset.map_map] at hroot_rev
    have hprod0 : (ms.map (fun r : AlgebraicClosure ℚ ↦ z⁻¹ - j r)).prod = 0 := by
      simpa using (mul_eq_zero.mp hroot_rev).resolve_left
        ((map_ne_zero_iff j j.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
    obtain ⟨r, hr_mem, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    have hjr : j r = z⁻¹ := (sub_eq_zero.mp hr0).symm
    refine ⟨r⁻¹, inv_ne_zero (fun h0 ↦ inv_ne_zero hz_ne (by rw [← hjr, h0, map_zero])),
      by rw [map_inv₀, hjr, inv_inv], ?_⟩
    rw [inv_inv, Polynomial.IsRoot, hms, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map]
    exact mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr_mem, by simp⟩))
  obtain ⟨α₁, hα₁_ne, hjα₁, hPα₁⟩ := hroot_lift μ hμ₁_ne hμ₁
  obtain ⟨α₂, hα₂_ne, hjα₂, hPα₂⟩ :=
    hroot_lift _ (mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) hμ₁_ne) hμ₂
  have hα_rel : α₂ = ((q : AlgebraicClosure ℚ) ^ Multiplicative.toAdd (deg frob)) * α₁ :=
    j.injective (by rw [hjα₂, map_mul, map_zpow₀, map_natCast, hjα₁])
  let ι : AlgebraicClosure ℚ →+* ℂ := Classical.choice inferInstance
  have hnorm_of : ∀ {α : AlgebraicClosure ℚ}, α ≠ 0 → P.IsRoot α⁻¹ →
      ‖ι α‖ = (q : ℝ) ^ ((wt : ℝ) / 2) := fun {α} hα hPα ↦ by
    have h := hpure ι (ι α⁻¹) ((map_ne_zero_iff ι ι.injective).mpr (inv_ne_zero hα))
      (by rw [Polynomial.eval_map, Polynomial.eval₂_hom, hPα, map_zero])
    rwa [map_inv₀, norm_inv, inv_inv] at h
  have hnorm₂ := hnorm_of hα₂_ne hPα₂
  rw [hα_rel, map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, Complex.norm_natCast,
    hnorm_of hα₁_ne hPα₁] at hnorm₂
  exact rpow_zpow_ne_one hq hdeg (mul_right_cancel₀
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne' (hnorm₂.trans (one_mul _).symm))
/-- Weil purity is invariant under Weil–Deligne isomorphism. -/
theorem isWeilPureAt_congr {WD₁ WD₂ : WeilDeligneRep deg q K n}
    (e : WeilDeligneEquiv WD₁ WD₂) (w : ℤ) (ι : K →+* ℂ) (frob : W) :
    WD₁.IsWeilPureAt w ι frob ↔ WD₂.IsWeilPureAt w ι frob := by
  have hcp : ((WD₁.rep frob).val.map ι).charpoly = ((WD₂.rep frob).val.map ι).charpoly := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map]
    exact congrArg (Polynomial.map ι)
      ((Matrix.charpolyRev_eq_charpolyRev_iff rfl).mp (e.charpolyRev_eq frob))
  constructor <;> intro h μ hμ
  · exact h μ ((hasEigenvalue_endOf_iff_isRoot_charpoly _ _).mpr
      (hcp.symm ▸ (hasEigenvalue_endOf_iff_isRoot_charpoly _ _).mp hμ))
  · exact h μ ((hasEigenvalue_endOf_iff_isRoot_charpoly _ _).mpr
      (hcp ▸ (hasEigenvalue_endOf_iff_isRoot_charpoly _ _).mp hμ))
/-- **Preservation of Weil Purity and `N = 0` under Dual** (weight `w ↦ -w`). -/
theorem isWeilPureAt_dual_and_monodromy_zero (hq : 2 ≤ q) (WD : WeilDeligneRep deg q K n)
    (w : ℤ) (ι : K →+* ℂ) (frob : W) (hdeg : Multiplicative.toAdd (deg frob) ≠ 0)
    (hpure : WD.IsWeilPureAt w ι frob) :
    WD.dual.IsWeilPureAt (-w) ι frob ∧ WD.dual.monodromy = 0 := by
  have hpure_dual : WD.dual.IsWeilPureAt (-w) ι frob := fun μ hμ ↦ by
    change (endOf ((WD.dual.rep frob).val.map ι)).HasEigenvalue μ at hμ
    rw [show ((WD.dual.rep frob).val.map ι) =
        (((Matrix.GeneralLinearGroup.map ι (WD.rep frob))⁻¹ : GL (Fin n) ℂ).val)ᵀ by
      ext i j; simp [WeilDeligneRep.coe_dual_rep, Matrix.GeneralLinearGroup.map],
      hasEigenvalue_endOf_iff_isRoot_charpoly, Matrix.charpoly_transpose,
      ← hasEigenvalue_endOf_iff_isRoot_charpoly, hasEigenvalue_endOf_inv_iff] at hμ
    have hnorm := hpure μ⁻¹ hμ.2; rw [norm_inv] at hnorm
    calc ‖μ‖ = (‖μ‖⁻¹)⁻¹ := (inv_inv _).symm
      _ = ((q : ℝ) ^ ((w : ℝ) / 2))⁻¹ := by rw [hnorm]
      _ = (q : ℝ) ^ (-((w : ℝ) / 2)) := (Real.rpow_neg (Nat.cast_pos.mpr (by omega)).le _).symm
      _ = (q : ℝ) ^ (((-w : ℤ) : ℝ) / 2) := by push_cast; rw [neg_div]
  exact ⟨hpure_dual, monodromy_eq_zero_of_weilPure_frob hq WD.dual (-w) ι frob hdeg hpure_dual⟩
/-- **Preservation of Weil Purity and `N = 0` under Tate Twist**. -/
theorem isWeilPureAt_twist_and_monodromy_zero (hq : 2 ≤ q) (hqK : (q : K) ≠ 0)
    (WD : WeilDeligneRep deg q K n) (w m : ℤ) (ι : K →+* ℂ) (frob : W)
    (hdeg : Multiplicative.toAdd (deg frob) ≠ 0) (hpure : WD.IsWeilPureAt w ι frob) :
    (WD.twist hqK m).IsWeilPureAt (w + 2 * m * Multiplicative.toAdd (deg frob)) ι frob ∧
      (WD.twist hqK m).monodromy = 0 := by
  let c : ℂ := (q : ℂ) ^ (m * Multiplicative.toAdd (deg frob))
  have hc_ne : c ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hpure_tw :
      (WD.twist hqK m).IsWeilPureAt (w + 2 * m * Multiplicative.toAdd (deg frob)) ι frob :=
    fun μ hμ ↦ by
      change (endOf (((WD.twist hqK m).rep frob).val.map ι)).HasEigenvalue μ at hμ
      rw [show ((WD.twist hqK m).rep frob).val.map ι = c • ((WD.rep frob).val.map ι) by
        ext i j; simp [WeilDeligneRep.coe_twist_rep, c, map_zpow₀, map_natCast],
        hasEigenvalue_endOf_smul_iff hc_ne] at hμ
      have hnorm := hpure (c⁻¹ * μ) hμ; rw [norm_mul, norm_inv] at hnorm
      rw [show ‖μ‖ = ‖c‖ * (q : ℝ) ^ ((w : ℝ) / 2) by
          rw [← hnorm, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc_ne)],
        show ‖c‖ = (q : ℝ) ^ (m * Multiplicative.toAdd (deg frob)) by simp [c],
        ← Real.rpow_intCast, ← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
      congr 1; push_cast; ring
  exact ⟨hpure_tw, monodromy_eq_zero_of_weilPure_frob hq (WD.twist hqK m) _ ι frob hdeg hpure_tw⟩
/-- **Geometric-Frobenius Tate Twist Weight Shift ($w \mapsto w - 2m$)**. -/
theorem isWeilPureAt_twist_geom (hq : 2 ≤ q) (hqK : (q : K) ≠ 0)
    (WD : WeilDeligneRep deg q K n) (w m : ℤ) (ι : K →+* ℂ) (frob : W)
    (hdeg : Multiplicative.toAdd (deg frob) = -1) (hpure : WD.IsWeilPureAt w ι frob) :
    (WD.twist hqK m).IsWeilPureAt (w - 2 * m) ι frob ∧ (WD.twist hqK m).monodromy = 0 := by
  have h := isWeilPureAt_twist_and_monodromy_zero hq hqK WD w m ι frob (by omega) hpure
  rwa [show w + 2 * m * Multiplicative.toAdd (deg frob) = w - 2 * m by rw [hdeg]; ring] at h
/-- **Preservation of Weil Purity and `N = 0` under Conjugate-Self-Dual Polarization**. -/
theorem isWeilPureAt_of_polarized_dual_twist (hq : 2 ≤ q) (hqK : (q : K) ≠ 0)
    {WD₁ WD₂ : WeilDeligneRep deg q K n} (w m : ℤ) (ι : K →+* ℂ) (frob : W)
    (hdeg : Multiplicative.toAdd (deg frob) ≠ 0)
    (hpol_wt : -w + 2 * m * Multiplicative.toAdd (deg frob) = w)
    (e : WeilDeligneEquiv WD₂ (WD₁.dual.twist hqK m)) (hpure : WD₁.IsWeilPureAt w ι frob) :
    WD₂.IsWeilPureAt w ι frob ∧ WD₂.monodromy = 0 := by
  have htw := (isWeilPureAt_twist_and_monodromy_zero hq hqK WD₁.dual (-w) m ι frob hdeg
    (isWeilPureAt_dual_and_monodromy_zero hq WD₁ w ι frob hdeg hpure).1).1
  rw [hpol_wt] at htw
  have hpure₂ := (isWeilPureAt_congr e w ι frob).mpr htw
  exact ⟨hpure₂, monodromy_eq_zero_of_weilPure_frob hq WD₂ w ι frob hdeg hpure₂⟩
/-- **Preservation of Weil Purity and `N = 0` under Direct Sum** (same weight `w`). -/
theorem isWeilPureAt_directSum_and_monodromy_zero {n₁ n₂ : ℕ} (hq : 2 ≤ q)
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂)
    (w : ℤ) (ι : K →+* ℂ) (frob : W) (hdeg : Multiplicative.toAdd (deg frob) ≠ 0)
    (h₁ : WD₁.IsWeilPureAt w ι frob) (h₂ : WD₂.IsWeilPureAt w ι frob) :
    (WD₁.directSum WD₂).IsWeilPureAt w ι frob ∧ (WD₁.directSum WD₂).monodromy = 0 := by
  have hpure : (WD₁.directSum WD₂).IsWeilPureAt w ι frob := fun μ hμ ↦ by
    change (endOf (((WD₁.directSum WD₂).rep frob).val.map ι)).HasEigenvalue μ at hμ
    rw [WeilDeligneRep.coe_directSum_rep, blockDiagFin_map,
      hasEigenvalue_endOf_iff_isRoot_charpoly, blockDiagFin, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.IsRoot.def, Polynomial.eval_mul,
      mul_eq_zero] at hμ
    exact hμ.elim (fun ha ↦ h₁ μ ((hasEigenvalue_endOf_iff_isRoot_charpoly _ _).mpr ha))
      (fun hb ↦ h₂ μ ((hasEigenvalue_endOf_iff_isRoot_charpoly _ _).mpr hb))
  exact ⟨hpure, monodromy_eq_zero_of_weilPure_frob hq (WD₁.directSum WD₂) w ι frob hdeg hpure⟩
/-- **Preservation of Weil Purity and `N = 0` under Tensor Product** (weight `w₁ + w₂`). -/
theorem isWeilPureAt_tensor_and_monodromy_zero {n₁ n₂ : ℕ} (hq : 2 ≤ q)
    (WD₁ : WeilDeligneRep deg q K n₁) (WD₂ : WeilDeligneRep deg q K n₂)
    (w₁ w₂ : ℤ) (ι : K →+* ℂ) (frob : W) (hdeg : Multiplicative.toAdd (deg frob) ≠ 0)
    (h₁ : WD₁.IsWeilPureAt w₁ ι frob) (h₂ : WD₂.IsWeilPureAt w₂ ι frob) :
    (WD₁.tensor WD₂).IsWeilPureAt (w₁ + w₂) ι frob ∧ (WD₁.tensor WD₂).monodromy = 0 := by
  have hpure : (WD₁.tensor WD₂).IsWeilPureAt (w₁ + w₂) ι frob := fun μ hμ ↦ by
    change (endOf (((WD₁.tensor WD₂).rep frob).val.map ι)).HasEigenvalue μ at hμ
    rw [WeilDeligneRep.coe_tensor_rep, kronFin_map] at hμ
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_eigenvalue_mul_of_kronFin _ _ hμ
    rw [norm_mul, h₁ a ha, h₂ b hb, ← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
    congr 1; push_cast; ring
  exact ⟨hpure, monodromy_eq_zero_of_weilPure_frob hq (WD₁.tensor WD₂) (w₁ + w₂) ι frob hdeg hpure⟩
/-- **Preservation of Weil Purity and `N = 0` under Finite Base Change** ($q \mapsto q^f$). -/
theorem isWeilPureAt_restrictSubgroup_and_monodromy_zero (hq : 2 ≤ q)
    (WD : WeilDeligneRep deg q K n) (W' : Subgroup W) {f : ℕ} (hf : 1 ≤ f)
    (deg' : W' →* Multiplicative ℤ)
    (hdeg : ∀ w' : W',
      Multiplicative.toAdd (deg (w' : W)) = (f : ℤ) * Multiplicative.toAdd (deg' w'))
    (w : ℤ) (ι : K →+* ℂ) (frob : W) (frob' : W') (hfrob' : (frob' : W) = frob ^ f)
    (hdeg' : Multiplicative.toAdd (deg' frob') ≠ 0) (hpure : WD.IsWeilPureAt w ι frob) :
    (WD.restrictSubgroup W' f deg' hdeg).IsWeilPureAt w ι frob' ∧
      (WD.restrictSubgroup W' f deg' hdeg).monodromy = 0 := by
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := (Nat.cast_pos.mpr (by omega)).le
  have hqf : 2 ≤ q ^ f :=
    le_trans hq ((pow_one q).symm.trans_le (Nat.pow_le_pow_right (by omega) hf))
  have hpure' : (WD.restrictSubgroup W' f deg' hdeg).IsWeilPureAt w ι frob' := fun μ hμ ↦ by
    change (endOf (((WD.restrictSubgroup W' f deg' hdeg).rep frob').val.map ι)).HasEigenvalue μ
      at hμ
    rw [show ((WD.restrictSubgroup W' f deg' hdeg).rep frob').val.map ι =
        ((WD.rep frob).val.map ι) ^ f by
      change (WD.rep (frob' : W)).val.map ι = _
      rw [hfrob', map_pow, Units.val_pow_eq_pow_val]
      exact (RingHom.mapMatrix ι).map_pow (WD.rep frob).val f] at hμ
    obtain ⟨a, ha, rfl⟩ := exists_eigenvalue_pow_eq _ f hμ
    rw [norm_pow, hpure a ha, ← Real.rpow_natCast _ f, ← Real.rpow_mul hq_nn, Nat.cast_pow,
      ← Real.rpow_natCast (q : ℝ) f, ← Real.rpow_mul hq_nn, mul_comm]
  exact ⟨hpure',
    monodromy_eq_zero_of_weilPure_frob hqf (WD.restrictSubgroup W' f deg' hdeg) w ι frob' hdeg'
      hpure'⟩
end PurityTheorems

/-! ### 5. Unramified Local-Global Weil–Deligne Rigidity and Steinberg Sharpness -/
private lemma exists_list_prod_charpolyRev {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (P : K[X]) (hP_deg : P.natDegree = n) (hP_mon : P.Monic) :
    ∃ β : Fin n → K, P.reflect n = ∏ j : Fin n, (1 - C (β j) * X) := by
  obtain ⟨ms, hms⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits P)
  have hcard : ms.card = n := by
    have hd := congrArg Polynomial.natDegree hms
    rw [hP_deg, hP_mon.leadingCoeff, map_one, one_mul,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at hd; exact hd.symm
  induction ms using Quotient.inductionOn with
  | _ L =>
    change Multiset.card (L : Multiset K) = n at hcard
    have hlen : L.length = n := by simpa using hcard
    refine ⟨fun j : Fin n ↦ L.get (Fin.cast hlen.symm j), ?_⟩
    rw [show P = ∏ j : Fin n, (X - C (L.get (Fin.cast hlen.symm j))) by
      change P = C P.leadingCoeff * (Multiset.map (fun x ↦ X - C x) (L : Multiset K)).prod at hms
      rw [hms, hP_mon.leadingCoeff, map_one, one_mul, Multiset.map_coe, Multiset.prod_coe,
        ← List.prod_ofFn]
      congr 1; apply List.ext_getElem <;> simp [hlen]]
    simpa [Finset.card_univ, Fintype.card_fin] using
      reflect_prod_X_sub_C Finset.univ (fun j : Fin n ↦ L.get (Fin.cast hlen.symm j))
private lemma trace_zpow_eq_of_charpolyRev_eq {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (g₁ g₂ : GL (Fin n) K) (hchar : g₁.val.charpolyRev = g₂.val.charpolyRev) (k : ℤ) :
    ((g₁ ^ k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).trace =
      ((g₂ ^ k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).trace := by
  have hsplit : ∀ g : GL (Fin n) K,
      ∃ β : Fin n → K, g.val.charpolyRev = ∏ j : Fin n, (1 - C (β j) * X) := fun g ↦ by
    obtain ⟨β, hβ⟩ := exists_list_prod_charpolyRev g.val.charpoly
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) (Matrix.charpoly_monic _)
    have hrev := Matrix.charpolyRev_eq_reflect g.val; rw [Fintype.card_fin] at hrev
    exact ⟨β, hrev.trans hβ⟩
  rcases k with m | m
  · obtain ⟨β, hβ⟩ := hsplit g₁
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [trace_pow_of_charpolyRev_eq_prod g₁.val β m hβ,
      trace_pow_of_charpolyRev_eq_prod g₂.val β m (hchar.symm.trans hβ)]
  · have hinv : (g₁⁻¹ : GL (Fin n) K).val.charpolyRev = (g₂⁻¹ : GL (Fin n) K).val.charpolyRev := by
      rw [charpolyRev_inv_eq_dualEulerPoly, charpolyRev_inv_eq_dualEulerPoly, hchar]
    obtain ⟨β, hβ⟩ := hsplit g₁⁻¹
    simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [trace_pow_of_charpolyRev_eq_prod (g₁⁻¹).val β (m + 1) hβ,
      trace_pow_of_charpolyRev_eq_prod (g₂⁻¹).val β (m + 1) (hinv.symm.trans hβ)]
/-- **Unramified Weil–Deligne Rigidity (Single-Field Form)**. -/
theorem unramified_weilDeligne_equiv_of_charpolyRev_eq {W K : Type*} [Group W] [Field K]
    [IsAlgClosed K] [CharZero K] {deg : W →* Multiplicative ℤ} {q n : ℕ}
    {WD₁ WD₂ : WeilDeligneRep deg q K n}
    (hunram₁ : WD₁.IsUnramified) (hunram₂ : WD₂.IsUnramified)
    (hss₁ : WD₁.IsFrobSemisimple) (hss₂ : WD₂.IsFrobSemisimple) {frob : W}
    (hdeg : Multiplicative.toAdd (deg frob) = 1 ∨ Multiplicative.toAdd (deg frob) = -1)
    (hchar : (WD₁.rep frob : Matrix (Fin n) (Fin n) K).charpolyRev =
      (WD₂.rep frob : Matrix (Fin n) (Fin n) K).charpolyRev) :
    Nonempty (WeilDeligneEquiv WD₁ WD₂) := by
  have hchar_eq : (glRepresentation WD₁.rep).character = (glRepresentation WD₂.rep).character := by
    ext w; rw [character_glRepresentation, character_glRepresentation]
    let d : ℤ := Multiplicative.toAdd (deg frob); let k : ℤ := d * Multiplicative.toAdd (deg w)
    have hdk : k * d = Multiplicative.toAdd (deg w) := by rcases hdeg with h | h <;> simp [k, d, h]
    have hi : (frob ^ k)⁻¹ * w ∈ inertiaSubgroup deg := by
      rw [mem_inertiaSubgroup_iff]; simp [map_zpow, toAdd_zpow, d, hdk]
    have hw : w = frob ^ k * ((frob ^ k)⁻¹ * w) := by group
    rw [show WD₁.rep w = WD₁.rep frob ^ k by rw [hw, map_mul, map_zpow, hunram₁.1 hi, mul_one],
      show WD₂.rep w = WD₂.rep frob ^ k by rw [hw, map_mul, map_zpow, hunram₂.1 hi, mul_one]]
    exact trace_zpow_eq_of_charpolyRev_eq (WD₁.rep frob) (WD₂.rep frob) hchar k
  have _ : (glRepresentation WD₁.rep).IsSemisimpleRepresentation := hss₁
  have _ : (glRepresentation WD₂.rep).IsSemisimpleRepresentation := hss₂
  obtain ⟨P, hP⟩ := (nonempty_equiv_glRepresentation_iff_exists_conj_gl WD₁.rep WD₂.rep).mp
    (Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
      (glRepresentation WD₁.rep) (glRepresentation WD₂.rep) hchar_eq)
  exact ⟨⟨P, hP, by rw [hunram₁.2, hunram₂.2, Matrix.mul_zero, Matrix.zero_mul]⟩⟩
private lemma exists_rational_unramifiedDiagWD_of_gl_charpolyRev
    {W K : Type*} [Group W] [Field K] {deg : W →* Multiplicative ℤ} {q n : ℕ}
    (j : AlgebraicClosure ℚ →+* K) (Qw : (AlgebraicClosure ℚ)[X])
    (g : GL (Fin n) K) (hchar : g.val.charpolyRev = Qw.map j) :
    ∃ γ : Fin n → (AlgebraicClosure ℚ)ˣ,
      ∀ frob : W, Multiplicative.toAdd (deg frob) = 1 →
        ((unramifiedDiagWD deg q γ).rep frob :
          Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)).charpolyRev = Qw := by
  have hdegQ : Qw.natDegree = n := by
    have h1 := congrArg Polynomial.natDegree hchar
    rw [Polynomial.natDegree_map_eq_of_injective j.injective] at h1
    have h2 := LinearMap.natDegree_projectiveCharpolyRev_eq_finrank_of_isUnit
      ⟨(glRepresentation (MonoidHom.id (GL (Fin n) K))).asGroupHom g, rfl⟩
    change (glRepresentation (MonoidHom.id (GL (Fin n) K)) g).projectiveCharpolyRev.natDegree =
      Module.finrank K (Fin n → K) at h2
    rw [projectiveCharpolyRev_glRepresentation, Module.finrank_fin_fun] at h2
    exact (h2.symm.trans h1).symm
  have hQ0 : Qw.coeff 0 = 1 := j.injective (by
    rw [← Polynomial.coeff_map, ← hchar, Matrix.coeff_charpolyRev_zero, map_one])
  let P : (AlgebraicClosure ℚ)[X] := Qw.reflect n
  have hP_lead : P.coeff n = 1 := by
    dsimp only [P]; rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, hQ0]
  have hP_deg : P.natDegree = n := le_antisymm
    (Polynomial.natDegree_reflect_le.trans (by rw [hdegQ, max_self]))
    (Polynomial.le_natDegree_of_ne_zero (hP_lead.symm ▸ one_ne_zero))
  obtain ⟨β, hβ⟩ := exists_list_prod_charpolyRev P hP_deg
    (by rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_lead])
  have hQ_prod : Qw = ∏ i : Fin n, (1 - C (β i) * X) :=
    (Polynomial.reflect_reflect (p := Qw) (N := n)).symm.trans hβ
  have hne0 : ∀ i : Fin n, β i ≠ 0 := fun i h0 ↦ by
    let ι : AlgebraicClosure ℚ →+* ℂ := Classical.choice inferInstance
    have hsub : (∏ k : Fin n, (1 - C (β k) * X)).map ι =
        unramifiedSatakeInvPoly (fun k ↦ ι (β k)) :=
      map_rationalInvPoly_eq_unramifiedSatakeInvPoly ι β
    have htop : Qw.coeff n = 0 := ι.injective <| by
      rw [← Polynomial.coeff_map, hQ_prod, hsub, coeff_top_unramifiedSatakeInvPoly,
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, map_zero]), mul_zero, map_zero]
    have hQ_ne : Qw ≠ 0 := fun h0' ↦ one_ne_zero (hQ0.symm.trans (by rw [h0']; simp))
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne (by rw [Polynomial.leadingCoeff, hdegQ, htop])
  refine ⟨fun i ↦ Units.mk0 (β i) (hne0 i), fun frob hfrob ↦ ?_⟩
  rw [coe_unramifiedDiagWD_rep, Matrix.charpolyRev_diagonal, hQ_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp [hfrob]
private lemma two_le_absNorm_heightOneSpectrum {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm w.asIdeal := by
  have := mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot
  have := mt Ideal.absNorm_eq_one_iff.mp w.isPrime.ne_top; omega
private lemma isUnramified_unramifiedDiagWD {W K : Type*} [Group W] [Field K]
    (deg : W →* Multiplicative ℤ) (q : ℕ) {n : ℕ} (γ : Fin n → Kˣ) :
    (unramifiedDiagWD deg q γ).IsUnramified :=
  ⟨fun i hi ↦ Units.ext (by
    rw [coe_unramifiedDiagWD_rep, (mem_inertiaSubgroup_iff deg i).mp hi]
    ext a b; by_cases hab : a = b <;> simp [hab]), rfl⟩
private lemma map_unramifiedDiagWD {W K L : Type*} [Group W] [Field K] [Field L]
    (deg : W →* Multiplicative ℤ) (q : ℕ) {n : ℕ} (γ : Fin n → Kˣ) (φ : K →+* L) :
    (unramifiedDiagWD deg q γ).map φ =
      unramifiedDiagWD deg q (fun j ↦ Units.map φ.toMonoidHom (γ j)) := by
  ext u a b
  · by_cases hab : a = b
    · subst hab; simp [WeilDeligneRep.map, map_zpow₀]
    · simp [WeilDeligneRep.map, hab]
  · simp [WeilDeligneRep.map, unramifiedDiagWD]

/-- **Unramified Local-Global Weil–Deligne Rigidity across Weakly Compatible Systems**
(Deligne 1973; Taylor–Yoshida 2007; Caraiani 2012). -/
theorem unramified_localGlobal_weilDeligne_rigidity
    {F W : Type*} [Field F] [NumberField F] [Group W] {n : ℕ}
    (deg : W →* Multiplicative ℤ) (frob : W) (hdeg : Multiplicative.toAdd (deg frob) = 1)
    {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {ρ_sys : ∀ idx : PadicPrimeIndex, Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField}
    (hcompat : PaperLib.GaloisRep.IsWeaklyCompatibleSystem S₀ ρ_sys)
    {w : HeightOneSpectrum (𝓞 F)} (hw : w ∉ S₀) :
    let q_w := Ideal.absNorm w.asIdeal
    ∃ (Qw : (AlgebraicClosure ℚ)[X]) (WD₀ : WeilDeligneRep deg q_w (AlgebraicClosure ℚ) n),
      WD₀.IsUnramified ∧ WD₀.IsFrobSemisimple ∧
      (WD₀.rep frob : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)).charpolyRev = Qw ∧
      ∀ (idx : PadicPrimeIndex), (idx.prime : 𝓞 F) ∉ w.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
          (σ : Field.absoluteGaloisGroup F),
          IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
          ∀ (WD_idx : WeilDeligneRep deg q_w idx.CoeffField n),
            WD_idx.IsUnramified → WD_idx.IsFrobSemisimple →
            (WD_idx.rep frob : Matrix (Fin n) (Fin n) idx.CoeffField).charpolyRev =
              (glRepresentation (ρ_sys idx) σ).projectiveCharpolyRev →
            Nonempty (WeilDeligneEquiv (WD₀.map idx.embedding) WD_idx) ∧
              WD_idx.localEulerPoly
                (Nat.cast_ne_zero.mpr (by have := two_le_absNorm_heightOneSpectrum w; omega))
                frob = Qw.map idx.embedding := by
  intro q_w; obtain ⟨Qw, hQw⟩ := hcompat w hw
  obtain ⟨idx₀, hidx₀⟩ := exists_padicPrimeIndex_not_mem_badPlaceSet hw
  obtain ⟨Q₀, hQ₀p, hQ₀l, σ₀, hσ₀⟩ := exists_prime_and_isArithFrobAt_algebraicClosure w
  have _ : Q₀.IsPrime := hQ₀p; have _ : Q₀.LiesOver w.asIdeal := hQ₀l
  have hchar₀ : (ρ_sys idx₀ σ₀ : Matrix (Fin n) (Fin n) idx₀.CoeffField).charpolyRev =
      Qw.map idx₀.embedding := by
    rw [← projectiveCharpolyRev_glRepresentation]
    exact (hQw idx₀ (fun hm ↦ hidx₀ (Or.inr hm)) Q₀).2 σ₀ hσ₀
  obtain ⟨γ, hγ⟩ := exists_rational_unramifiedDiagWD_of_gl_charpolyRev (deg := deg) (q := q_w)
    idx₀.embedding Qw (ρ_sys idx₀ σ₀) hchar₀
  let WD₀ := unramifiedDiagWD deg q_w γ
  refine ⟨Qw, WD₀, isUnramified_unramifiedDiagWD deg q_w γ,
    isFrobSemisimple_unramifiedDiagWD deg q_w γ, hγ frob hdeg,
    fun idx hℓ Q _ _ σ hσ WD_idx hunram hss hmatch ↦ ?_⟩
  have hq_ne : (q_w : idx.CoeffField) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := two_le_absNorm_heightOneSpectrum w; omega)
  have hchar_idx := hmatch.trans ((hQw idx hℓ Q).2 σ hσ)
  have hchar_m : ((WD₀.map idx.embedding).rep frob :
      Matrix (Fin n) (Fin n) idx.CoeffField).charpolyRev = Qw.map idx.embedding := by
    change ((WD₀.rep frob).val.map idx.embedding).charpolyRev = _
    rw [Matrix.charpolyRev_map, hγ frob hdeg]
  refine ⟨unramified_weilDeligne_equiv_of_charpolyRev_eq
    (by rw [map_unramifiedDiagWD]; exact isUnramified_unramifiedDiagWD deg q_w _) hunram
    (by rw [map_unramifiedDiagWD]; exact isFrobSemisimple_unramifiedDiagWD deg q_w _) hss
    (Or.inl hdeg) (hchar_m.trans hchar_idx.symm), ?_⟩
  rw [WD_idx.localEulerPoly_eq_charpolyRev_of_isUnramified hq_ne hunram frob, hchar_idx]
/-- **Polarized Compatible-System Local-Global Weil–Deligne Rigidity and Monodromy–Weight Purity**.
-/
theorem polarized_compatibleSystem_weilDeligne_rigidity_and_purity
    {F W : Type*} [Field F] [NumberField F] [Group W] {n : ℕ}
    (deg : W →* Multiplicative ℤ) (frob : W) (hdeg : Multiplicative.toAdd (deg frob) = 1)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    {ρ_sys : ∀ idx : PadicPrimeIndex, Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField}
    (hsys : ∀ idx : PadicPrimeIndex,
      HasPolarizedSatakeFrobenius idx.prime i_inf idx.embedding S₀ α (ρ_sys idx))
    {w : HeightOneSpectrum (𝓞 F)} (hw : w ∉ S₀)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1)
      (satakeRationalPoly i_inf (normalizedSatakeTuple α w))) :
    let q_w := Ideal.absNorm w.asIdeal
    (∀ j : Fin n, ‖(α w j : ℂ)‖ = 1) ∧ ‖∑ j : Fin n, (α w j : ℂ)‖ ≤ (n : ℝ) ∧
    ∃ WD₀ : WeilDeligneRep deg q_w (AlgebraicClosure ℚ) n,
      WD₀.IsUnramified ∧ WD₀.IsFrobSemisimple ∧
      ∀ (idx : PadicPrimeIndex), (idx.prime : 𝓞 F) ∉ w.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
          (σ : Field.absoluteGaloisGroup F),
          IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
          ∀ (WD_idx : WeilDeligneRep deg q_w idx.CoeffField n),
            (WD_idx.rep frob : Matrix (Fin n) (Fin n) idx.CoeffField).charpolyRev =
              (glRepresentation (ρ_sys idx) σ).projectiveCharpolyRev →
            WD_idx.monodromy = 0 ∧
              (WD_idx.IsInertiaUnramified → WD_idx.IsFrobSemisimple →
                Nonempty (WeilDeligneEquiv (WD₀.map idx.embedding) WD_idx)) := by
  intro q_w
  have hcompat := (isWeaklyCompatibleSystem_of_polarizedSatakeFrobenius i_inf S₀ α hsys).1
  obtain ⟨idx₀, hidx₀⟩ := exists_padicPrimeIndex_not_mem_badPlaceSet hw
  obtain ⟨Qw₀, hQw₀_inf, _⟩ := hsys idx₀ w hw (fun hm ↦ hidx₀ (Or.inr hm))
  have hP_inf : (satakeRationalPoly i_inf (normalizedSatakeTuple α w)).map i_inf =
      frobNormalizedSatakePoly w α := by
    rw [← satakeRationalPoly_eq_of_map_eq hQw₀_inf, hQw₀_inf]; rfl
  obtain ⟨_, WD₀, hunram₀, hss₀, _, hrig⟩ :=
    unramified_localGlobal_weilDeligne_rigidity deg frob hdeg hcompat hw
  refine ⟨norm_satakeParam_eq_one i_inf w α hP_inf hpure,
    norm_sum_satakeParam_le i_inf w α hP_inf hpure, WD₀, hunram₀, hss₀,
    fun idx hℓ Q _ _ σ hσ WD_idx hmatch ↦ ?_⟩
  have hchar_idx : (WD_idx.rep frob : Matrix (Fin n) (Fin n) idx.CoeffField).charpolyRev =
      (satakeRationalPoly i_inf (normalizedSatakeTuple α w)).map idx.embedding := by
    obtain ⟨Q', hQ'_inf, hQ'_frob⟩ := hsys idx w hw hℓ
    rw [hmatch, (hQ'_frob Q).2 σ hσ, satakeRationalPoly_eq_of_map_eq hQ'_inf]
  have hN0 := monodromy_eq_zero_of_isWeilPureFrobPoly (two_le_absNorm_heightOneSpectrum w)
    idx.embedding WD_idx frob (by omega) hchar_idx hpure
  exact ⟨hN0, fun hin hss ↦ (hrig idx hℓ Q σ hσ WD_idx ⟨hin, hN0⟩ hss hmatch).1⟩
/-- Rank-$2$ **Steinberg Weil–Deligne representation** $\mathrm{Sp}_2$. -/
@[expose] def steinbergWeilDeligne {W K : Type*} [Group W] [Field K]
    (deg : W →* Multiplicative ℤ) (q : ℕ) (hqK : (q : K) ≠ 0) :
    WeilDeligneRep deg q K 2 where
  rep :=
    { toFun := fun w ↦ diagonalGL ![Units.mk0 (q : K) hqK ^ Multiplicative.toAdd (deg w), 1]
      map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [coe_diagonalGL])
      map_mul' := fun w₁ w₂ ↦ Units.ext (by
        rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
          Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp [zpow_add]) }
  monodromy := !![0, 1; 0, 0]
  monodromy_pow_eq_zero := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  intertwine w := by
    let qU : Kˣ := Units.mk0 (q : K) hqK
    have hmul : diagonalGL ![qU ^ Multiplicative.toAdd (deg w), 1] *
        diagonalGL ![qU ^ (-Multiplicative.toAdd (deg w)), 1] = 1 := Units.ext (by
      rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qU, mul_inv_cancel₀ (zpow_ne_zero _ hqK)])
    change (diagonalGL ![qU ^ Multiplicative.toAdd (deg w), 1] : Matrix (Fin 2) (Fin 2) K) *
        !![0, 1; 0, 0] *
        ((diagonalGL ![qU ^ Multiplicative.toAdd (deg w), 1])⁻¹ : GL (Fin 2) K).val =
      ((q : K) ^ Multiplicative.toAdd (deg w)) • !![0, 1; 0, 0]
    rw [mul_eq_one_iff_inv_eq.mp hmul, coe_diagonalGL, coe_diagonalGL]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, qU]
/-- **Sharpness of Weil Purity and Monodromy $L$-Factor Degree Drop on $\mathrm{Sp}_2$**. -/
theorem steinbergWeilDeligne_sharpness {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) {q : ℕ} (hq : 2 ≤ q) (frob : W)
    (hdeg : Multiplicative.toAdd (deg frob) = 1) :
    let hqQ : (q : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let WD := steinbergWeilDeligne deg q hqQ
    WD.monodromy ≠ 0 ∧
    (WD.rep frob : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)).charpolyRev =
      borelEisensteinFrobPoly q ∧
    ¬ IsWeilPureFrobPoly q (2 - 1) (borelEisensteinFrobPoly q) ∧
    WD.localEulerPoly hqQ frob = 1 - C (q : AlgebraicClosure ℚ) * X ∧
    (WD.localEulerPoly hqQ frob).natDegree = 1 := by
  intro hqQ WD
  have hN_ne : WD.monodromy ≠ 0 := fun h0 ↦ by
    simpa [WD, steinbergWeilDeligne] using congrFun (congrFun h0 0) 1
  have hchar : (WD.rep frob : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)).charpolyRev =
      borelEisensteinFrobPoly q := by
    rw [show (WD.rep frob : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) =
        Matrix.diagonal ![(q : AlgebraicClosure ℚ), 1] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [WD, steinbergWeilDeligne, coe_diagonalGL,
            hdeg],
      Matrix.charpolyRev_diagonal,
      show borelEisensteinFrobPoly q =
        ∏ j : Fin 2, (1 - C (![(q : AlgebraicClosure ℚ), 1] j) * X) from rationalInvPoly_def _]
  have heuler : WD.localEulerPoly hqQ frob = 1 - C (q : AlgebraicClosure ℚ) * X := by
    let e₁ : Fin 2 → AlgebraicClosure ℚ := ![1, 0]
    have he₁ : e₁ ∈ WD.monodromyInertiaInvariant := ⟨by
      ext k; fin_cases k <;> simp [WD, steinbergWeilDeligne, e₁, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two], fun i hi ↦ by
      have hi0 := (mem_inertiaSubgroup_iff deg i).mp hi
      ext k; fin_cases k <;> simp [WD, steinbergWeilDeligne, coe_diagonalGL, e₁,
        Matrix.mulVec_diagonal, hi0]⟩
    let iso : WD.monodromyInertiaInvariant ≃ₗ[AlgebraicClosure ℚ] AlgebraicClosure ℚ :=
      { toFun := fun v ↦ v.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨c • e₁, WD.monodromyInertiaInvariant.smul_mem c he₁⟩
        left_inv := fun v ↦ Subtype.ext (funext fun k ↦ by
          have hv1 : v.1 1 = 0 := by
            simpa [WD, steinbergWeilDeligne, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
              congrFun v.2.1 0
          fin_cases k <;> simp [e₁, hv1])
        right_inv := fun _ ↦ by simp [e₁] }
    let scaleQ : Module.End (AlgebraicClosure ℚ) (AlgebraicClosure ℚ) :=
      (q : AlgebraicClosure ℚ) • LinearMap.id
    have hrev := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
      (θ := RingHom.id (AlgebraicClosure ℚ)) (θ' := RingHom.id (AlgebraicClosure ℚ)) iso
      (f := WD.frobOnInvariant hqQ frob) (g := scaleQ) fun x ↦ by
        simp only [scaleQ, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
          WeilDeligneRep.frobOnInvariant, LinearMap.restrict_apply, glRepresentation_apply, iso,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        simp [WD, steinbergWeilDeligne, coe_diagonalGL, hdeg, Matrix.mulVec_diagonal]
    rw [Polynomial.map_id] at hrev
    rw [WeilDeligneRep.localEulerPoly, ← hrev,
      LinearMap.projectiveCharpolyRev_eq_charpolyRev
        (Module.Basis.singleton Unit (AlgebraicClosure ℚ)),
      show LinearMap.toMatrix (Module.Basis.singleton Unit (AlgebraicClosure ℚ))
        (Module.Basis.singleton Unit (AlgebraicClosure ℚ)) scaleQ =
        Matrix.diagonal (fun _ : Unit ↦ (q : AlgebraicClosure ℚ)) from by
          ext ⟨⟩ ⟨⟩; simp [scaleQ, LinearMap.toMatrix_apply],
      Matrix.charpolyRev_diagonal]; simp
  refine ⟨hN_ne, hchar, not_isWeilPureFrobPoly_borelEisensteinFrobPoly hq, heuler, ?_⟩
  have h1 : (C (q : AlgebraicClosure ℚ) * X).natDegree = 1 := Polynomial.natDegree_C_mul_X _ hqQ
  rw [heuler,
    Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by rw [Polynomial.natDegree_one, h1]; omega),
    h1]
/-- **Rank-One Polarized Local-Global Realization** via `isWeaklyCompatibleSystem_trivial_one`. -/
theorem trivial_rankOne_localGlobal_weilDeligne_realization
    {F W : Type*} [Field F] [NumberField F] [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W) (hdeg : Multiplicative.toAdd (deg frob) = 1)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (w : HeightOneSpectrum (𝓞 F)) :
    ∃ WD₀ : WeilDeligneRep deg (Ideal.absNorm w.asIdeal) (AlgebraicClosure ℚ) 1,
      WD₀.IsUnramified ∧ WD₀.IsFrobSemisimple ∧
      ∀ (idx : PadicPrimeIndex), (idx.prime : 𝓞 F) ∉ w.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
          (σ : Field.absoluteGaloisGroup F),
          IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
          ∀ (WD_idx : WeilDeligneRep deg (Ideal.absNorm w.asIdeal) idx.CoeffField 1),
            (WD_idx.rep frob : Matrix (Fin 1) (Fin 1) idx.CoeffField).charpolyRev =
              LinearMap.projectiveCharpolyRev (glRepresentation
                (1 : Field.absoluteGaloisGroup F →* GL (Fin 1) idx.CoeffField) σ) →
            WD_idx.monodromy = 0 ∧
              (WD_idx.IsInertiaUnramified → WD_idx.IsFrobSemisimple →
                Nonempty (WeilDeligneEquiv (WD₀.map idx.embedding) WD_idx)) := by
  have htriv := (isWeaklyCompatibleSystem_trivial_one (F := F) i_inf).1
  have hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (1 - 1)
      (satakeRationalPoly i_inf (normalizedSatakeTuple (fun _ (_ : Fin 1) ↦ (1 : ℂˣ)) w)) := by
    have hpoly : satakeRationalPoly i_inf
        (normalizedSatakeTuple (fun _ (_ : Fin 1) ↦ (1 : ℂˣ)) w) = 1 - X :=
      (satakeRationalPoly_eq_of_map_eq (by
        rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one]
        have h0 : normalizedSatakeTuple (fun _ (_ : Fin 1) ↦ (1 : ℂˣ)) w 0 = 1 := by
          change ((Ideal.absNorm w.asIdeal : ℂ) ^ (((((1 : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ)) *
            ((1 : ℂˣ) : ℂ) = 1; norm_num
        rw [h0]; simp)).symm
    rw [hpoly]; intro ι z _ hz
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_eq_zero] at hz
    rw [← hz, norm_one, inv_one]; simp
  exact (polarized_compatibleSystem_weilDeligne_rigidity_and_purity deg frob hdeg i_inf ∅
    (fun _ (_ : Fin 1) ↦ (1 : ℂˣ)) htriv (Finset.notMem_empty w) hpure).2.2

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
