module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugate-Self-Dual Langlands Parameters and the Unitary Base-Change L-Embedding

Concrete algebraic theory of reverse characteristic polynomials, the contragredient automorphism on
$\mathrm{GL}_n(C)$, twisted tensor (Asai) operators $\mathrm{Asai}^{\pm}(g_1, g_2)$,
conjugate-self-dual Langlands parameter pairs and their contragredient Rankin–Selberg polynomial
equivalence, the pinned unitary outer involution $\theta_n$, the quadratic base-change
$L$-homomorphism $\iota_{\mathrm{BC}} : {}^L U_n(C) \to {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$,
the universal base-change Rankin–Selberg-to-Asai factorization, and the sharpness counterexample
establishing necessity of conjugate-self-duality (Cartier 1979, Goldberg 1994 §§2–4).

## Main declarations

- `AsaiTensorFactorization.ConjugateSelfDual.revCharPoly`,
  `AsaiTensorFactorization.ConjugateSelfDual.revCharPoly_conj_gl`,
  `AsaiTensorFactorization.ConjugateSelfDual.revCharPoly_mul_revCharPoly_neg`
- `AsaiTensorFactorization.ConjugateSelfDual.contragredientGL`,
  `AsaiTensorFactorization.ConjugateSelfDual.contragredientGLMulEquiv`,
  `AsaiTensorFactorization.ConjugateSelfDual.asaiPlus`,
  `AsaiTensorFactorization.ConjugateSelfDual.asaiMinus`,
  `AsaiTensorFactorization.ConjugateSelfDual.IsConjugateSelfDualPair`,
  `AsaiTensorFactorization.ConjugateSelfDual.IsSelfReciprocal`,
  `AsaiTensorFactorization.ConjugateSelfDual.isConjugateSelfDualPair_diagGL_iff_isSelfReciprocal`,
  `AsaiTensorFactorization.ConjugateSelfDual.kronecker_conj_of_intertwiner`,
  `AsaiTensorFactorization.ConjugateSelfDual.IsConjugateSelfDualPair.asai_mul_eq_rankinSelberg`
- `AsaiTensorFactorization.ConjugateSelfDual.pinnedPhiGL`,
  `AsaiTensorFactorization.ConjugateSelfDual.thetaGL`,
  `AsaiTensorFactorization.ConjugateSelfDual.UnitaryLGroup`,
  `AsaiTensorFactorization.ConjugateSelfDual.ResGLnLGroup`,
  `AsaiTensorFactorization.ConjugateSelfDual.baseChangeLHom`,
  `AsaiTensorFactorization.ConjugateSelfDual.asaiPlusRep`,
  `AsaiTensorFactorization.ConjugateSelfDual.asaiMinusRep`,
  `AsaiTensorFactorization.ConjugateSelfDual.isConjugateSelfDualPair_thetaGL`,
  `AsaiTensorFactorization.ConjugateSelfDual.asai_mul_thetaGL_eq_rankinSelberg_comp_sq`
- `AsaiTensorFactorization.ConjugateSelfDual.rankOne_asai_eq_rankinSelberg_iff_conjugateSelfDual`,
  `AsaiTensorFactorization.ConjugateSelfDual.not_isConjugateSelfDualPair_rat_counterexample`,
  `AsaiTensorFactorization.ConjugateSelfDual.nonConjugateSelfDual_rat_counterexample`
-/

@[expose] public section

namespace AsaiTensorFactorization.ConjugateSelfDual

open Matrix Polynomial
open scoped Kronecker

/-! ### 1. Reverse Characteristic Polynomials and Opposite-Sign Square Factorization -/

section RevCharPoly

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : Type*} [CommRing C]

/-- The reverse characteristic polynomial $\det(1 - X \cdot M) \in C[X]$ of a square matrix $M$,
governing unramified Euler factors under $X = q_v^{-s}$. -/
noncomputable def revCharPoly (M : Matrix ι ι C) : C[X] :=
  Matrix.det ((1 : Matrix ι ι C[X]) - (Polynomial.X : C[X]) • M.map Polynomial.C)

/-- Definitional unfolding of `revCharPoly`. -/
theorem revCharPoly_def (M : Matrix ι ι C) :
    revCharPoly M =
      Matrix.det ((1 : Matrix ι ι C[X]) - (Polynomial.X : C[X]) • M.map Polynomial.C) :=
  rfl

/-- The reverse characteristic polynomial of the zero matrix is `1`. -/
@[simp]
theorem revCharPoly_zero : revCharPoly (0 : Matrix ι ι C) = 1 := by
  simp [revCharPoly]

/-- Evaluating `revCharPoly M` at `X = 0` yields `1`. -/
@[simp]
theorem revCharPoly_eval_zero (M : Matrix ι ι C) : (revCharPoly M).eval 0 = 1 := by
  rw [revCharPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmat : (RingHom.mapMatrix (Polynomial.evalRingHom 0))
      ((1 : Matrix ι ι C[X]) - (Polynomial.X : C[X]) • M.map Polynomial.C) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  rw [hmat, Matrix.det_one]

/-- Reindexing rows and columns by `e : ι ≃ κ` preserves `revCharPoly`. -/
theorem revCharPoly_reindex (e : ι ≃ κ) (M : Matrix ι ι C) :
    revCharPoly (Matrix.reindex e e M) = revCharPoly M := by
  rw [revCharPoly_def, revCharPoly_def]
  have hmat : (1 : Matrix κ κ C[X]) -
        (Polynomial.X : C[X]) • (Matrix.reindex e e M).map Polynomial.C =
      Matrix.reindex e e
        ((1 : Matrix ι ι C[X]) - (Polynomial.X : C[X]) • M.map Polynomial.C) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  rw [hmat, Matrix.det_reindex_self]

/-- The reverse characteristic polynomial of a diagonal matrix factors into linear Euler terms. -/
@[simp]
theorem revCharPoly_diagonal (d : ι → C) :
    revCharPoly (Matrix.diagonal d) = ∏ i : ι, (1 - Polynomial.C (d i) * Polynomial.X) := by
  rw [revCharPoly_def]
  have hmat : (1 : Matrix ι ι C[X]) -
        (Polynomial.X : C[X]) • (Matrix.diagonal d).map Polynomial.C =
      Matrix.diagonal (fun i ↦ 1 - Polynomial.C (d i) * Polynomial.X) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      ring
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [hmat, Matrix.det_diagonal]

/-- Negating a matrix substitutes `-X` for `X` in `revCharPoly`. -/
theorem revCharPoly_neg (M : Matrix ι ι C) :
    revCharPoly (-M) = (revCharPoly M).comp (-Polynomial.X) := by
  rw [revCharPoly_def, revCharPoly_def]
  let φ : C[X] →+* C[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  change _ = φ _
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [φ, sub_neg_eq_add]
  · simp [φ, Matrix.one_apply_ne hij]

/-- Invariance of `revCharPoly` under conjugation by any `P : Matrix.GeneralLinearGroup ι C`. -/
theorem revCharPoly_conj_gl (P : Matrix.GeneralLinearGroup ι C) (M : Matrix ι ι C) :
    revCharPoly (P.val * M * (P⁻¹).val) = revCharPoly M := by
  rw [revCharPoly_def, revCharPoly_def]
  let cHom : C →+* C[X] := Polynomial.C
  let PX : Matrix.GeneralLinearGroup ι C[X] := Matrix.GeneralLinearGroup.map cHom P
  have hconj : (1 : Matrix ι ι C[X]) -
        (Polynomial.X : C[X]) • (P.val * M * (P⁻¹).val).map Polynomial.C =
      PX.val * ((1 : Matrix ι ι C[X]) - (Polynomial.X : C[X]) • M.map Polynomial.C) *
        (PX⁻¹).val := by
    have hPX_val : PX.val = P.val.map Polynomial.C := rfl
    have hPX_inv : (PX⁻¹).val = (P⁻¹).val.map Polynomial.C := rfl
    have hmap : (P.val * M * (P⁻¹).val).map (Polynomial.C : C →+* C[X]) =
        PX.val * M.map Polynomial.C * (PX⁻¹).val := by
      rw [hPX_val, hPX_inv]
      simpa only [RingHom.mapMatrix_apply] using
        ((RingHom.mapMatrix cHom).map_mul (P.val * M) (P⁻¹).val).trans
          (congrArg (· * (RingHom.mapMatrix cHom) (P⁻¹).val)
            ((RingHom.mapMatrix cHom).map_mul P.val M))
    have hinv : PX.val * (PX⁻¹).val = 1 := Units.mul_inv PX
    rw [hmap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Units.mul_inv, Matrix.det_one, one_mul]

/-- Universal opposite-sign factorization: for every square matrix $M$,
$\det(1 - X M)\,\det(1 - X(-M)) = \det(1 - X M^2)(X^2)$. -/
theorem revCharPoly_mul_revCharPoly_neg (M : Matrix ι ι C) :
    revCharPoly M * revCharPoly (-M) = (revCharPoly (M * M)).comp (Polynomial.X ^ 2) := by
  rw [revCharPoly_def, revCharPoly_def, revCharPoly_def, ← Matrix.det_mul]
  let φ : C[X] →+* C[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
  change _ = φ _
  rw [RingHom.map_det]
  congr 1
  have hmap_neg : (-M).map (Polynomial.C : C →+* C[X]) =
      -M.map (Polynomial.C : C →+* C[X]) := by
    refine Matrix.ext fun i j ↦ ?_
    simp
  have hmap_sq : (M * M).map (Polynomial.C : C →+* C[X]) =
      M.map Polynomial.C * M.map Polynomial.C := by
    simpa only [RingHom.mapMatrix_apply] using
      (RingHom.mapMatrix (Polynomial.C : C →+* C[X])).map_mul M M
  rw [hmap_neg, smul_neg, sub_neg_eq_add]
  calc
    ((1 : Matrix ι ι C[X]) - (Polynomial.X : C[X]) • M.map Polynomial.C) *
        (1 + (Polynomial.X : C[X]) • M.map Polynomial.C)
      = 1 - (Polynomial.X ^ 2 : C[X]) • (M * M).map Polynomial.C := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← hmap_sq]
        abel
    _ = (RingHom.mapMatrix φ)
          ((1 : Matrix ι ι C[X]) - (Polynomial.X : C[X]) • (M * M).map Polynomial.C) := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp [φ, -Matrix.map_mul]
        · simp [φ, Matrix.one_apply_ne hij, -Matrix.map_mul]

end RevCharPoly

/-! ### 2. Contragredient Automorphism, Twisted Asai Operators, and Conjugate-Self-Duality -/

section ContragredientAndAsai

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Transpose of an invertible matrix as an element of `Matrix.GeneralLinearGroup (Fin n) C`. -/
def transposeGL (A : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup (Fin n) C where
  val := A.val.transpose
  inv := (A⁻¹).val.transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- The contragredient automorphism $A \mapsto (A^{\mathsf{T}})^{-1}$ on $\mathrm{GL}_n(C)$. -/
def contragredientGL (A : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup (Fin n) C :=
  (transposeGL A)⁻¹

/-- Underlying matrix of `contragredientGL A`. -/
@[simp]
theorem val_contragredientGL (A : Matrix.GeneralLinearGroup (Fin n) C) :
    (contragredientGL A).val = (A⁻¹).val.transpose :=
  rfl

/-- Underlying matrix of `(contragredientGL A)⁻¹`. -/
@[simp]
theorem val_inv_contragredientGL (A : Matrix.GeneralLinearGroup (Fin n) C) :
    (contragredientGL A)⁻¹.val = A.val.transpose :=
  rfl

/-- `contragredientGL` preserves the identity matrix. -/
@[simp]
theorem contragredientGL_one :
    contragredientGL (1 : Matrix.GeneralLinearGroup (Fin n) C) = 1 := by
  apply Units.ext
  simp

/-- `contragredientGL` is multiplicative on `Matrix.GeneralLinearGroup (Fin n) C`. -/
@[simp]
theorem contragredientGL_mul (A B : Matrix.GeneralLinearGroup (Fin n) C) :
    contragredientGL (A * B) = contragredientGL A * contragredientGL B := by
  apply Units.ext
  rw [val_contragredientGL, _root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
    Units.val_mul, val_contragredientGL, val_contragredientGL]

/-- `contragredientGL` is involutive. -/
@[simp]
theorem contragredientGL_contragredientGL (A : Matrix.GeneralLinearGroup (Fin n) C) :
    contragredientGL (contragredientGL A) = A := by
  apply Units.ext
  rw [val_contragredientGL, val_inv_contragredientGL, Matrix.transpose_transpose]

/-- `contragredientGL` commutes with group inversion. -/
@[simp]
theorem contragredientGL_inv (A : Matrix.GeneralLinearGroup (Fin n) C) :
    contragredientGL A⁻¹ = (contragredientGL A)⁻¹ := by
  apply Units.ext
  rw [val_contragredientGL, inv_inv, val_inv_contragredientGL]

end ContragredientAndAsai

/-- The contragredient bundled as a group automorphism of $\mathrm{GL}_n(C)$. -/
def contragredientGLMulEquiv (n : ℕ) (C : Type*) [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n) C ≃* Matrix.GeneralLinearGroup (Fin n) C where
  toFun := contragredientGL
  invFun := contragredientGL
  left_inv := contragredientGL_contragredientGL
  right_inv := contragredientGL_contragredientGL
  map_mul' := contragredientGL_mul

section DiagAndPerm

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Diagonal invertible matrix in $\mathrm{GL}_n(C)$ attached to a unit tuple `μ : Fin n → Cˣ`. -/
def diagGL (μ : Fin n → Cˣ) : Matrix.GeneralLinearGroup (Fin n) C where
  val := Matrix.diagonal fun i ↦ (μ i).val
  inv := Matrix.diagonal fun i ↦ ((μ i)⁻¹).val
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

/-- Underlying matrix of `diagGL μ`. -/
@[simp]
theorem val_diagGL (μ : Fin n → Cˣ) :
    (diagGL μ).val = Matrix.diagonal fun i ↦ (μ i).val :=
  rfl

/-- Identity tuple gives `1` in `GL_n(C)`. -/
@[simp]
theorem diagGL_one : diagGL (1 : Fin n → Cˣ) = 1 := by
  apply Units.ext
  simp [diagGL]

/-- Pointwise multiplication of unit tuples corresponds to matrix multiplication of `diagGL`. -/
@[simp]
theorem diagGL_mul (μ ν : Fin n → Cˣ) : diagGL μ * diagGL ν = diagGL (μ * ν) := by
  apply Units.ext
  simp [diagGL, Matrix.diagonal_mul_diagonal]

/-- Contragredient of a diagonal invertible matrix inverts every diagonal eigenvalue. -/
@[simp]
theorem contragredientGL_diagGL (μ : Fin n → Cˣ) :
    contragredientGL (diagGL μ) = diagGL (fun i ↦ (μ i)⁻¹) := by
  apply Units.ext
  change ((diagGL μ)⁻¹).val.transpose = _
  have hinv : ((diagGL μ)⁻¹).val = Matrix.diagonal fun i ↦ ((μ i)⁻¹).val := rfl
  rw [hinv, Matrix.diagonal_transpose]
  rfl

/-- Invertible permutation matrix in $\mathrm{GL}_n(C)$ associated with `σ : Equiv.Perm (Fin n)`. -/
def permGL (σ : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) C where
  val := σ.permMatrix C
  inv := (σ⁻¹).permMatrix C
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Conjugating `diagGL μ` by `permGL σ` permutes diagonal entries by `σ`. -/
theorem permGL_mul_diagGL_mul_inv (σ : Equiv.Perm (Fin n)) (μ : Fin n → Cˣ) :
    permGL σ * diagGL μ * (permGL σ)⁻¹ = diagGL (fun i ↦ μ (σ i)) := by
  apply Units.ext
  ext i j
  have hval : (permGL σ * diagGL μ * (permGL σ)⁻¹).val =
      σ.permMatrix C * (Matrix.diagonal fun k ↦ (μ k).val) * (σ.permMatrix C).transpose := by
    simp [permGL]
  rw [hval, val_diagGL, Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij
        simp [PEquiv.toMatrix_apply]
      · simp [hij]
    · intro k _ hk
      have hne : σ i ≠ k := Ne.symm hk
      simp [PEquiv.toMatrix_apply, hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · intro k _ hk
    have hne : σ j ≠ k := Ne.symm hk
    rw [Matrix.transpose_apply]
    simp [PEquiv.toMatrix_apply, hne]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

end DiagAndPerm

/-- The tensor-factor swap matrix $S$ on $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
def swapMat (n : ℕ) (C : Type*) [CommRing C] :
    Matrix (Fin n × Fin n) (Fin n × Fin n) C :=
  Matrix.of fun p q ↦ if p.swap = q then 1 else 0

section SwapMatLemmas

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Entrywise formula for `swapMat`. -/
@[simp]
theorem swapMat_apply (p q : Fin n × Fin n) :
    swapMat n C p q = if p.swap = q then 1 else 0 :=
  rfl

/-- `swapMat` is an involution: $S^2 = 1$. -/
@[simp]
theorem swapMat_mul_self : swapMat n C * swapMat n C = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single p.swap]
  · simp [Matrix.one_apply]
  · intro r _ hr
    have hne : p.swap ≠ r := Ne.symm hr
    simp [hne]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

end SwapMatLemmas

/-- Bundled tensor-swap involution in $\mathrm{GL}(\mathrm{Fin}\,n \times \mathrm{Fin}\,n, C)$. -/
def swapGL (n : ℕ) (C : Type*) [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n × Fin n) C where
  val := swapMat n C
  inv := swapMat n C
  val_inv := swapMat_mul_self
  inv_val := swapMat_mul_self

section ContragredientAndAsai

variable {n : ℕ} {C : Type*} [CommRing C]

/-- `swapGL` squares to `1`. -/
@[simp]
theorem swapGL_mul_self : swapGL n C * swapGL n C = 1 :=
  Units.ext swapMat_mul_self

/-- Conjugating a Kronecker product $A \otimes_k B$ by `swapMat` swaps the two tensor factors. -/
theorem swapMat_mul_kronecker_mul_swapMat (A B : Matrix (Fin n) (Fin n) C) :
    swapMat n C * (A ⊗ₖ B) * swapMat n C = B ⊗ₖ A := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (l, k)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (j, i)]
    · simp [mul_comm]
    · intro r _ hr
      have hne : (j, i) ≠ r := Ne.symm hr
      simp [hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · intro r _ hr
    have hne : r.swap ≠ (k, l) := by
      intro heq
      apply hr
      calc
        r = r.swap.swap := (Prod.swap_swap r).symm
        _ = (l, k) := congrArg Prod.swap heq
    simp [hne]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- Group-level commutation `S * (g₁ ⊗ g₂) = (g₂ ⊗ g₁) * S` in `GL (Fin n × Fin n) C`. -/
theorem swapGL_mul_kronecker (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    swapGL n C * g₁.kronecker g₂ = g₂.kronecker g₁ * swapGL n C := by
  apply Units.ext
  simpa [swapGL, Matrix.GeneralLinearGroup.kronecker, Matrix.mul_assoc] using
    congrArg (· * swapMat n C) (swapMat_mul_kronecker_mul_swapMat g₁.val g₂.val)

/-- Even twisted tensor (Asai) operator $\mathrm{Asai}^+(g_1, g_2) = (g_1 \otimes g_2) S$. -/
def asaiPlus (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup (Fin n × Fin n) C :=
  g₁.kronecker g₂ * swapGL n C

/-- Odd twisted tensor (Asai) operator $\mathrm{Asai}^-(g_1, g_2) = -(g_1 \otimes g_2) S$. -/
def asaiMinus (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup (Fin n × Fin n) C :=
  Matrix.GeneralLinearGroup.scalar (Fin n × Fin n) (-1) * asaiPlus g₁ g₂

/-- Underlying matrix of `asaiPlus g₁ g₂`. -/
@[simp]
theorem val_asaiPlus (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (asaiPlus g₁ g₂).val = (g₁.val ⊗ₖ g₂.val) * swapMat n C :=
  rfl

/-- Underlying matrix of `asaiMinus g₁ g₂` is `-(asaiPlus g₁ g₂).val`. -/
@[simp]
theorem val_asaiMinus (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (asaiMinus g₁ g₂).val = -(asaiPlus g₁ g₂).val := by
  ext p q
  simp [asaiMinus]

/-- The odd Asai reverse characteristic polynomial is obtained from the even one by `X ↦ -X`. -/
theorem revCharPoly_asaiMinus_eq_comp_neg (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    revCharPoly (asaiMinus g₁ g₂).val =
      (revCharPoly (asaiPlus g₁ g₂).val).comp (-Polynomial.X) := by
  rw [val_asaiMinus, revCharPoly_neg]

/-- Squaring `asaiPlus g₁ g₂` yields $(g_1 g_2) \otimes (g_2 g_1)$. -/
theorem asaiPlus_mul_self (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiPlus g₁ g₂ * asaiPlus g₁ g₂ = (g₁ * g₂).kronecker (g₂ * g₁) := by
  calc
    asaiPlus g₁ g₂ * asaiPlus g₁ g₂
      = g₁.kronecker g₂ * (swapGL n C * g₁.kronecker g₂) * swapGL n C := by
          simp [asaiPlus, mul_assoc]
    _ = g₁.kronecker g₂ * g₂.kronecker g₁ * (swapGL n C * swapGL n C) := by
          rw [swapGL_mul_kronecker]
          simp [mul_assoc]
    _ = (g₁ * g₂).kronecker (g₂ * g₁) := by
          rw [swapGL_mul_self, mul_one]
          apply Units.ext
          simp [Matrix.GeneralLinearGroup.kronecker, Matrix.mul_kronecker_mul]

/-- Squaring `asaiMinus g₁ g₂` also yields $(g_1 g_2) \otimes (g_2 g_1)$. -/
theorem asaiMinus_mul_self (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiMinus g₁ g₂ * asaiMinus g₁ g₂ = (g₁ * g₂).kronecker (g₂ * g₁) := by
  apply Units.ext
  rw [Units.val_mul, val_asaiMinus, neg_mul_neg, ← Units.val_mul, asaiPlus_mul_self]

/-- Universal pre-conjugate-self-dual polynomial factorization:
$\det(1 - X\,\mathrm{Asai}^+(g_1,g_2))\,\det(1 - X\,\mathrm{Asai}^-(g_1,g_2))
= \det(1 - X\,((g_1 g_2) \otimes (g_2 g_1)))(X^2)$. -/
theorem revCharPoly_asaiPlus_mul_asaiMinus (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    revCharPoly (asaiPlus g₁ g₂).val * revCharPoly (asaiMinus g₁ g₂).val =
      (revCharPoly (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val (g₂ * g₁).val)).comp
        (Polynomial.X ^ 2) := by
  rw [val_asaiMinus, revCharPoly_mul_revCharPoly_neg]
  have hsq : (asaiPlus g₁ g₂).val * (asaiPlus g₁ g₂).val =
      Matrix.kroneckerMap (· * ·) (g₁ * g₂).val (g₂ * g₁).val := by
    simpa [Matrix.GeneralLinearGroup.kronecker] using
      congrArg Units.val (asaiPlus_mul_self g₁ g₂)
  rw [hsq]

/-- Concrete **conjugate-self-duality** of a twisted parameter pair `(g₁, g₂)` in
$\mathrm{GL}_n(C)$: `g₂ * g₁` is $\mathrm{GL}_n(C)$-conjugate to `contragredientGL (g₁ * g₂)`. -/
def IsConjugateSelfDualPair (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin n) C,
    P * (g₂ * g₁) * P⁻¹ = contragredientGL (g₁ * g₂)

/-- Equivalent formulation: `IsConjugateSelfDualPair g₁ g₂` holds iff `g₁ * g₂` is
$\mathrm{GL}_n(C)$-conjugate to `contragredientGL (g₁ * g₂)`. -/
theorem isConjugateSelfDualPair_iff_frobenius_selfContragredient
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    IsConjugateSelfDualPair g₁ g₂ ↔
      ∃ Q : Matrix.GeneralLinearGroup (Fin n) C,
        Q * (g₁ * g₂) * Q⁻¹ = contragredientGL (g₁ * g₂) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P * g₂, ?_⟩
    calc
      (P * g₂) * (g₁ * g₂) * (P * g₂)⁻¹
        = P * (g₂ * g₁) * (g₂ * g₂⁻¹) * P⁻¹ := by simp [mul_assoc]
      _ = contragredientGL (g₁ * g₂) := by rw [mul_inv_cancel, mul_one, hP]
  · rintro ⟨Q, hQ⟩
    refine ⟨Q * g₂⁻¹, ?_⟩
    calc
      (Q * g₂⁻¹) * (g₂ * g₁) * (Q * g₂⁻¹)⁻¹
        = Q * (g₂⁻¹ * g₂) * (g₁ * g₂) * Q⁻¹ := by simp [mul_assoc]
      _ = contragredientGL (g₁ * g₂) := by rw [inv_mul_cancel, mul_one, hQ]

/-- Multiset self-reciprocity of an eigenvalue tuple `μ : Fin n → Cˣ`. -/
def IsSelfReciprocal (μ : Fin n → Cˣ) : Prop :=
  Finset.univ.val.map μ = Finset.univ.val.map (fun i ↦ (μ i)⁻¹)

/-- Helper: two tuples on `Fin n` have permutation-equivalent `List.ofFn` lists iff they differ by
a permutation `σ : Equiv.Perm (Fin n)`. -/
private theorem list_ofFn_perm_iff_exists_perm {α : Type*} :
    ∀ {n : ℕ} (f g : Fin n → α),
      List.Perm (List.ofFn f) (List.ofFn g) ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = g i
  | 0, _, _ => ⟨fun _ ↦ ⟨1, fun i ↦ Fin.elim0 i⟩, fun _ ↦ by simp⟩
  | n + 1, f, g => by
      constructor
      · intro hperm
        obtain ⟨k, hk⟩ := List.mem_ofFn.mp (hperm.symm.subset (List.mem_ofFn.mpr ⟨0, rfl⟩))
        classical
        let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
        let f' : Fin (n + 1) → α := f ∘ τ
        have hf'0 : f' 0 = g 0 := by simp [f', τ, hk]
        have hperm' : List.Perm (List.ofFn f') (List.ofFn g) :=
          (Equiv.Perm.ofFn_comp_perm τ f).trans hperm
        rw [List.ofFn_succ, List.ofFn_succ, hf'0] at hperm'
        obtain ⟨σ₀, hσ₀⟩ := (list_ofFn_perm_iff_exists_perm _ _).mp (List.Perm.cons_inv hperm')
        let liftPerm : Equiv.Perm (Fin (n + 1)) :=
          { toFun := Fin.cases 0 (fun j ↦ (σ₀ j).succ)
            invFun := Fin.cases 0 (fun j ↦ (σ₀.symm j).succ)
            left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
            right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
        refine ⟨τ * liftPerm, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
        · simpa [f', liftPerm] using hf'0
        · simpa [f', liftPerm] using hσ₀ j
      · rintro ⟨σ, hσ⟩
        rw [← funext hσ]
        exact (Equiv.Perm.ofFn_comp_perm σ f).symm

/-- Multiset self-reciprocity of `μ : Fin n → Cˣ` is equivalent to existence of a coordinate
permutation `σ : Equiv.Perm (Fin n)` with `μ (σ i) = (μ i)⁻¹`. -/
theorem isSelfReciprocal_iff_exists_perm (μ : Fin n → Cˣ) :
    IsSelfReciprocal μ ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, μ (σ i) = (μ i)⁻¹ := by
  rw [IsSelfReciprocal, Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe]
  exact list_ofFn_perm_iff_exists_perm μ (fun i ↦ (μ i)⁻¹)

/-- Over any commutative ring, multiset self-reciprocity of `β * γ` implies
`IsConjugateSelfDualPair (diagGL β) (diagGL γ)` via a permutation matrix intertwiner. -/
theorem isConjugateSelfDualPair_diagGL_of_isSelfReciprocal (β γ : Fin n → Cˣ)
    (h : IsSelfReciprocal (β * γ)) :
    IsConjugateSelfDualPair (diagGL β) (diagGL γ) := by
  obtain ⟨σ, hσ⟩ := (isSelfReciprocal_iff_exists_perm (β * γ)).mp h
  refine ⟨permGL σ, ?_⟩
  rw [diagGL_mul, diagGL_mul, mul_comm γ β, permGL_mul_diagGL_mul_inv, contragredientGL_diagGL]
  exact congrArg diagGL (funext hσ)

/-- Root multiplicity of `(x⁻¹).val` in `∏ i ∈ s, (1 - C (d i) * X)` over an integral domain
counts occurrences of `x` in `s.val.map d`. -/
private theorem rootMultiplicity_inv_prod_one_sub_C_mul_X [IsDomain C] [DecidableEq C]
    (s : Finset (Fin n)) (d : Fin n → Cˣ) (x : Cˣ) :
    Polynomial.rootMultiplicity (x⁻¹).val
        (∏ i ∈ s, (1 - Polynomial.C (d i).val * Polynomial.X)) =
      Multiset.count x (s.val.map d) := by
  have hfac_ne : ∀ u : Cˣ, (1 - Polynomial.C u.val * Polynomial.X) ≠ 0 := by
    intro u h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp at hev
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      have hne1 := hfac_ne (d a)
      have hne2 : (∏ i ∈ s, (1 - Polynomial.C (d i).val * Polynomial.X)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac_ne (d i)
      have hlin : (1 - Polynomial.C (d a).val * Polynomial.X) =
          Polynomial.C (-(d a).val) * (Polynomial.X - Polynomial.C ((d a)⁻¹).val) := by
        have hmul : Polynomial.C (d a).val * Polynomial.C ((d a)⁻¹).val = 1 := by
          rw [← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1]
        rw [Polynomial.C_neg]
        linear_combination -hmul
      have hneg : -(d a).val ≠ 0 := neg_ne_zero.mpr (Units.ne_zero (d a))
      rw [Finset.prod_cons, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
        hlin, Polynomial.rootMultiplicity_C_mul hneg, Polynomial.rootMultiplicity_X_sub_C,
        ih, Finset.cons_val, Multiset.map_cons]
      by_cases hxa : x = d a
      · subst hxa
        simp [add_comm]
      · have hinv_ne : (x⁻¹).val ≠ ((d a)⁻¹).val := fun heq ↦
          hxa (inv_inj.mp (Units.ext heq))
        rw [ite_eq_right hinv_ne, Multiset.count_cons_of_ne hxa, zero_add]

/-- Over an integral domain `C`, `(diagGL β, diagGL γ)` is conjugate-self-dual if and only if its
Frobenius eigenvalue tuple `β * γ` is multiset self-reciprocal. -/
theorem isConjugateSelfDualPair_diagGL_iff_isSelfReciprocal [IsDomain C] (β γ : Fin n → Cˣ) :
    IsConjugateSelfDualPair (diagGL β) (diagGL γ) ↔ IsSelfReciprocal (β * γ) := by
  refine ⟨?_, isConjugateSelfDualPair_diagGL_of_isSelfReciprocal β γ⟩
  rintro ⟨P, hP⟩
  classical
  let μ : Fin n → Cˣ := β * γ
  rw [diagGL_mul, diagGL_mul, mul_comm γ β, contragredientGL_diagGL] at hP
  have hval : P.val * (Matrix.diagonal fun i ↦ (μ i).val) * (P⁻¹).val =
      Matrix.diagonal fun i ↦ ((μ i)⁻¹).val := by
    simpa [μ, val_diagGL] using congrArg Units.val hP
  have hrev := revCharPoly_conj_gl P (Matrix.diagonal fun i ↦ (μ i).val)
  rw [hval, revCharPoly_diagonal, revCharPoly_diagonal] at hrev
  rw [IsSelfReciprocal, Multiset.ext]
  intro x
  have hcount := congrArg (Polynomial.rootMultiplicity (x⁻¹).val) hrev
  have hlhs := rootMultiplicity_inv_prod_one_sub_C_mul_X Finset.univ (fun i ↦ (μ i)⁻¹) x
  have hrhs := rootMultiplicity_inv_prod_one_sub_C_mul_X Finset.univ μ x
  exact (hrhs.symm.trans hcount.symm).trans hlhs

/-- Explicit Kronecker conjugacy: whenever `P * (g₂ * g₁) * P⁻¹ = contragredientGL (g₁ * g₂)`,
the invertible Kronecker matrix `(1 : GL (Fin n) C).kronecker P` (underlying matrix
`Matrix.kroneckerMap (· * ·) 1 P.val`) conjugates `(g₁ * g₂) ⊗ (g₂ * g₁)` into
`(g₁ * g₂) ⊗ contragredientGL (g₁ * g₂)`. -/
theorem kronecker_conj_of_intertwiner (g₁ g₂ P : Matrix.GeneralLinearGroup (Fin n) C)
    (hP : P * (g₂ * g₁) * P⁻¹ = contragredientGL (g₁ * g₂)) :
    let KP : Matrix.GeneralLinearGroup (Fin n × Fin n) C :=
      (1 : Matrix.GeneralLinearGroup (Fin n) C).kronecker P
    KP.val = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) C) P.val ∧
      KP.val * Matrix.kroneckerMap (· * ·) (g₁ * g₂).val (g₂ * g₁).val * (KP⁻¹).val =
        Matrix.kroneckerMap (· * ·) (g₁ * g₂).val (contragredientGL (g₁ * g₂)).val := by
  refine ⟨rfl, ?_⟩
  have hPval : P.val * (g₂ * g₁).val * (P⁻¹).val = (contragredientGL (g₁ * g₂)).val := by
    simpa [Units.val_mul] using congrArg Units.val hP
  change ((1 : Matrix (Fin n) (Fin n) C) ⊗ₖ P.val) * ((g₁ * g₂).val ⊗ₖ (g₂ * g₁).val) *
      ((1 : Matrix (Fin n) (Fin n) C) ⊗ₖ (P⁻¹).val) =
    (g₁ * g₂).val ⊗ₖ (contragredientGL (g₁ * g₂)).val
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hPval]

/-- Identical reverse characteristic polynomial of `(g₁ * g₂) ⊗ (g₂ * g₁)` and
`(g₁ * g₂) ⊗ contragredientGL (g₁ * g₂)` for any conjugate-self-dual pair `(g₁, g₂)`. -/
theorem IsConjugateSelfDualPair.revCharPoly_kronecker_eq_contragredient
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C} (h : IsConjugateSelfDualPair g₁ g₂) :
    revCharPoly (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val (g₂ * g₁).val) =
      revCharPoly
        (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val (contragredientGL (g₁ * g₂)).val) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨_, hconj⟩ := kronecker_conj_of_intertwiner g₁ g₂ P hP
  rw [← hconj, revCharPoly_conj_gl]

/-- **Contragredient Rankin–Selberg-to-Asai Polynomial Theorem**: for any conjugate-self-dual
pair `(g₁, g₂)`, the Asai product equals the contragredient Rankin–Selberg polynomial at `X ^ 2`. -/
theorem IsConjugateSelfDualPair.asai_mul_eq_rankinSelberg
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C} (h : IsConjugateSelfDualPair g₁ g₂) :
    revCharPoly (asaiPlus g₁ g₂).val * revCharPoly (asaiMinus g₁ g₂).val =
      (revCharPoly
        (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val (contragredientGL (g₁ * g₂)).val)).comp
        (Polynomial.X ^ 2) := by
  rw [revCharPoly_asaiPlus_mul_asaiMinus, h.revCharPoly_kronecker_eq_contragredient]

end ContragredientAndAsai

/-! ### 3. Pinned Outer Involution $\theta_n$ and Canonical Base-Change $L$-Embedding -/

/-- The pinned alternating anti-diagonal matrix $\Phi_n \in \mathrm{Mat}_{n \times n}(C)$ with
$(\Phi_n)_{i, j} = (-1)^i$ if $i = \mathrm{rev}(j)$ and $0$ otherwise (Goldberg 1994, §2). -/
def pinnedPhiMat (n : ℕ) (C : Type*) [CommRing C] : Matrix (Fin n) (Fin n) C :=
  Matrix.of fun i j ↦ if i = Fin.rev j then (-1 : C) ^ (i : ℕ) else 0

section PinnedPhiLemmas

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Entrywise formula for `pinnedPhiMat`. -/
@[simp]
theorem pinnedPhiMat_apply (i j : Fin n) :
    pinnedPhiMat n C i j = if i = Fin.rev j then (-1 : C) ^ (i : ℕ) else 0 :=
  rfl

/-- Orthogonality identity $\Phi_n^{\mathsf{T}} \Phi_n = I_n$. -/
@[simp]
theorem pinnedPhiMat_transpose_mul_self :
    (pinnedPhiMat n C).transpose * pinnedPhiMat n C = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.transpose_apply, pinnedPhiMat_apply, ite_eq_left rfl, Matrix.one_apply_eq,
        ← mul_pow, neg_one_mul, neg_neg, one_pow]
    · have hrev : Fin.rev i ≠ Fin.rev j := Fin.rev_injective.ne hij
      rw [Matrix.transpose_apply, pinnedPhiMat_apply, pinnedPhiMat_apply,
        ite_eq_right hrev, mul_zero, Matrix.one_apply_ne hij]
  · intro k _ hk
    rw [Matrix.transpose_apply, pinnedPhiMat_apply, ite_eq_right hk, zero_mul]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- Orthogonality identity $\Phi_n \Phi_n^{\mathsf{T}} = I_n$. -/
@[simp]
theorem pinnedPhiMat_mul_transpose_self :
    pinnedPhiMat n C * (pinnedPhiMat n C).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.transpose_apply, pinnedPhiMat_apply, Fin.rev_rev, ite_eq_left rfl,
        Matrix.one_apply_eq, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    · rw [Matrix.transpose_apply, pinnedPhiMat_apply, pinnedPhiMat_apply, Fin.rev_rev,
        ite_eq_right (Ne.symm hij), mul_zero, Matrix.one_apply_ne hij]
  · intro k _ hk
    have hne : i ≠ Fin.rev k := fun heq ↦ hk (by rw [heq, Fin.rev_rev])
    rw [pinnedPhiMat_apply, ite_eq_right hne, zero_mul]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

end PinnedPhiLemmas

/-- The pinned matrix $\Phi_n$ as an element of $\mathrm{GL}_n(C)$. -/
def pinnedPhiGL (n : ℕ) (C : Type*) [CommRing C] : Matrix.GeneralLinearGroup (Fin n) C where
  val := pinnedPhiMat n C
  inv := (pinnedPhiMat n C).transpose
  val_inv := pinnedPhiMat_mul_transpose_self
  inv_val := pinnedPhiMat_transpose_mul_self

section ThetaLemmas

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Because $\Phi_n$ is orthogonal, `contragredientGL (pinnedPhiGL n C) = pinnedPhiGL n C`. -/
@[simp]
theorem contragredientGL_pinnedPhiGL :
    contragredientGL (pinnedPhiGL n C) = pinnedPhiGL n C := by
  apply Units.ext
  change (pinnedPhiMat n C).transpose.transpose = pinnedPhiMat n C
  exact Matrix.transpose_transpose (pinnedPhiMat n C)

/-- Scalar square property: $\Phi_n^2 = (-1)^{n - 1} I_n$. -/
theorem pinnedPhiMat_mul_self :
    pinnedPhiMat n C * pinnedPhiMat n C =
      ((-1 : C) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) C) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · by_cases hij : i = j
    · subst hij
      have hexp : (i : ℕ) + (Fin.rev i : ℕ) = n - 1 := by
        have hlt : (i : ℕ) < n := i.isLt
        rw [Fin.val_rev]
        omega
      rw [pinnedPhiMat_apply, pinnedPhiMat_apply, Fin.rev_rev, ite_eq_left rfl,
        ite_eq_left rfl, ← pow_add, hexp, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
    · have hrev : Fin.rev i ≠ Fin.rev j := Fin.rev_injective.ne hij
      rw [pinnedPhiMat_apply, pinnedPhiMat_apply, ite_eq_right hrev, mul_zero,
        Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
  · intro k _ hk
    have hne : i ≠ Fin.rev k := fun heq ↦ hk (by rw [heq, Fin.rev_rev])
    rw [pinnedPhiMat_apply, ite_eq_right hne, zero_mul]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

/-- $\Phi_n^2$ commutes with every `g : Matrix.GeneralLinearGroup (Fin n) C`. -/
theorem pinnedPhiGL_sq_comm (g : Matrix.GeneralLinearGroup (Fin n) C) :
    pinnedPhiGL n C * pinnedPhiGL n C * g = g * (pinnedPhiGL n C * pinnedPhiGL n C) := by
  apply Units.ext
  change pinnedPhiMat n C * pinnedPhiMat n C * g.val =
    g.val * (pinnedPhiMat n C * pinnedPhiMat n C)
  rw [pinnedPhiMat_mul_self, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

/-- The pinned unitary outer involution $\theta_n(g) = \Phi_n (g^{\mathsf{T}})^{-1} \Phi_n^{-1}$
on $\mathrm{GL}_n(C)$. -/
def thetaGL (g : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup (Fin n) C :=
  pinnedPhiGL n C * contragredientGL g * (pinnedPhiGL n C)⁻¹

/-- `thetaGL` preserves `1`. -/
@[simp]
theorem thetaGL_one : thetaGL (1 : Matrix.GeneralLinearGroup (Fin n) C) = 1 := by
  simp [thetaGL]

/-- `thetaGL` is a group homomorphism on $\mathrm{GL}_n(C)$. -/
@[simp]
theorem thetaGL_mul (g h : Matrix.GeneralLinearGroup (Fin n) C) :
    thetaGL (g * h) = thetaGL g * thetaGL h := by
  simp [thetaGL, mul_assoc]

/-- `thetaGL` commutes with group inversion. -/
@[simp]
theorem thetaGL_inv (g : Matrix.GeneralLinearGroup (Fin n) C) :
    thetaGL g⁻¹ = (thetaGL g)⁻¹ := by
  apply mul_left_cancel (a := thetaGL g)
  rw [← thetaGL_mul, mul_inv_cancel, thetaGL_one, mul_inv_cancel]

/-- `thetaGL` is a strict involution on $\mathrm{GL}_n(C)$. -/
@[simp]
theorem thetaGL_thetaGL (g : Matrix.GeneralLinearGroup (Fin n) C) :
    thetaGL (thetaGL g) = g := by
  dsimp only [thetaGL]
  rw [contragredientGL_mul, contragredientGL_mul, contragredientGL_inv,
    contragredientGL_pinnedPhiGL, contragredientGL_contragredientGL]
  calc
    pinnedPhiGL n C * (pinnedPhiGL n C * g * (pinnedPhiGL n C)⁻¹) * (pinnedPhiGL n C)⁻¹
      = (pinnedPhiGL n C * pinnedPhiGL n C * g) *
          ((pinnedPhiGL n C)⁻¹ * (pinnedPhiGL n C)⁻¹) := by simp [mul_assoc]
    _ = g * ((pinnedPhiGL n C * pinnedPhiGL n C) *
          (pinnedPhiGL n C * pinnedPhiGL n C)⁻¹) := by
          rw [pinnedPhiGL_sq_comm, _root_.mul_inv_rev, mul_assoc]
    _ = g := by rw [mul_inv_cancel, mul_one]

end ThetaLemmas

/-- Bundled outer involution $\theta_n$ as a group automorphism of $\mathrm{GL}_n(C)$. -/
def thetaGLMulEquiv (n : ℕ) (C : Type*) [CommRing C] :
    Matrix.GeneralLinearGroup (Fin n) C ≃* Matrix.GeneralLinearGroup (Fin n) C where
  toFun := thetaGL
  invFun := thetaGL
  left_inv := thetaGL_thetaGL
  right_inv := thetaGL_thetaGL
  map_mul' := thetaGL_mul

section ThetaDiag

variable {n : ℕ} {C : Type*} [CommRing C]

/-- Action of $\theta_n$ on diagonal matrices: signs cancel, reversing and inverting entries. -/
@[simp]
theorem thetaGL_diagGL (β : Fin n → Cˣ) :
    thetaGL (diagGL β) = diagGL (fun i ↦ (β (Fin.rev i))⁻¹) := by
  apply Units.ext
  ext i j
  have hval : (thetaGL (diagGL β)).val =
      pinnedPhiMat n C * (Matrix.diagonal fun k ↦ ((β k)⁻¹).val) *
        (pinnedPhiMat n C).transpose := by
    rw [thetaGL, contragredientGL_diagGL]
    rfl
  rw [hval, val_diagGL, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
    · by_cases hij : i = j
      · subst hij
        rw [Matrix.transpose_apply, pinnedPhiMat_apply, Fin.rev_rev, ite_eq_left rfl,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        calc
          (-1 : C) ^ (i : ℕ) * ((β (Fin.rev i))⁻¹).val * (-1 : C) ^ (i : ℕ)
            = ((-1 : C) ^ (i : ℕ) * (-1 : C) ^ (i : ℕ)) * ((β (Fin.rev i))⁻¹).val := by ring
          _ = ((β (Fin.rev i))⁻¹).val := by
              rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      · have hrev : Fin.rev i ≠ Fin.rev j := Fin.rev_injective.ne hij
        rw [Matrix.diagonal_apply_ne _ hrev, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_mul]
    · intro k _ hk
      have hne : i ≠ Fin.rev k := fun heq ↦ hk (by rw [heq, Fin.rev_rev])
      rw [pinnedPhiMat_apply, ite_eq_right hne, zero_mul]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · intro k _ hk
    have hne : j ≠ Fin.rev k := fun heq ↦ hk (by rw [heq, Fin.rev_rev])
    rw [Matrix.transpose_apply, pinnedPhiMat_apply, ite_eq_right hne, mul_zero]
  · intro habs
    exact False.elim (habs (Finset.mem_univ _))

private theorem zmod_two_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s
  decide

end ThetaDiag

/-- Concrete Langlands $L$-group ${}^L U_n(C) = \mathrm{GL}_n(C) \rtimes_{\theta_n}
\mathbb{Z}/2\mathbb{Z}$ of the quasi-split unitary group $U_n$. -/
@[ext]
structure UnitaryLGroup (n : ℕ) (C : Type*) [CommRing C] where
  /-- Neutral-component $\mathrm{GL}_n(C)$ coordinate. -/
  base : Matrix.GeneralLinearGroup (Fin n) C
  /-- Galois parity in $\mathrm{Gal}(E/F) \cong \mathbb{Z}/2\mathbb{Z}$. -/
  twist : ZMod 2

section UnitaryLGroupInstances

variable {n : ℕ} {C : Type*} [CommRing C]

instance : One (UnitaryLGroup n C) := ⟨⟨1, 0⟩⟩

instance : Mul (UnitaryLGroup n C) :=
  ⟨fun x y ↦ ⟨x.base * (if x.twist = 0 then y.base else thetaGL y.base), x.twist + y.twist⟩⟩

instance : Inv (UnitaryLGroup n C) :=
  ⟨fun x ↦ ⟨if x.twist = 0 then x.base⁻¹ else thetaGL x.base⁻¹, -x.twist⟩⟩

@[simp]
private theorem unitaryLGroup_one_base : (1 : UnitaryLGroup n C).base = 1 := rfl

@[simp]
private theorem unitaryLGroup_one_twist : (1 : UnitaryLGroup n C).twist = 0 := rfl

@[simp]
private theorem unitaryLGroup_mul_base (x y : UnitaryLGroup n C) :
    (x * y).base = x.base * (if x.twist = 0 then y.base else thetaGL y.base) := rfl

@[simp]
private theorem unitaryLGroup_mul_twist (x y : UnitaryLGroup n C) :
    (x * y).twist = x.twist + y.twist := rfl

@[simp]
private theorem unitaryLGroup_inv_base (x : UnitaryLGroup n C) :
    x⁻¹.base = if x.twist = 0 then x.base⁻¹ else thetaGL x.base⁻¹ := rfl

@[simp]
private theorem unitaryLGroup_inv_twist (x : UnitaryLGroup n C) :
    x⁻¹.twist = -x.twist := rfl

/-- Semidirect-product group structure on ${}^L U_n(C)$. -/
instance : Group (UnitaryLGroup n C) where
  mul_assoc x y z := by
    rcases x with ⟨g, s⟩
    rcases y with ⟨h, t⟩
    rcases z with ⟨k, u⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    ext1
    · simp only [unitaryLGroup_mul_base, unitaryLGroup_mul_twist]
      rcases zmod_two_cases s with rfl | rfl
      · rcases zmod_two_cases t with rfl | rfl
        · simp [mul_assoc]
        · simp [mul_assoc]
      · rcases zmod_two_cases t with rfl | rfl
        · simp [mul_assoc]
        · simp [h11, mul_assoc]
    · exact add_assoc s t u
  one_mul x := by
    ext1
    · simp
    · simp
  mul_one x := by
    ext1
    · simp only [unitaryLGroup_mul_base, unitaryLGroup_one_base]
      by_cases hs : x.twist = 0
      · simp [hs]
      · simp [hs]
    · simp
  inv_mul_cancel x := by
    rcases x with ⟨g, s⟩
    have hneg1 : -(1 : ZMod 2) = 1 := by decide
    ext1
    · simp only [unitaryLGroup_mul_base, unitaryLGroup_inv_base, unitaryLGroup_inv_twist,
        unitaryLGroup_one_base]
      rcases zmod_two_cases s with rfl | rfl
      · simp
      · simp [hneg1]
    · exact neg_add_cancel s

end UnitaryLGroupInstances

/-- Concrete Langlands $L$-group
${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C) = (\mathrm{GL}_n(C) \times \mathrm{GL}_n(C)) \rtimes
\mathbb{Z}/2\mathbb{Z}$. -/
@[ext]
structure ResGLnLGroup (n : ℕ) (C : Type*) [CommRing C] where
  /-- First $\mathrm{GL}_n(C)$ coordinate. -/
  left : Matrix.GeneralLinearGroup (Fin n) C
  /-- Second $\mathrm{GL}_n(C)$ coordinate. -/
  right : Matrix.GeneralLinearGroup (Fin n) C
  /-- Coordinate-swapping Galois parity in $\mathbb{Z}/2\mathbb{Z}$. -/
  twist : ZMod 2

section BaseChangeLGroup

variable {n : ℕ} {C : Type*} [CommRing C]

instance : One (ResGLnLGroup n C) := ⟨⟨1, 1, 0⟩⟩

instance : Mul (ResGLnLGroup n C) :=
  ⟨fun x y ↦
    ⟨x.left * (if x.twist = 0 then y.left else y.right),
     x.right * (if x.twist = 0 then y.right else y.left),
     x.twist + y.twist⟩⟩

instance : Inv (ResGLnLGroup n C) :=
  ⟨fun x ↦
    ⟨if x.twist = 0 then x.left⁻¹ else x.right⁻¹,
     if x.twist = 0 then x.right⁻¹ else x.left⁻¹,
     -x.twist⟩⟩

@[simp]
private theorem resGLnLGroup_one_left : (1 : ResGLnLGroup n C).left = 1 := rfl

@[simp]
private theorem resGLnLGroup_one_right : (1 : ResGLnLGroup n C).right = 1 := rfl

@[simp]
private theorem resGLnLGroup_one_twist : (1 : ResGLnLGroup n C).twist = 0 := rfl

@[simp]
private theorem resGLnLGroup_mul_left (x y : ResGLnLGroup n C) :
    (x * y).left = x.left * (if x.twist = 0 then y.left else y.right) := rfl

@[simp]
private theorem resGLnLGroup_mul_right (x y : ResGLnLGroup n C) :
    (x * y).right = x.right * (if x.twist = 0 then y.right else y.left) := rfl

@[simp]
private theorem resGLnLGroup_mul_twist (x y : ResGLnLGroup n C) :
    (x * y).twist = x.twist + y.twist := rfl

@[simp]
private theorem resGLnLGroup_inv_left (x : ResGLnLGroup n C) :
    x⁻¹.left = if x.twist = 0 then x.left⁻¹ else x.right⁻¹ := rfl

@[simp]
private theorem resGLnLGroup_inv_right (x : ResGLnLGroup n C) :
    x⁻¹.right = if x.twist = 0 then x.right⁻¹ else x.left⁻¹ := rfl

@[simp]
private theorem resGLnLGroup_inv_twist (x : ResGLnLGroup n C) :
    x⁻¹.twist = -x.twist := rfl

/-- Semidirect-product group structure on ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$. -/
instance : Group (ResGLnLGroup n C) where
  mul_assoc x y z := by
    rcases x with ⟨g₁, g₂, s⟩
    rcases y with ⟨h₁, h₂, t⟩
    rcases z with ⟨k₁, k₂, u⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    ext1
    · simp only [resGLnLGroup_mul_left, resGLnLGroup_mul_right, resGLnLGroup_mul_twist]
      rcases zmod_two_cases s with rfl | rfl
      · rcases zmod_two_cases t with rfl | rfl
        · simp [mul_assoc]
        · simp [mul_assoc]
      · rcases zmod_two_cases t with rfl | rfl
        · simp [mul_assoc]
        · simp [h11, mul_assoc]
    · simp only [resGLnLGroup_mul_left, resGLnLGroup_mul_right, resGLnLGroup_mul_twist]
      rcases zmod_two_cases s with rfl | rfl
      · rcases zmod_two_cases t with rfl | rfl
        · simp [mul_assoc]
        · simp [mul_assoc]
      · rcases zmod_two_cases t with rfl | rfl
        · simp [mul_assoc]
        · simp [h11, mul_assoc]
    · exact add_assoc s t u
  one_mul x := by
    ext1
    · simp
    · simp
    · simp
  mul_one x := by
    ext1
    · simp only [resGLnLGroup_mul_left, resGLnLGroup_one_left, resGLnLGroup_one_right]
      by_cases hs : x.twist = 0
      · simp [hs]
      · simp [hs]
    · simp only [resGLnLGroup_mul_right, resGLnLGroup_one_left, resGLnLGroup_one_right]
      by_cases hs : x.twist = 0
      · simp [hs]
      · simp [hs]
    · simp
  inv_mul_cancel x := by
    rcases x with ⟨g₁, g₂, s⟩
    have hneg1 : -(1 : ZMod 2) = 1 := by decide
    ext1
    · simp only [resGLnLGroup_mul_left, resGLnLGroup_inv_left, resGLnLGroup_inv_twist,
        resGLnLGroup_one_left]
      rcases zmod_two_cases s with rfl | rfl
      · simp
      · simp [hneg1]
    · simp only [resGLnLGroup_mul_right, resGLnLGroup_inv_right, resGLnLGroup_inv_twist,
        resGLnLGroup_one_right]
      rcases zmod_two_cases s with rfl | rfl
      · simp
      · simp [hneg1]
    · exact neg_add_cancel s

/-- Squaring a non-neutral Frobenius element `(g₁, g₂, 1)` in
${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$ yields `(g₁ * g₂, g₂ * g₁, 0)`. -/
@[simp]
theorem resGLnLGroup_frob_sq (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (⟨g₁, g₂, 1⟩ : ResGLnLGroup n C) * ⟨g₁, g₂, 1⟩ = ⟨g₁ * g₂, g₂ * g₁, 0⟩ := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext1
  · simp
  · simp
  · exact h11

/-- The canonical quadratic **base-change $L$-homomorphism**
$\iota_{\mathrm{BC}} : {}^L U_n(C) \to^* {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C)$ sending
$(g, s) \mapsto (g, \theta_n(g), s)$ (Goldberg 1994, §2). -/
def baseChangeLHom : UnitaryLGroup n C →* ResGLnLGroup n C where
  toFun x := ⟨x.base, thetaGL x.base, x.twist⟩
  map_one' := by
    ext1
    · rfl
    · exact thetaGL_one
    · rfl
  map_mul' x y := by
    rcases x with ⟨g, s⟩
    rcases y with ⟨h, t⟩
    ext1
    · rfl
    · simp only [unitaryLGroup_mul_base, resGLnLGroup_mul_right]
      rcases zmod_two_cases s with rfl | rfl
      · simp
      · simp
    · rfl

/-- `baseChangeLHom` is injective. -/
theorem baseChangeLHom_injective : Function.Injective (baseChangeLHom (n := n) (C := C)) := by
  rintro ⟨g, s⟩ ⟨h, t⟩ heq
  injection heq with hg _ hs
  exact UnitaryLGroup.ext hg hs

/-- Even Asai representation $r_{\mathrm{Asai}^+} : {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C) \to^*
\mathrm{GL}(\mathrm{Fin}\,n \times \mathrm{Fin}\,n, C)$. -/
def asaiPlusRep :
    ResGLnLGroup n C →* Matrix.GeneralLinearGroup (Fin n × Fin n) C where
  toFun x := if x.twist = 0 then x.left.kronecker x.right else asaiPlus x.left x.right
  map_one' := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.kronecker]
  map_mul' x y := by
    rcases x with ⟨g₁, g₂, s⟩
    rcases y with ⟨h₁, h₂, t⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hkron : ∀ a₁ a₂ b₁ b₂ : Matrix.GeneralLinearGroup (Fin n) C,
        (a₁ * b₁).kronecker (a₂ * b₂) = a₁.kronecker a₂ * b₁.kronecker b₂ := by
      intro a₁ a₂ b₁ b₂
      apply Units.ext
      simp [Matrix.GeneralLinearGroup.kronecker, Matrix.mul_kronecker_mul]
    simp only [resGLnLGroup_mul_left, resGLnLGroup_mul_right, resGLnLGroup_mul_twist]
    rcases zmod_two_cases s with rfl | rfl
    · rcases zmod_two_cases t with rfl | rfl
      · simp [hkron]
      · simp [asaiPlus, hkron, mul_assoc]
    · rcases zmod_two_cases t with rfl | rfl
      · simp only [one_ne_zero, ↓reduceIte, add_zero, asaiPlus]
        rw [hkron, mul_assoc, ← swapGL_mul_kronecker, mul_assoc]
      · simp only [one_ne_zero, ↓reduceIte, h11, asaiPlus]
        calc
          (g₁ * h₂).kronecker (g₂ * h₁)
            = g₁.kronecker g₂ * (h₂.kronecker h₁ * (swapGL n C * swapGL n C)) := by
                rw [swapGL_mul_self, mul_one, hkron]
          _ = (g₁.kronecker g₂ * swapGL n C) * (h₁.kronecker h₂ * swapGL n C) := by
                rw [← mul_assoc (h₂.kronecker h₁), ← swapGL_mul_kronecker]
                simp only [mul_assoc]

/-- Odd Asai representation $r_{\mathrm{Asai}^-} : {}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)(C) \to^*
\mathrm{GL}(\mathrm{Fin}\,n \times \mathrm{Fin}\,n, C)$. -/
def asaiMinusRep :
    ResGLnLGroup n C →* Matrix.GeneralLinearGroup (Fin n × Fin n) C where
  toFun x := if x.twist = 0 then x.left.kronecker x.right else asaiMinus x.left x.right
  map_one' := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.kronecker]
  map_mul' x y := by
    rcases x with ⟨g₁, g₂, s⟩
    rcases y with ⟨h₁, h₂, t⟩
    have hplus := (asaiPlusRep (n := n) (C := C)).map_mul ⟨g₁, g₂, s⟩ ⟨h₁, h₂, t⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    let negOne : Matrix.GeneralLinearGroup (Fin n × Fin n) C :=
      Matrix.GeneralLinearGroup.scalar (Fin n × Fin n) (-1)
    have hminus : ∀ a b : Matrix.GeneralLinearGroup (Fin n) C,
        asaiMinus a b = negOne * asaiPlus a b := fun _ _ ↦ rfl
    have hcomm : ∀ M : Matrix.GeneralLinearGroup (Fin n × Fin n) C,
        negOne * M = M * negOne :=
      Matrix.GeneralLinearGroup.scalar_commute (-1)
    have hneg_sq : negOne * negOne = 1 := by
      rw [← map_mul]
      have h1 : (-1 : Cˣ) * (-1 : Cˣ) = 1 := Units.ext (by norm_num)
      rw [h1, map_one]
    dsimp only [asaiPlusRep, MonoidHom.coe_mk, OneHom.coe_mk] at hplus
    simp only [resGLnLGroup_mul_left, resGLnLGroup_mul_right, resGLnLGroup_mul_twist] at hplus ⊢
    rcases zmod_two_cases s with rfl | rfl
    · rcases zmod_two_cases t with rfl | rfl
      · simpa using hplus
      · simp only [↓reduceIte, zero_add, one_ne_zero] at hplus ⊢
        rw [hminus, hminus, hplus, ← mul_assoc, hcomm (g₁.kronecker g₂), mul_assoc]
    · rcases zmod_two_cases t with rfl | rfl
      · simp only [one_ne_zero, ↓reduceIte, add_zero] at hplus ⊢
        rw [hminus, hminus, hplus, mul_assoc]
      · simp only [one_ne_zero, ↓reduceIte, h11] at hplus ⊢
        rw [hplus, hminus, hminus]
        calc
          asaiPlus g₁ g₂ * asaiPlus h₁ h₂
            = asaiPlus g₁ g₂ * ((negOne * negOne) * asaiPlus h₁ h₂) := by
                rw [hneg_sq, one_mul]
          _ = (asaiPlus g₁ g₂ * negOne) * (negOne * asaiPlus h₁ h₂) := by
                simp only [mul_assoc]
          _ = (negOne * asaiPlus g₁ g₂) * (negOne * asaiPlus h₁ h₂) := by
                rw [hcomm (asaiPlus g₁ g₂)]

/-- Evaluating `asaiPlusRep ∘ baseChangeLHom` at `(g, 1)` recovers `asaiPlus g (thetaGL g)`. -/
@[simp]
theorem asaiPlusRep_baseChangeLHom_frob (g : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiPlusRep (baseChangeLHom ⟨g, 1⟩) = asaiPlus g (thetaGL g) := by
  simp [asaiPlusRep, baseChangeLHom]

/-- Evaluating `asaiMinusRep ∘ baseChangeLHom` at `(g, 1)` recovers `asaiMinus g (thetaGL g)`. -/
@[simp]
theorem asaiMinusRep_baseChangeLHom_frob (g : Matrix.GeneralLinearGroup (Fin n) C) :
    asaiMinusRep (baseChangeLHom ⟨g, 1⟩) = asaiMinus g (thetaGL g) := by
  simp [asaiMinusRep, baseChangeLHom]

/-- **Universal Base-Change Intertwiner**: for EVERY `g : Matrix.GeneralLinearGroup (Fin n) C`,
`P = (pinnedPhiGL n C)⁻¹` conjugates `thetaGL g * g` into `contragredientGL (g * thetaGL g)`. -/
theorem pinnedPhiGL_inv_intertwines_thetaGL (g : Matrix.GeneralLinearGroup (Fin n) C) :
    (pinnedPhiGL n C)⁻¹ * (thetaGL g * g) * ((pinnedPhiGL n C)⁻¹)⁻¹ =
      contragredientGL (g * thetaGL g) := by
  have hprod : thetaGL g * g = thetaGL (g * thetaGL g) := by
    rw [thetaGL_mul, thetaGL_thetaGL]
  rw [hprod]
  dsimp only [thetaGL]
  simp [mul_assoc]

/-- **Universal Conjugate-Self-Duality of Unitary Base Change**: for every $g \in \mathrm{GL}_n(C)$,
`(g, thetaGL g)` satisfies `IsConjugateSelfDualPair g (thetaGL g)`. -/
theorem isConjugateSelfDualPair_thetaGL (g : Matrix.GeneralLinearGroup (Fin n) C) :
    IsConjugateSelfDualPair g (thetaGL g) :=
  ⟨(pinnedPhiGL n C)⁻¹, pinnedPhiGL_inv_intertwines_thetaGL g⟩

/-- **Universal Base-Change Rankin–Selberg-to-Asai Polynomial Theorem**: for every
$g \in \mathrm{GL}_n(C)$, the Asai product on `(g, thetaGL g)` equals the contragredient
Rankin–Selberg reverse characteristic polynomial of `g * thetaGL g` composed with `X ^ 2`. -/
theorem asai_mul_thetaGL_eq_rankinSelberg_comp_sq (g : Matrix.GeneralLinearGroup (Fin n) C) :
    revCharPoly (asaiPlus g (thetaGL g)).val * revCharPoly (asaiMinus g (thetaGL g)).val =
      (revCharPoly (Matrix.kroneckerMap (· * ·) (g * thetaGL g).val
        (contragredientGL (g * thetaGL g)).val)).comp (Polynomial.X ^ 2) :=
  (isConjugateSelfDualPair_thetaGL g).asai_mul_eq_rankinSelberg

/-- Explicit `Matrix.det` form of `asai_mul_thetaGL_eq_rankinSelberg_comp_sq`. -/
theorem det_asai_mul_thetaGL_eq_det_rankinSelberg_comp_sq
    (g : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.det ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) C[X]) -
        (Polynomial.X : C[X]) • (asaiPlus g (thetaGL g)).val.map Polynomial.C) *
      Matrix.det ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) C[X]) -
        (Polynomial.X : C[X]) • (asaiMinus g (thetaGL g)).val.map Polynomial.C) =
    (Matrix.det ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) C[X]) -
      (Polynomial.X : C[X]) • (Matrix.kroneckerMap (· * ·) (g * thetaGL g).val
        (contragredientGL (g * thetaGL g)).val).map Polynomial.C)).comp
      (Polynomial.X ^ 2) :=
  asai_mul_thetaGL_eq_rankinSelberg_comp_sq g

end BaseChangeLGroup

/-! ### 4. Necessity of Conjugate-Self-Duality and Sharpness Counterexample -/

section SharpnessCounterexample

/-- Closed-form `asaiPlus` reverse characteristic polynomial for $1 \times 1$ diagonal pairs. -/
theorem revCharPoly_asaiPlus_fin_one {C : Type*} [CommRing C] (u v : Cˣ) :
    revCharPoly (asaiPlus (diagGL (fun _ : Fin 1 ↦ u)) (diagGL (fun _ : Fin 1 ↦ v))).val =
      1 - Polynomial.C (u * v).val * Polynomial.X := by
  rw [revCharPoly_def]
  have hmat : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) C[X]) -
      (Polynomial.X : C[X]) • (asaiPlus (diagGL (fun _ : Fin 1 ↦ u))
        (diagGL (fun _ : Fin 1 ↦ v))).val.map Polynomial.C =
      Matrix.diagonal (fun _ : Fin 1 × Fin 1 ↦
        1 - Polynomial.C (u * v).val * Polynomial.X) := by
    refine Matrix.ext fun p q ↦ ?_
    have hp0 : p = (0, 0) := Subsingleton.elim p (0, 0)
    have hq0 : q = (0, 0) := Subsingleton.elim q (0, 0)
    subst hp0
    subst hq0
    have hent : (asaiPlus (diagGL (fun _ : Fin 1 ↦ u))
        (diagGL (fun _ : Fin 1 ↦ v))).val (0, 0) (0, 0) = (u * v).val := by
      rw [val_asaiPlus, Matrix.mul_apply, Finset.sum_eq_single (0, 0)]
      · simp [Units.val_mul]
      · intro r _ hne
        exact False.elim (hne (Subsingleton.elim r (0, 0)))
      · intro habs
        exact False.elim (habs (Finset.mem_univ _))
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      Matrix.diagonal_apply_eq, hent, smul_eq_mul]
    ring
  rw [hmat, Matrix.det_diagonal]
  have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by
    ext ⟨a, b⟩
    fin_cases a
    fin_cases b
    simp
  simp [huniv]

/-- Closed-form `asaiMinus` reverse characteristic polynomial for $1 \times 1$ diagonal pairs. -/
theorem revCharPoly_asaiMinus_fin_one {C : Type*} [CommRing C] (u v : Cˣ) :
    revCharPoly (asaiMinus (diagGL (fun _ : Fin 1 ↦ u)) (diagGL (fun _ : Fin 1 ↦ v))).val =
      1 + Polynomial.C (u * v).val * Polynomial.X := by
  rw [revCharPoly_asaiMinus_eq_comp_neg, revCharPoly_asaiPlus_fin_one]
  simp [sub_neg_eq_add]

/-- Every $1 \times 1$ invertible matrix `A` has contragredient Rankin–Selberg reverse
characteristic polynomial `1 - X`. -/
theorem revCharPoly_rankinSelberg_fin_one {C : Type*} [CommRing C]
    (A : Matrix.GeneralLinearGroup (Fin 1) C) :
    revCharPoly (Matrix.kroneckerMap (· * ·) A.val (contragredientGL A).val) =
      1 - Polynomial.X := by
  have hmat : Matrix.kroneckerMap (· * ·) A.val (contragredientGL A).val =
      Matrix.diagonal (fun _ : Fin 1 × Fin 1 ↦ (1 : C)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a
    fin_cases b
    fin_cases c
    fin_cases d
    have hmul00 : A.val 0 0 * (A⁻¹).val 0 0 = 1 := by
      have h1 := congrFun (congrFun (Units.mul_inv A) 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using h1
    simpa [val_contragredientGL] using hmul00
  rw [hmat, revCharPoly_diagonal]
  have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by
    ext ⟨a, b⟩
    fin_cases a
    fin_cases b
    simp
  simp [huniv]

/-- **Rank-$1$ Necessity of Conjugate-Self-Duality**: over any commutative ring `C`, for a
$1 \times 1$ twisted pair `g₁ = diagGL (fun _ ↦ u)`, `g₂ = diagGL (fun _ ↦ v)`, the Asai product
equals the contragredient Rankin–Selberg polynomial at `X ^ 2` **if and only if**
`IsConjugateSelfDualPair g₁ g₂`. -/
theorem rankOne_asai_eq_rankinSelberg_iff_conjugateSelfDual {C : Type*} [CommRing C]
    (u v : Cˣ) :
    let g₁ := diagGL (fun _ : Fin 1 ↦ u)
    let g₂ := diagGL (fun _ : Fin 1 ↦ v)
    revCharPoly (asaiPlus g₁ g₂).val * revCharPoly (asaiMinus g₁ g₂).val =
      (revCharPoly (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val
        (contragredientGL (g₁ * g₂)).val)).comp (Polynomial.X ^ 2) ↔
      IsConjugateSelfDualPair g₁ g₂ := by
  intro g₁ g₂
  refine ⟨?_, fun h ↦ h.asai_mul_eq_rankinSelberg⟩
  intro hpoly
  have hp := revCharPoly_asaiPlus_fin_one u v
  have hm := revCharPoly_asaiMinus_fin_one u v
  have hrs := revCharPoly_rankinSelberg_fin_one (g₁ * g₂)
  change revCharPoly (asaiPlus (diagGL (fun _ : Fin 1 ↦ u))
      (diagGL (fun _ : Fin 1 ↦ v))).val *
    revCharPoly (asaiMinus (diagGL (fun _ : Fin 1 ↦ u))
      (diagGL (fun _ : Fin 1 ↦ v))).val = _ at hpoly
  rw [hp, hm, hrs] at hpoly
  have hlhs : (1 - Polynomial.C (u * v).val * Polynomial.X) *
      (1 + Polynomial.C (u * v).val * Polynomial.X) =
      1 - Polynomial.C ((u * v).val ^ 2) * Polynomial.X ^ 2 := by
    rw [Polynomial.C_pow]
    ring
  have hrhs : (1 - (Polynomial.X : C[X])).comp (Polynomial.X ^ 2) = 1 - Polynomial.X ^ 2 := by
    simp
  rw [hlhs, hrhs] at hpoly
  have hcoeff := congrArg (fun p : C[X] ↦ p.coeff 2) hpoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, ↓reduceIte, mul_one, OfNat.ofNat_ne_zero] at hcoeff
  have hval_sq : (u * v).val ^ 2 = 1 := by linear_combination -hcoeff
  have hsq : (u * v) * (u * v) = 1 := Units.ext (by simpa [sq] using hval_sq)
  have hinv : (u * v)⁻¹ = u * v := (mul_eq_one_iff_eq_inv.mp hsq).symm
  refine ⟨1, ?_⟩
  simp only [one_mul, inv_one, mul_one, g₁, g₂, diagGL_mul, contragredientGL_diagGL]
  congr 1
  funext _
  exact (mul_comm v u).trans hinv.symm

/-- Unit `2 ∈ ℚˣ` used in concrete sharpness and Satake witnesses. -/
def ratUnitTwo : ℚˣ := Units.mk0 2 (by norm_num)

/-- Non-conjugate-self-duality of `(diag(2), 1)` in `GL_1(ℚ)` (`μ = 2 ≠ 2⁻¹`). -/
theorem not_isConjugateSelfDualPair_rat_counterexample :
    ¬ IsConjugateSelfDualPair
      (diagGL (fun _ : Fin 1 ↦ ratUnitTwo))
      (1 : Matrix.GeneralLinearGroup (Fin 1) ℚ) := by
  rw [← diagGL_one, isConjugateSelfDualPair_diagGL_iff_isSelfReciprocal,
    isSelfReciprocal_iff_exists_perm]
  rintro ⟨σ, hσ⟩
  have h0 := hσ 0
  have h00 : σ 0 = 0 := Subsingleton.elim _ _
  rw [h00] at h0
  have hval := congrArg Units.val h0
  simp [ratUnitTwo] at hval
  norm_num at hval

/-- **Sharpness Counterexample ($n = 1$ over $\mathbb{Q}$, $g_1 = \mathrm{diag}(2)$, $g_2 = 1$)**:
when `(g₁, g₂)` is NOT conjugate-self-dual ($\mu = 2 \neq \pm 1$), the Rankin–Selberg polynomial
at `X ^ 2` is `1 - X ^ 2` (vanishing at `X = 1`), whereas the Asai product is
`(1 - 2 X)(1 + 2 X) = 1 - 4 X ^ 2 ≠ 1 - X ^ 2` (evaluating to `-3 ≠ 0` at `X = 1`). -/
theorem nonConjugateSelfDual_rat_counterexample :
    let g₁ : Matrix.GeneralLinearGroup (Fin 1) ℚ := diagGL (fun _ ↦ ratUnitTwo)
    let g₂ : Matrix.GeneralLinearGroup (Fin 1) ℚ := 1
    let rsPoly := (revCharPoly (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val
      (contragredientGL (g₁ * g₂)).val)).comp (Polynomial.X ^ 2)
    let asaiProd := revCharPoly (asaiPlus g₁ g₂).val * revCharPoly (asaiMinus g₁ g₂).val
    rsPoly = 1 - Polynomial.X ^ 2 ∧
    rsPoly.eval 1 = 0 ∧
    revCharPoly (asaiPlus g₁ g₂).val = 1 - Polynomial.C (2 : ℚ) * Polynomial.X ∧
    revCharPoly (asaiMinus g₁ g₂).val = 1 + Polynomial.C (2 : ℚ) * Polynomial.X ∧
    asaiProd = 1 - Polynomial.C (4 : ℚ) * Polynomial.X ^ 2 ∧
    asaiProd.eval 1 = -3 ∧
    asaiProd ≠ rsPoly := by
  let g₁ : Matrix.GeneralLinearGroup (Fin 1) ℚ := diagGL (fun _ ↦ ratUnitTwo)
  let g₂ : Matrix.GeneralLinearGroup (Fin 1) ℚ := 1
  have hg₂ : g₂ = diagGL (fun _ : Fin 1 ↦ (1 : ℚˣ)) := diagGL_one.symm
  have hp : revCharPoly (asaiPlus g₁ g₂).val = 1 - Polynomial.C (2 : ℚ) * Polynomial.X := by
    rw [hg₂]
    simpa [g₁, ratUnitTwo] using
      revCharPoly_asaiPlus_fin_one ratUnitTwo (1 : ℚˣ)
  have hm : revCharPoly (asaiMinus g₁ g₂).val = 1 + Polynomial.C (2 : ℚ) * Polynomial.X := by
    rw [hg₂]
    simpa [g₁, ratUnitTwo] using
      revCharPoly_asaiMinus_fin_one ratUnitTwo (1 : ℚˣ)
  have hrs : (revCharPoly (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val
      (contragredientGL (g₁ * g₂)).val)).comp (Polynomial.X ^ 2) = 1 - Polynomial.X ^ 2 := by
    rw [revCharPoly_rankinSelberg_fin_one (g₁ * g₂)]
    simp
  have hprod : revCharPoly (asaiPlus g₁ g₂).val * revCharPoly (asaiMinus g₁ g₂).val =
      1 - Polynomial.C (4 : ℚ) * Polynomial.X ^ 2 := by
    rw [hp, hm]
    have h4 : (Polynomial.C (4 : ℚ) : ℚ[X]) = Polynomial.C 2 * Polynomial.C 2 := by
      rw [← Polynomial.C_mul]
      norm_num
    rw [h4]
    ring
  have hrs_eval : (1 - (Polynomial.X : ℚ[X]) ^ 2).eval 1 = 0 := by simp
  have hprod_eval : (1 - Polynomial.C (4 : ℚ) * Polynomial.X ^ 2).eval 1 = -3 := by
    simp
    norm_num
  have hne : revCharPoly (asaiPlus g₁ g₂).val * revCharPoly (asaiMinus g₁ g₂).val ≠
      (revCharPoly (Matrix.kroneckerMap (· * ·) (g₁ * g₂).val
        (contragredientGL (g₁ * g₂)).val)).comp (Polynomial.X ^ 2) := by
    intro heq
    have hev := congrArg (Polynomial.eval 1) heq
    rw [hprod, hrs, hprod_eval, hrs_eval] at hev
    norm_num at hev
  refine ⟨hrs, ?_, hp, hm, hprod, ?_, hne⟩
  · rw [hrs]
    exact hrs_eval
  · rw [hprod]
    exact hprod_eval

/-- Concrete positive ground witnesses over $\mathbb{Q}$ and $\mathbb{Z}$ for `IsSelfReciprocal`,
`IsConjugateSelfDualPair`, `UnitaryLGroup`, and `ResGLnLGroup` in rank $n = 2$. -/
theorem witness_conjugateSelfDual_ground_rat_int :
    let gQ := diagGL (![ratUnitTwo, 1] : Fin 2 → ℚˣ)
    let uQ : UnitaryLGroup 2 ℚ := ⟨gQ, 1⟩
    let uZ : UnitaryLGroup 2 ℤ := ⟨diagGL ![-1, 1], 1⟩
    IsSelfReciprocal (![ratUnitTwo, ratUnitTwo⁻¹] : Fin 2 → ℚˣ) ∧
      IsSelfReciprocal (![(-1 : ℤˣ), -1] : Fin 2 → ℤˣ) ∧
      IsConjugateSelfDualPair gQ (thetaGL gQ) ∧
      IsConjugateSelfDualPair (diagGL ![-1, (1 : ℤˣ)]) (thetaGL (diagGL ![-1, 1])) ∧
      (baseChangeLHom uQ * baseChangeLHom uQ).twist = 0 ∧
      (baseChangeLHom uZ).twist = 1 := by
  refine ⟨?_, ?_, isConjugateSelfDualPair_thetaGL _, isConjugateSelfDualPair_thetaGL _, rfl, rfl⟩
  · rw [isSelfReciprocal_iff_exists_perm]
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact inv_inv ratUnitTwo
  · rw [isSelfReciprocal_iff_exists_perm]
    refine ⟨1, fun i ↦ ?_⟩
    fin_cases i
    · decide
    · decide

end SharpnessCounterexample

end AsaiTensorFactorization.ConjugateSelfDual

end
