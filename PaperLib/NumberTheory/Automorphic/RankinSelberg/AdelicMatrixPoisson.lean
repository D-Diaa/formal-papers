/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicLinearScaling
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SphericalSatakeBounds


import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Adelic Matrix Fourier Inversion and Bimultiplicative Poisson Summation

Building on `PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicLinearScaling`, this
module constructs the matrix adelic Fourier transform
`AutomorphicForm.RankinSelberg.CuspidalStandardL.adelicMatFourier` on $M_n(\mathbb{A}_F) \simeq
\mathbb{A}_F^{n^2}$ and proves its involutive inversion law and the $(g_1, g_2)$-twisted $n \times
n$ matrix Poisson summation formula
`AutomorphicForm.RankinSelberg.CuspidalStandardL.adelic_mat_poisson_summation`
with respect to the self-dual trace pairing $\psi_F(-\mathrm{Tr}(X Y))$.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.matToVec`,
  `AutomorphicForm.RankinSelberg.CuspidalStandardL.vecToMat`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.adelicMatFourier`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.adelicMatFourier_adelicMatFourier`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.summable_norm_adelicMatSchwartz_bimul`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.adelic_mat_poisson_summation`

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter IsDedekindDomain Matrix MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global Set TauCeti TauCeti.GlobalNumberFields Topology
open scoped BigOperators ENNReal MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped NumberField.AdelicTheta.Global Pointwise Real SchwartzMap nonZeroDivisors

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

section LinearAndMatrixPoisson

variable {F : Type*} [Field F] [NumberField F]

/-- Flattening equivalence $M_n(R) \to R^{n^2}$ via `finProdFinEquiv`. -/
def matToVec {n : ℕ} {R : Type*} (X : Matrix (Fin n) (Fin n) R) : Fin (n * n) → R :=
  fun p ↦ X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Unflattening equivalence $R^{n^2} \to M_n(R)$ via `finProdFinEquiv`. -/
def vecToMat {n : ℕ} {R : Type*} (v : Fin (n * n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Coordinate evaluation of `matToVec`. -/
theorem matToVec_apply {n : ℕ} {R : Type*} (X : Matrix (Fin n) (Fin n) R)
    (p : Fin (n * n)) :
    matToVec X p = X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by rfl

/-- Coordinate evaluation of `vecToMat`. -/
theorem vecToMat_apply {n : ℕ} {R : Type*} (v : Fin (n * n) → R) (i j : Fin n) :
    vecToMat v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- `matToVec` sends the zero matrix to the zero vector. -/
theorem matToVec_zero {n : ℕ} {R : Type*} [Zero R] :
    matToVec (0 : Matrix (Fin n) (Fin n) R) = 0 := funext fun _ ↦ by rfl

@[simp]
theorem vecToMat_matToVec {n : ℕ} {R : Type*} (X : Matrix (Fin n) (Fin n) R) :
    vecToMat (matToVec X) = X := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [vecToMat, matToVec, Matrix.of_apply]
  rw [finProdFinEquiv.symm_apply_apply]

@[simp]
theorem matToVec_vecToMat {n : ℕ} {R : Type*} (v : Fin (n * n) → R) :
    matToVec (vecToMat v) = v := by
  funext p
  dsimp only [vecToMat, matToVec, Matrix.of_apply]
  rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

private lemma transposePerm_involutive {n : ℕ} (p : Fin (n * n)) :
    (finProdFinEquiv.symm.trans
      ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv))
      ((finProdFinEquiv.symm.trans
        ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)) p) = p := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]

/-- Permutation matrix in `GL_{n^2}(R)` implementing matrix transposition on flattened vectors. -/
def transposePermGL (R : Type*) [CommRing R] (n : ℕ) : GL (Fin (n * n)) R :=
  let σ : Equiv.Perm (Fin (n * n)) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
  let P : Matrix (Fin (n * n)) (Fin (n * n)) R :=
    Matrix.of fun p q ↦ if σ q = p then 1 else 0
  have hPP : P * P = 1 := by
    refine Matrix.ext fun p q ↦ ?_
    change (∑ k : Fin (n * n), (if σ k = p then (1 : R) else 0) *
      (if σ q = k then 1 else 0)) = (1 : Matrix (Fin (n * n)) (Fin (n * n)) R) p q
    rw [Finset.sum_eq_single (σ q)]
    · rw [ite_eq_left rfl, mul_one, transposePerm_involutive q]
      by_cases hpq : q = p
      · subst hpq
        simp
      · simp [hpq, Ne.symm hpq]
    · intro k _ hk
      rw [ite_eq_right (Ne.symm hk), mul_zero]
    · intro habs
      exact (habs (Finset.mem_univ _)).elim
  { val := P
    inv := P
    val_inv := hPP
    inv_val := hPP }

lemma vecMul_transposePermGL {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin (n * n) → R) :
    v ᵥ* (transposePermGL R n).val = matToVec (vecToMat v).transpose := by
  let σ : Equiv.Perm (Fin (n * n)) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
  funext q
  change (∑ p : Fin (n * n), v p * (if σ q = p then (1 : R) else 0)) = _
  rw [Finset.sum_eq_single (σ q)]
  · rw [ite_eq_left rfl, mul_one]
    dsimp only [σ, Equiv.trans_apply, matToVec, vecToMat, Matrix.transpose_apply, Matrix.of_apply,
      Equiv.prodComm_apply, Prod.swap]
  · intro p _ hp
    rw [ite_eq_right (Ne.symm hp), mul_zero]
  · intro habs
    exact (habs (Finset.mem_univ _)).elim

/-- Matrix adelic Fourier transform on `AdelicVecSchwartz F (n * n)` with respect to the self-dual
trace pairing $\psi_F(-\mathrm{Tr}(X Y))$. -/
def adelicMatFourier {n : ℕ} (Φ : AdelicVecSchwartz F (n * n)) : AdelicVecSchwartz F (n * n) :=
  (adelicVecFourier Φ).mulVecAction (transposePermGL (AdeleRing (𝓞 F) F) n)

/-- Integral formula for `adelicMatFourier Φ` at `matToVec Y`. -/
theorem adelicMatFourier_apply {n : ℕ} (Φ : AdelicVecSchwartz F (n * n))
    (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicMatFourier Φ (matToVec Y) =
      ∫ x : Fin (n * n) → AdeleRing (𝓞 F) F,
        adelicChar F (-Matrix.trace (vecToMat x * Y)) * Φ x ∂(adelicVecHaar F (n * n)) := by
  rw [adelicMatFourier, AdelicVecSchwartz.mulVecAction_apply, vecMul_transposePermGL,
    vecToMat_matToVec, adelicVecFourier_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine congrArg (· * Φ x) (congrArg (adelicChar F) (congrArg Neg.neg ?_))
  have hsum : (∑ p : Fin (n * n), x p * matToVec Y.transpose p) =
      ∑ ij : Fin n × Fin n, x (finProdFinEquiv ij) * Y ij.2 ij.1 := by
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    dsimp only [matToVec, Matrix.transpose_apply]
    rw [finProdFinEquiv.symm_apply_apply]
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∑ j : Fin n, x (finProdFinEquiv (i, j)) * Y j i) = (vecToMat x * Y) i i
  rw [Matrix.mul_apply]
  rfl

private lemma glAdelicNorm_transposePermGL (n : ℕ) :
    glAdelicNorm F (n * n) (transposePermGL (AdeleRing (𝓞 F) F) n) = 1 := by
  have hrat : transposePermGL (AdeleRing (𝓞 F) F) n =
      rationalGLHom (𝓞 F) F (n * n) (transposePermGL F n) := by
    apply Units.ext
    refine Matrix.ext fun p q ↦ ?_
    change (if _ then (1 : AdeleRing (𝓞 F) F) else 0) =
      algebraMap F (AdeleRing (𝓞 F) F) (if _ then 1 else 0)
    by_cases h : (finProdFinEquiv.symm.trans
        ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)) q = p
    · rw [ite_eq_left h, ite_eq_left h, map_one]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  rw [hrat, glAdelicNorm_rationalGL]

/-- Matrix Fourier inversion:
`adelicMatFourier (adelicMatFourier Φ) (matToVec X) = Φ (matToVec (-X))`. -/
theorem adelicMatFourier_adelicMatFourier {n : ℕ} (Φ : AdelicVecSchwartz F (n * n))
    (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicMatFourier (adelicMatFourier Φ) (matToVec X) = Φ (matToVec (-X)) := by
  let P := transposePermGL (AdeleRing (𝓞 F) F) n
  have hP_inv : (transposePermGL (AdeleRing (𝓞 F) F) n)⁻¹ =
      transposePermGL (AdeleRing (𝓞 F) F) n := rfl
  have hP_norm : glAdelicNorm F (n * n) (transposePermGL (AdeleRing (𝓞 F) F) n) = 1 :=
    glAdelicNorm_transposePermGL n
  have hPt : P.val.transpose = P.val := by
    refine Matrix.ext fun p q ↦ ?_
    change (if _ = q then (1 : AdeleRing (𝓞 F) F) else 0) = if _ = p then 1 else 0
    let σ : Equiv.Perm (Fin (n * n)) :=
      finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
    have hiff : σ p = q ↔ σ q = p :=
      ⟨fun h ↦ h ▸ transposePerm_involutive p, fun h ↦ h ▸ transposePerm_involutive q⟩
    by_cases h : σ p = q
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [adelicMatFourier, AdelicVecSchwartz.mulVecAction_apply, adelicMatFourier,
    adelicVecFourier_mulVecAction, hP_norm, hP_inv, adelicVecFourier_adelicVecFourier]
  simp only [Units.val_one, NNReal.coe_one, inv_one, Complex.ofReal_one, one_mul]
  have hmv : P.val *ᵥ (matToVec X ᵥ* P.val) = matToVec X := by
    have hcomm : P.val *ᵥ (matToVec X ᵥ* P.val) = (matToVec X ᵥ* P.val) ᵥ* P.val.transpose := by
      funext p
      change (∑ q : Fin (n * n), P.val p q * (matToVec X ᵥ* P.val) q) =
        ∑ q : Fin (n * n), (matToVec X ᵥ* P.val) q * P.val p q
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm (P.val p q) ((matToVec X ᵥ* P.val) q)
    have hPP1 : P.val * P.val = 1 := P.val_inv
    rw [hcomm, hPt, Matrix.vecMul_vecMul, hPP1, Matrix.vecMul_one]
  change Φ (-(P.val *ᵥ (matToVec X ᵥ* P.val))) = Φ (matToVec (-X))
  rw [hmv]
  congr 1

/-- Element of `GL_{n^2}(R)` representing right multiplication by `g` on flattened matrices. -/
@[expose] def rightMatMulGL {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    GL (Fin (n * n)) R :=
  let e := (Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv
  { val := Matrix.reindex e e (Matrix.blockDiagonal fun _ : Fin n ↦ g.val)
    inv := Matrix.reindex e e (Matrix.blockDiagonal fun _ : Fin n ↦ (g⁻¹).val)
    val_inv := by
      change ((Matrix.blockDiagonal fun _ : Fin n ↦ g.val).submatrix e.symm e.symm) *
        ((Matrix.blockDiagonal fun _ : Fin n ↦ (g⁻¹).val).submatrix e.symm e.symm) = 1
      rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
      have h1 : (fun _ : Fin n ↦ g.val * (g⁻¹).val) = 1 := funext fun _ ↦ Units.mul_inv g
      rw [h1, Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]
    inv_val := by
      change ((Matrix.blockDiagonal fun _ : Fin n ↦ (g⁻¹).val).submatrix e.symm e.symm) *
        ((Matrix.blockDiagonal fun _ : Fin n ↦ g.val).submatrix e.symm e.symm) = 1
      rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
      have h1 : (fun _ : Fin n ↦ (g⁻¹).val * g.val) = 1 := funext fun _ ↦ Units.inv_mul g
      rw [h1, Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv] }

lemma vecMul_rightMatMulGL {R : Type*} [CommRing R] {n : ℕ}
    (g : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    matToVec X ᵥ* (rightMatMulGL g).val = matToVec (X * g.val) := by
  let e := (Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv
  funext q
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hrhs : matToVec (X * g.val) (finProdFinEquiv (i, j)) = (X * g.val) i j := by
    dsimp only [matToVec]
    rw [finProdFinEquiv.symm_apply_apply]
  rw [hrhs]
  change (∑ p : Fin (n * n), matToVec X p *
    (Matrix.blockDiagonal fun _ : Fin n ↦ g.val) (e.symm p) (e.symm (finProdFinEquiv (i, j)))) =
    (X * g.val) i j
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have he_symm : ∀ a b : Fin n, e.symm (finProdFinEquiv (a, b)) = (b, a) := fun a b ↦ by
    dsimp only [e]
    rw [Equiv.symm_trans_apply, finProdFinEquiv.symm_apply_apply]
    rfl
  have hmat : ∀ a b : Fin n, matToVec X (finProdFinEquiv (a, b)) = X a b := fun a b ↦ by
    dsimp only [matToVec]
    rw [finProdFinEquiv.symm_apply_apply]
  simp_rw [he_symm, hmat]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.blockDiagonal_apply_eq]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.blockDiagonal_apply_ne _ _ _ hi', mul_zero]
  · intro habs
    exact (habs (Finset.mem_univ i)).elim

private lemma det_rightMatMulGL {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.det (rightMatMulGL g) = (Matrix.GeneralLinearGroup.det g) ^ n := by
  apply Units.ext
  change Matrix.det (Matrix.reindex ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
    (Matrix.blockDiagonal fun _ : Fin n ↦ g.val)) = (Matrix.det g.val) ^ n
  rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Element of `GL_{n^2}(R)` representing two-sided multiplication `X ↦ g₁ X g₂`. -/
@[expose] def matBimulGL {R : Type*} [CommRing R] {n : ℕ} (g₁ g₂ : GL (Fin n) R) :
    GL (Fin (n * n)) R :=
  (transposePermGL R n * rightMatMulGL (glTranspose g₁) * transposePermGL R n) *
    rightMatMulGL g₂

lemma vecMul_matBimulGL {R : Type*} [CommRing R] {n : ℕ}
    (g₁ g₂ : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    matToVec X ᵥ* (matBimulGL g₁ g₂).val = matToVec (g₁.val * X * g₂.val) := by
  have hval : (matBimulGL g₁ g₂).val =
      (transposePermGL R n).val *
        ((rightMatMulGL (glTranspose g₁)).val *
          ((transposePermGL R n).val * (rightMatMulGL g₂).val)) := by
    dsimp only [matBimulGL, Units.val_mul]
    simp [Matrix.mul_assoc]
  rw [hval, ← Matrix.vecMul_vecMul, vecMul_transposePermGL, vecToMat_matToVec,
    ← Matrix.vecMul_vecMul, vecMul_rightMatMulGL,
    ← Matrix.vecMul_vecMul, vecMul_transposePermGL, vecToMat_matToVec]
  have hleft : (X.transpose * (glTranspose g₁).val).transpose = g₁.val * X := by
    rw [Matrix.transpose_mul, coe_glTranspose, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [hleft, vecMul_rightMatMulGL]

private lemma matBimulGL_inv {R : Type*} [CommRing R] {n : ℕ} (g₁ g₂ : GL (Fin n) R) :
    (matBimulGL g₁ g₂)⁻¹ = matBimulGL g₁⁻¹ g₂⁻¹ := by
  apply mul_left_cancel (a := matBimulGL g₁ g₂)
  rw [mul_inv_cancel]
  apply Units.ext
  refine Matrix.ext fun p q ↦ ?_
  let ep : Fin (n * n) → R := fun k ↦ if k = p then 1 else 0
  have hrow := congrFun (vecMul_matBimulGL g₁⁻¹ g₂⁻¹ (g₁.val * vecToMat ep * g₂.val)) q
  rw [← vecMul_matBimulGL g₁ g₂, Matrix.vecMul_vecMul] at hrow
  have hsimp_mat : g₁⁻¹.val * (g₁.val * vecToMat ep * g₂.val) * g₂⁻¹.val = vecToMat ep := by
    calc
      g₁⁻¹.val * (g₁.val * vecToMat ep * g₂.val) * g₂⁻¹.val
          = (g₁⁻¹.val * g₁.val) * vecToMat ep * (g₂.val * g₂⁻¹.val) := by
            simp [Matrix.mul_assoc]
      _ = vecToMat ep := by
            rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp_mat, matToVec_vecToMat] at hrow
  have hlhs_entry : (ep ᵥ* ((matBimulGL g₁ g₂).val * (matBimulGL g₁⁻¹ g₂⁻¹).val)) q =
      ((matBimulGL g₁ g₂).val * (matBimulGL g₁⁻¹ g₂⁻¹).val) p q := by
    change (∑ k : Fin (n * n), ep k *
      ((matBimulGL g₁ g₂).val * (matBimulGL g₁⁻¹ g₂⁻¹).val) k q) = _
    rw [Finset.sum_eq_single p]
    · simp [ep]
    · intro k _ hk
      simp [ep, hk]
    · intro habs
      exact (habs (Finset.mem_univ p)).elim
  rw [hlhs_entry] at hrow
  change (1 : Matrix (Fin (n * n)) (Fin (n * n)) R) p q =
    ((matBimulGL g₁ g₂).val * (matBimulGL g₁⁻¹ g₂⁻¹).val) p q
  rw [hrow]
  by_cases hpq : p = q
  · subst hpq
    simp [ep]
  · simp [ep, Ne.symm hpq, Matrix.one_apply_ne hpq]

private def matVecEquiv {R : Type*} (n : ℕ) : Matrix (Fin n) (Fin n) R ≃ (Fin (n * n) → R) where
  toFun := matToVec
  invFun := vecToMat
  left_inv := vecToMat_matToVec
  right_inv := matToVec_vecToMat

private lemma matToVec_mapMatrix_vecToMat {n : ℕ} (x : Fin (n * n) → F) :
    matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (vecToMat x)) =
      fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (x p) := by
  funext p
  dsimp only [matToVec]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  dsimp only [vecToMat, Matrix.of_apply]
  rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- Absolute summability of $X \mapsto \|\Phi(\mathrm{matToVec}(g_1 X g_2))\|$ over $M_n(F)$. -/
theorem summable_norm_adelicMatSchwartz_bimul {n : ℕ} (Φ : AdelicVecSchwartz F (n * n))
    (g₁ g₂ : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Summable (fun X : Matrix (Fin n) (Fin n) F ↦
      ‖Φ (matToVec (g₁.val * (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X * g₂.val))‖) := by
  rw [← (matVecEquiv (R := F) n).symm.summable_iff]
  refine (summable_norm_adelicVecSchwartz_mulVec Φ (matBimulGL g₁ g₂)).congr fun x ↦ ?_
  dsimp only [Function.comp_apply, matVecEquiv, Equiv.coe_fn_symm_mk]
  rw [← matToVec_mapMatrix_vecToMat x, vecMul_matBimulGL]

/-- **Bimultiplicative Matrix Adelic Poisson Summation Formula**:
$\sum_{X \in M_n(F)} \Phi(g_1 X g_2) =
\|\det g_1\|_{\mathbb{A}}^{-n} \|\det g_2\|_{\mathbb{A}}^{-n}
\sum_{Y \in M_n(F)} \widehat{\Phi}_{\mathrm{mat}}(g_2^{-1} Y g_1^{-1})$. -/
theorem adelic_mat_poisson_summation {n : ℕ} (Φ : AdelicVecSchwartz F (n * n))
    (g₁ g₂ : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    (∑' X : Matrix (Fin n) (Fin n) F,
      Φ (matToVec (g₁.val * (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X * g₂.val))) =
      ((((glAdelicNorm F n g₁ : ℝ≥0) : ℝ)⁻¹ : ℂ) ^ n *
        (((glAdelicNorm F n g₂ : ℝ≥0) : ℝ)⁻¹ : ℂ) ^ n) *
        ∑' Y : Matrix (Fin n) (Fin n) F,
          adelicMatFourier Φ
            (matToVec ((g₂⁻¹).val *
              (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y * (g₁⁻¹).val)) := by
  let P := transposePermGL (AdeleRing (𝓞 F) F) n
  let G := matBimulGL g₁ g₂
  have hnormG : glAdelicNorm F (n * n) G =
      (glAdelicNorm F n g₁) ^ n * (glAdelicNorm F n g₂) ^ n := by
    have hP_norm : glAdelicNorm F (n * n) P = 1 := glAdelicNorm_transposePermGL n
    have hdet_gt : Matrix.GeneralLinearGroup.det (glTranspose g₁) =
        Matrix.GeneralLinearGroup.det g₁ := by
      apply Units.ext
      change Matrix.det (glTranspose g₁).val = Matrix.det g₁.val
      rw [coe_glTranspose, Matrix.det_transpose]
    dsimp only [G, matBimulGL]
    rw [map_mul, map_mul, map_mul, hP_norm, one_mul, mul_one, glAdelicNorm_apply,
      det_rightMatMulGL, map_pow, hdet_gt, glAdelicNorm_apply, det_rightMatMulGL, map_pow]
    simp only [glAdelicNorm_apply]
  have hlhs : (∑' X : Matrix (Fin n) (Fin n) F,
      Φ (matToVec (g₁.val * (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X * g₂.val))) =
      ∑' x : Fin (n * n) → F, Φ ((fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (x p)) ᵥ* G.val) := by
    rw [← (matVecEquiv (R := F) n).symm.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    dsimp only [matVecEquiv, Equiv.coe_fn_symm_mk]
    rw [← matToVec_mapMatrix_vecToMat x, vecMul_matBimulGL]
  rw [hlhs, adelic_vec_poisson_summation Φ G, hnormG]
  have hscalar : (((((glAdelicNorm F n g₁ ^ n * glAdelicNorm F n g₂ ^ n : ℝ≥0ˣ) : ℝ≥0) : ℝ)⁻¹ :
        ℂ)) =
      (((glAdelicNorm F n g₁ : ℝ≥0) : ℝ)⁻¹ : ℂ) ^ n *
        (((glAdelicNorm F n g₂ : ℝ≥0) : ℝ)⁻¹ : ℂ) ^ n := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, NNReal.coe_mul, NNReal.coe_pow,
      mul_inv, inv_pow, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hscalar]
  congr 1
  let eDual : Matrix (Fin n) (Fin n) F ≃ (Fin (n * n) → F) :=
    { toFun := fun Y ↦ matToVec Y.transpose
      invFun := fun y ↦ (vecToMat y).transpose
      left_inv := fun Y ↦ by simp
      right_inv := fun y ↦ by simp }
  rw [← eDual.tsum_eq]
  refine tsum_congr fun Y ↦ ?_
  dsimp only [eDual, Equiv.coe_fn_mk]
  let YA : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y
  have hYA_vec : (fun i : Fin (n * n) ↦
      algebraMap F (AdeleRing (𝓞 F) F) (matToVec Y.transpose i)) =
      matToVec YA.transpose := by
    funext p
    simp [YA, matToVec]
  have hdot_trace : ∀ (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)),
      matToVec A ⬝ᵥ matToVec B.transpose = Matrix.trace (A * B) := fun A B ↦ by
    change (∑ p : Fin (n * n), matToVec A p * matToVec B.transpose p) = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [matToVec, Matrix.transpose_apply, Equiv.symm_apply_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply]
  have hdual_vec : (G⁻¹).val *ᵥ matToVec YA.transpose =
      matToVec ((g₂⁻¹).val * YA * (g₁⁻¹).val).transpose := by
    funext p
    let ep : Fin (n * n) → AdeleRing (𝓞 F) F := fun k ↦ if k = p then 1 else 0
    have hsingle_dot : ∀ (v : Fin (n * n) → AdeleRing (𝓞 F) F),
        ep ⬝ᵥ v = v p := fun v ↦ by
      change (∑ k : Fin (n * n), ep k * v k) = v p
      rw [Finset.sum_eq_single p]
      · simp [ep]
      · intro k _ hk
        simp [ep, hk]
      · intro habs
        exact (habs (Finset.mem_univ p)).elim
    rw [← hsingle_dot ((G⁻¹).val *ᵥ _), ← hsingle_dot (matToVec _), Matrix.dotProduct_mulVec]
    have hGinv : G⁻¹ = matBimulGL g₁⁻¹ g₂⁻¹ := matBimulGL_inv g₁ g₂
    let E_p := vecToMat ep
    have hEp : matToVec E_p = ep := matToVec_vecToMat _
    rw [hGinv, ← hEp, vecMul_matBimulGL, hdot_trace, hdot_trace]
    calc
      Matrix.trace ((g₁⁻¹.val * E_p * g₂⁻¹.val) * YA)
          = Matrix.trace (g₁⁻¹.val * (E_p * g₂⁻¹.val * YA)) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace ((E_p * g₂⁻¹.val * YA) * g₁⁻¹.val) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (E_p * (g₂⁻¹.val * YA * g₁⁻¹.val)) := by
            simp [Matrix.mul_assoc]
  rw [hYA_vec, hdual_vec, adelicMatFourier, AdelicVecSchwartz.mulVecAction_apply,
    vecMul_transposePermGL, vecToMat_matToVec]

end LinearAndMatrixPoisson

end AutomorphicForm.RankinSelberg.CuspidalStandardL
end PaperLib
