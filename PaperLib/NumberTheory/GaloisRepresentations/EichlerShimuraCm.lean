module

public import PaperLib.NumberTheory.GaloisRepresentations.SimpleShimuraEtale
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace NumberTheory.GaloisRepresentations.EichlerShimuraCm

open NumberTheory.GaloisRepresentations.SimpleShimuraEtale
open scoped NumberTheory.GaloisRepresentations.SimpleShimuraEtale
open scoped Matrix

/-!
# Generalized Eichler--Shimura Congruence, Polarized Duality, and Pure Weil Eigenvalues

This module develops the algebraic and archimedean local representation theory at split
unramified places of Kottwitz--Harris--Taylor simple unitary PEL Shimura varieties, following
Harris and Taylor (2001, Theorem C and Theorem VII.1.9):
1. **Conjugate-Self-Dual Polarization** (`polarizedDual`, `polarizedDualGL`, `tateCycloUnit`,
   `shimuraDual`) over `Matrix.GeneralLinearGroup (Fin n) K` with `Units K` multipliers.
2. **Unramified Hecke--Satake Polynomials and Reciprocal Functional Equation**
   (`heckeSatakePoly`, `IsPolarizedSatake`, `eulerFactorPoly`, `scaledEulerPoly`).
3. **Generalized Eichler--Shimura Congruence and Characteristic-Polynomial Matching**
   (`binomialWedhornScale`, `wedhornOpSum`, `IsEichlerShimura`, `charpoly_conj_gl`, `IsFrobEigen`).
4. **Pure Weil Eigenvalues and Ramanujan--Petersson Trace Bound** (`weilNormSq`, `IsPureWeil`,
   `realTateUnit`, `weilInvRe`, `weilInvIm`).
5. **Ground Modular/CM Realizations and Sharpness Counterexamples** across ranks `2` and `3`.
-/

/-! ## Section 1. Conjugate-Self-Dual Polarization over `GL (Fin n) K` -/

/-- Twisted contragredient operator `μ • (J * (A⁻¹)ᵀ * J⁻¹)` intertwining `A ∈ GL_n(K)` with
its polarized conjugate-dual under `J ∈ GL_n(K)` and cyclotomic multiplier `μ ∈ Kˣ`. -/
def polarizedDual {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) : Matrix (Fin n) (Fin n) K :=
  (μ : K) • (J.1 * (A⁻¹.1)ᵀ * J⁻¹.1)

/-- Multiplicative cancellation `polarizedDual J A μ * polarizedDual J A⁻¹ μ⁻¹ = 1`. -/
theorem polarizedDual_mul_inv {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    polarizedDual J A μ * polarizedDual J A⁻¹ μ⁻¹ = 1 := by
  rw [polarizedDual, polarizedDual, smul_mul_smul_comm, Units.mul_inv, one_smul]
  calc
    J.1 * (A⁻¹.1)ᵀ * J⁻¹.1 * (J.1 * (A⁻¹⁻¹.1)ᵀ * J⁻¹.1)
        = J.1 * (A⁻¹.1)ᵀ * (J⁻¹.1 * J.1) * (A.1)ᵀ * J⁻¹.1 := by
          rw [inv_inv]
          simp only [Matrix.mul_assoc]
    _ = J.1 * ((A⁻¹.1)ᵀ * (A.1)ᵀ) * J⁻¹.1 := by
          rw [J.inv_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = J.1 * (A.1 * A⁻¹.1)ᵀ * J⁻¹.1 := by rw [← Matrix.transpose_mul]
    _ = 1 := by
          rw [A.mul_inv, Matrix.transpose_one, Matrix.mul_one]
          exact J.mul_inv

/-- Lift of the twisted contragredient `polarizedDual J A μ` into `GL_n(K)`. -/
def polarizedDualGL {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := polarizedDual J A μ
  inv := polarizedDual J A⁻¹ μ⁻¹
  val_inv := polarizedDual_mul_inv J A μ
  inv_val := by
    have h := polarizedDual_mul_inv J A⁻¹ μ⁻¹
    rw [inv_inv, inv_inv] at h
    exact h

/-- Coercion of `polarizedDualGL J A μ` to a matrix recovers `polarizedDual J A μ`. -/
@[scoped simp]
theorem polarizedDualGL_val {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    (polarizedDualGL J A μ).1 = polarizedDual J A μ := rfl

/-- Explicit matrix formula for the inverse `(polarizedDualGL J A μ)⁻¹` in `GL_n(K)`. -/
theorem polarizedDualGL_inv_val {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    (polarizedDualGL J A μ)⁻¹.1 = polarizedDual J A⁻¹ μ⁻¹ := rfl

/-- Identity preservation `polarizedDual J 1 1 = 1` for any polarization `J ∈ GL_n(K)`. -/
theorem polarizedDual_one {n : ℕ} {K : Type*} [CommRing K]
    (J : Matrix.GeneralLinearGroup (Fin n) K) : polarizedDual J 1 1 = 1 := by
  rw [polarizedDual, inv_one, Units.val_one, one_smul]
  change J.1 * (1 : Matrix (Fin n) (Fin n) K)ᵀ * J⁻¹.1 = 1
  rw [Matrix.transpose_one, Matrix.mul_one]
  exact J.mul_inv

/-- Identity preservation `polarizedDualGL J 1 1 = 1` inside `GL_n(K)`. -/
theorem polarizedDualGL_one {n : ℕ} {K : Type*} [CommRing K]
    (J : Matrix.GeneralLinearGroup (Fin n) K) : polarizedDualGL J 1 1 = 1 := by
  ext i j
  rw [polarizedDualGL_val, polarizedDual_one]
  rfl

/-- Representation multiplicativity of `polarizedDual` across `GL_n(K)` and `Kˣ`. -/
theorem polarizedDual_mul {n : ℕ} {K : Type*} [CommRing K]
    (J A B : Matrix.GeneralLinearGroup (Fin n) K) (μ ν : Kˣ) :
    polarizedDual J (A * B) (μ * ν) = polarizedDual J A μ * polarizedDual J B ν := by
  rw [polarizedDual, polarizedDual, polarizedDual, smul_mul_smul_comm, Units.val_mul]
  congr 1
  have hinv : ((A * B)⁻¹).1 = B⁻¹.1 * A⁻¹.1 := by
    rw [mul_inv_rev]
    rfl
  rw [hinv, Matrix.transpose_mul]
  calc
    J.1 * ((A⁻¹.1)ᵀ * (B⁻¹.1)ᵀ) * J⁻¹.1
        = J.1 * (A⁻¹.1)ᵀ * 1 * (B⁻¹.1)ᵀ * J⁻¹.1 := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = J.1 * (A⁻¹.1)ᵀ * (J⁻¹.1 * J.1) * (B⁻¹.1)ᵀ * J⁻¹.1 := by rw [J.inv_mul]
    _ = J.1 * (A⁻¹.1)ᵀ * J⁻¹.1 * (J.1 * (B⁻¹.1)ᵀ * J⁻¹.1) := by simp only [Matrix.mul_assoc]

/-- Group-level multiplicativity of `polarizedDualGL` in `GL_n(K)`. -/
theorem polarizedDualGL_mul {n : ℕ} {K : Type*} [CommRing K]
    (J A B : Matrix.GeneralLinearGroup (Fin n) K) (μ ν : Kˣ) :
    polarizedDualGL J (A * B) (μ * ν) = polarizedDualGL J A μ * polarizedDualGL J B ν := by
  ext i j
  change (polarizedDual J (A * B) (μ * ν)) i j = (polarizedDual J A μ * polarizedDual J B ν) i j
  rw [polarizedDual_mul]

/-- Compatibility of `polarizedDualGL` with group inversion in `GL_n(K)` and `Kˣ`. -/
theorem polarizedDualGL_inv {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    (polarizedDualGL J A μ)⁻¹ = polarizedDualGL J A⁻¹ μ⁻¹ := by
  ext i j
  rfl

/-- Natural-power compatibility `polarizedDual J (A ^ k) (μ ^ k) = (polarizedDual J A μ) ^ k`. -/
theorem polarizedDual_pow {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) (k : ℕ) :
    polarizedDual J (A ^ k) (μ ^ k) = (polarizedDual J A μ) ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, pow_zero]
      exact polarizedDual_one J
  | succ m ih =>
      rw [pow_succ, pow_succ, pow_succ, polarizedDual_mul, ih]

/-- Conjugation-invariant trace identity `tr(polarizedDual J A μ) = μ * tr(A⁻¹)`. -/
theorem trace_polarizedDual {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    Matrix.trace (polarizedDual J A μ) = (μ : K) * Matrix.trace A⁻¹.1 := by
  rw [polarizedDual, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_comm (J.1 * (A⁻¹.1)ᵀ) J⁻¹.1, ← Matrix.mul_assoc]
  rw [J.inv_mul, Matrix.one_mul, Matrix.trace_transpose]

/-- Unit-level determinant formula `det(polarizedDualGL J A μ) = μ ^ n * (det A)⁻¹` in `Kˣ`. -/
theorem det_polarizedDualGL {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    Matrix.GeneralLinearGroup.det (polarizedDualGL J A μ) =
      μ ^ n * (Matrix.GeneralLinearGroup.det A)⁻¹ := by
  ext
  change Matrix.det (polarizedDual J A μ) = (μ : K) ^ n * Matrix.det A⁻¹.1
  rw [polarizedDual, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hJ : Matrix.det J.1 * Matrix.det J⁻¹.1 = 1 := by
    rw [← Matrix.det_mul, J.mul_inv, Matrix.det_one]
  calc
    Matrix.det J.1 * Matrix.det A⁻¹.1 * Matrix.det J⁻¹.1
        = Matrix.det A⁻¹.1 * (Matrix.det J.1 * Matrix.det J⁻¹.1) := by ring
    _ = Matrix.det A⁻¹.1 := by rw [hJ, mul_one]

/-- Guarded determinant identity `det(polarizedDual J A μ) = μ ^ n * ((det A)⁻¹ : Kˣ)`. -/
theorem det_polarizedDual {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    Matrix.det (polarizedDual J A μ) =
      (μ : K) ^ n * (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K) := by
  have h := congr_arg Units.val (det_polarizedDualGL J A μ)
  rw [Units.val_mul, Units.val_pow_eq_pow_val] at h
  exact h

/-- Characteristic-polynomial independence of `polarizedDual` from `J ∈ GL_n(K)`. -/
theorem charpoly_polarizedDual_indep {n : ℕ} {K : Type*} [CommRing K]
    (J₁ J₂ A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    (polarizedDual J₁ A μ).charpoly = (polarizedDual J₂ A μ).charpoly := by
  have hconj : ∀ J : Matrix.GeneralLinearGroup (Fin n) K,
      (polarizedDual J A μ).charpoly = ((μ : K) • (A⁻¹.1)ᵀ).charpoly := by
    intro J
    have hEq : polarizedDual J A μ = J.1 * (((μ : K) • (A⁻¹.1)ᵀ) * J⁻¹.1) := by
      rw [polarizedDual]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hEq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, J.inv_mul, Matrix.mul_one]
  rw [hconj J₁, hconj J₂]

private theorem double_polarizedDual_core {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) :
    polarizedDual J (polarizedDualGL J A μ) μ =
      (J.1 * (J⁻¹.1)ᵀ) * A.1 * (J.1ᵀ * J⁻¹.1) := by
  rw [polarizedDual, polarizedDualGL_inv_val, polarizedDual]
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul]
  rw [inv_inv, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [Units.mul_inv, one_smul]
  simp only [Matrix.mul_assoc]

/-- Double-dual involution `polarizedDual J (polarizedDualGL J A μ) μ = A` when `Jᵀ = J`. -/
theorem polarizedDual_involutive_symm {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) (hJ : J.1ᵀ = J.1) :
    polarizedDual J (polarizedDualGL J A μ) μ = A.1 := by
  rw [double_polarizedDual_core J A μ]
  have hLeft : J.1 * (J⁻¹.1)ᵀ = 1 := by
    have hT := congr_arg Matrix.transpose J.inv_mul
    rw [Matrix.transpose_mul, hJ, Matrix.transpose_one] at hT
    exact hT
  have hRight : J.1ᵀ * J⁻¹.1 = 1 := by
    rw [hJ]
    exact J.mul_inv
  rw [hLeft, hRight, Matrix.one_mul, Matrix.mul_one]

/-- Double-dual involution `polarizedDual J (polarizedDualGL J A μ) μ = A` when `Jᵀ = -J`. -/
theorem polarizedDual_involutive_skew {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) (hJ : J.1ᵀ = -J.1) :
    polarizedDual J (polarizedDualGL J A μ) μ = A.1 := by
  rw [double_polarizedDual_core J A μ]
  have hLeft : J.1 * (J⁻¹.1)ᵀ = -1 := by
    have hT := congr_arg Matrix.transpose J.inv_mul
    rw [Matrix.transpose_mul, hJ, Matrix.neg_mul, Matrix.transpose_one] at hT
    exact neg_eq_iff_eq_neg.mp hT
  have hRight : J.1ᵀ * J⁻¹.1 = -1 := by rw [hJ, Matrix.neg_mul, J.mul_inv]
  rw [hLeft, hRight]
  simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-- Unified double-dual involution inside `GL_n(K)` for any `ε`-symmetric polarization `J`. -/
theorem polarizedDualGL_involutive_eps {n : ℕ} {K : Type*} [CommRing K]
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (μ : Kˣ) (hJ : J.1ᵀ = J.1 ∨ J.1ᵀ = -J.1) :
    polarizedDualGL J (polarizedDualGL J A μ) μ = A := by
  ext i j
  rcases hJ with hSym | hSkew
  · change (polarizedDual J (polarizedDualGL J A μ) μ) i j = A.1 i j
    rw [polarizedDual_involutive_symm J A μ hSym]
  · change (polarizedDual J (polarizedDualGL J A μ) μ) i j = A.1 i j
    rw [polarizedDual_involutive_skew J A μ hSkew]

/-- Nonzero cyclotomic Tate multiplier `(X.goodNorm : K) ^ tateShiftExp X` in `Kˣ`. -/
noncomputable def tateCycloUnit (K : Type*) [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X) : Kˣ :=
  Units.mk0 ((X.goodNorm : K) ^ tateShiftExp X) (pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one (one_lt_goodNorm hX)))))

/-- Underlying scalar value `(tateCycloUnit K X hX : K) = (X.goodNorm : K) ^ tateShiftExp X`. -/
@[scoped simp]
theorem tateCycloUnit_coe (K : Type*) [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X) :
    (tateCycloUnit K X hX : K) = (X.goodNorm : K) ^ tateShiftExp X := rfl

/-- At `X.weightShift = 0`, the Kottwitz--Harris--Taylor multiplier equals `q_w ^ (X.rank - 1)`. -/
theorem tateCycloUnit_weight_zero (K : Type*) [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X) (hw : X.weightShift = 0) :
    (tateCycloUnit K X hX : K) = (X.goodNorm : K) ^ (X.rank - 1) := by
  have ht : tateShiftExp X = (X.rank - 1) + 2 * X.weightShift := rfl
  rw [tateCycloUnit_coe, ht, hw, mul_zero, add_zero]

/-- Polarized conjugate-contragredient operator specialized to `tateCycloUnit K X hX`. -/
noncomputable def shimuraDual {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    (J A : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  polarizedDual J A (tateCycloUnit K X hX)

/-- Trace formula `tr(shimuraDual X hX J A) = q_w ^ tateShiftExp X * tr(A⁻¹)`. -/
theorem trace_shimuraDual {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    (J A : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.trace (shimuraDual X hX J A) =
      (X.goodNorm : K) ^ tateShiftExp X * Matrix.trace A⁻¹.1 := by
  rw [shimuraDual, trace_polarizedDual, tateCycloUnit_coe]

/-- Guarded determinant formula for `shimuraDual X hX J A` with `(q_w ^ tateShiftExp X) ^ n`. -/
theorem det_shimuraDual {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    (J A : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.det (shimuraDual X hX J A) =
      ((X.goodNorm : K) ^ tateShiftExp X) ^ n *
        (((Matrix.GeneralLinearGroup.det A)⁻¹ : Kˣ) : K) := by
  rw [shimuraDual, det_polarizedDual, tateCycloUnit_coe]

/-- Double-dual involution for `shimuraDual` under any `ε`-symmetric polarization `J`. -/
theorem shimuraDual_involutive_eps {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    (J A : Matrix.GeneralLinearGroup (Fin n) K) (hJ : J.1ᵀ = J.1 ∨ J.1ᵀ = -J.1) :
    shimuraDual X hX J (polarizedDualGL J A (tateCycloUnit K X hX)) = A.1 := by
  rw [shimuraDual]
  rcases hJ with hSym | hSkew
  · exact polarizedDual_involutive_symm J A (tateCycloUnit K X hX) hSym
  · exact polarizedDual_involutive_skew J A (tateCycloUnit K X hX) hSkew

/-! ## Section 2. Unramified Hecke--Satake Polynomials and Reciprocal Duality -/

/-- Monic degree-`n` unramified Hecke--Satake polynomial `∏ i : Fin n, (X - C (α i))`. -/
noncomputable def heckeSatakePoly {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) : Polynomial K :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))

/-- Identification of `(Matrix.diagonal α).charpoly` with `heckeSatakePoly α`. -/
theorem charpoly_diagonal_eq_satake {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    (Matrix.diagonal α).charpoly = heckeSatakePoly α := Matrix.charpoly_diagonal α

/-- Every unramified Hecke--Satake polynomial `heckeSatakePoly α` is monic. -/
theorem heckeSatakePoly_monic {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    (heckeSatakePoly α).Monic := by
  rw [← charpoly_diagonal_eq_satake α]
  exact (Matrix.diagonal α).charpoly_monic

/-- Over any nontrivial commutative ring `K`, `heckeSatakePoly α` has `natDegree = n`. -/
theorem heckeSatakePoly_natDegree {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} (α : Fin n → K) :
    (heckeSatakePoly α).natDegree = n := by
  rw [← charpoly_diagonal_eq_satake α, (Matrix.diagonal α).charpoly_natDegree_eq_dim]
  exact Fintype.card_fin n

/-- Nonvanishing `heckeSatakePoly α ≠ 0` over any nontrivial commutative ring `K`. -/
theorem heckeSatakePoly_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} (α : Fin n → K) :
    heckeSatakePoly α ≠ 0 := (heckeSatakePoly_monic α).ne_zero

/-- Over any nontrivial commutative ring `K`, `heckeSatakePoly α` has exact `degree = n`. -/
theorem heckeSatakePoly_degree {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} (α : Fin n → K) :
    (heckeSatakePoly α).degree = n := by
  rw [Polynomial.degree_eq_natDegree (heckeSatakePoly_ne_zero α), heckeSatakePoly_natDegree α]

/-- Pointwise evaluation formula `eval x (heckeSatakePoly α) = ∏ i, (x - α i)`. -/
theorem heckeSatakePoly_eval {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (x : K) :
    Polynomial.eval x (heckeSatakePoly α) = ∏ i : Fin n, (x - α i) := by
  rw [heckeSatakePoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Every Satake parameter `α i` is a root of `heckeSatakePoly α`. -/
theorem heckeSatakePoly_eval_root {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) (i : Fin n) : Polynomial.eval (α i) (heckeSatakePoly α) = 0 := by
  rw [heckeSatakePoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (α i))

/-- Constant-term evaluation formula `eval 0 (heckeSatakePoly α) = (-1) ^ n * ∏ i, α i`. -/
theorem heckeSatakePoly_eval_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    Polynomial.eval 0 (heckeSatakePoly α) = (-1 : K) ^ n * ∏ i : Fin n, α i := by
  rw [heckeSatakePoly_eval]
  have hneg : ∀ i : Fin n, (0 : K) - α i = (-1 : K) * α i := fun i => by ring
  simp_rw [hneg]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Zeroth Vieta coefficient `(heckeSatakePoly α).coeff 0 = (-1) ^ n * ∏ i, α i`. -/
theorem heckeSatakePoly_coeff_zero {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    (heckeSatakePoly α).coeff 0 = (-1 : K) ^ n * ∏ i : Fin n, α i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, heckeSatakePoly_eval_zero]

/-- Subleading Vieta trace coefficient `(heckeSatakePoly α).coeff (n - 1) = -∑ i, α i`
whenever `1 ≤ n`. -/
theorem heckeSatakePoly_coeff_sub_one {K : Type*} [CommRing K] {n : ℕ}
    (hn : 1 ≤ n) (α : Fin n → K) : (heckeSatakePoly α).coeff (n - 1) = -∑ i : Fin n, α i := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have htr := @Matrix.trace_eq_neg_charpoly_coeff K _ (Fin n) _ _ hne (Matrix.diagonal α)
  rw [Matrix.trace_diagonal, charpoly_diagonal_eq_satake, Fintype.card_fin] at htr
  linear_combination htr

/-- Weyl-group invariance `heckeSatakePoly (α ∘ σ) = heckeSatakePoly α` under `Perm (Fin n)`. -/
theorem heckeSatakePoly_perm {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) (σ : Equiv.Perm (Fin n)) : heckeSatakePoly (α ∘ σ) = heckeSatakePoly α :=
  Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (α i))

/-- Explicit quadratic expansion `X^2 - (α₀ + α₁) X + α₀ α₁` of `heckeSatakePoly` in rank `2`. -/
theorem heckeSatakePoly_rank_two {K : Type*} [CommRing K] (α : Fin 2 → K) :
    heckeSatakePoly α =
      Polynomial.X ^ 2 - Polynomial.C (α 0 + α 1) * Polynomial.X +
        Polynomial.C (α 0 * α 1) := by
  rw [heckeSatakePoly, Fin.prod_univ_two]
  simp only [map_add, map_mul]
  ring

/-- Explicit cubic Vieta expansion of `heckeSatakePoly` in rank `3`. -/
theorem heckeSatakePoly_rank_three {K : Type*} [CommRing K] (α : Fin 3 → K) :
    heckeSatakePoly α =
      Polynomial.X ^ 3 - Polynomial.C (α 0 + α 1 + α 2) * Polynomial.X ^ 2 +
        Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * Polynomial.X -
        Polynomial.C (α 0 * α 1 * α 2) := by
  rw [heckeSatakePoly, Fin.prod_univ_three]
  simp only [map_add, map_mul]
  ring

/-- Polarized conjugate-reciprocal Satake pairing `α i * β i = q_w ^ tateShiftExp X`. -/
def IsPolarizedSatake {K : Type*} [CommRing K] (X : SimplePelShimura) {n : ℕ}
    (α β : Fin n → K) : Prop :=
  ∀ i : Fin n, α i * β i = (X.goodNorm : K) ^ tateShiftExp X

/-- Symmetry `IsPolarizedSatake X α β → IsPolarizedSatake X β α` of the Satake pairing. -/
theorem isPolarizedSatake_symm {K : Type*} [CommRing K] (X : SimplePelShimura) {n : ℕ}
    {α β : Fin n → K} (hP : IsPolarizedSatake X α β) : IsPolarizedSatake X β α := fun i => by
  rw [mul_comm]
  exact hP i

/-- Simultaneous Weyl-group invariance of `IsPolarizedSatake` under `Equiv.Perm (Fin n)`. -/
theorem isPolarizedSatake_perm {K : Type*} [CommRing K] (X : SimplePelShimura) {n : ℕ}
    {α β : Fin n → K} (hP : IsPolarizedSatake X α β) (σ : Equiv.Perm (Fin n)) :
    IsPolarizedSatake X (α ∘ σ) (β ∘ σ) := fun i => hP (σ i)

/-- Determinant-level product law `(∏ i, α i) * (∏ i, β i) = (q_w ^ tateShiftExp X) ^ n`. -/
theorem prod_mul_of_polarizedSatake {K : Type*} [CommRing K] (X : SimplePelShimura) {n : ℕ}
    {α β : Fin n → K} (hP : IsPolarizedSatake X α β) :
    (∏ i : Fin n, α i) * (∏ i : Fin n, β i) = ((X.goodNorm : K) ^ tateShiftExp X) ^ n := by
  rw [← Finset.prod_mul_distrib, funext hP, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Nonvanishing `α i ≠ 0 ∧ β i ≠ 0` over a characteristic-zero field under `IsPolarizedSatake`. -/
theorem satake_ne_zero_of_polarized {K : Type*} [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X) {n : ℕ}
    {α β : Fin n → K} (hP : IsPolarizedSatake X α β) (i : Fin n) : α i ≠ 0 ∧ β i ≠ 0 := by
  have hQ : (X.goodNorm : K) ^ tateShiftExp X ≠ 0 := (tateCycloUnit K X hX).ne_zero
  rw [← hP i] at hQ
  exact mul_ne_zero_iff.mp hQ

/-- Diagonal invertible matrix in `GL_n(K)` built from unit Satake roots `u : Fin n → Kˣ`. -/
def diagUnitsGL {K : Type*} [CommRing K] {n : ℕ}
    (u : Fin n → Kˣ) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.diagonal (fun i => (u i : K))
  inv := Matrix.diagonal (fun i => ((u i)⁻¹ : Kˣ))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have hmul : (fun i => (u i : K) * (((u i)⁻¹ : Kˣ) : K)) = fun _ => (1 : K) :=
      funext (fun i => Units.mul_inv (u i))
    rw [hmul, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have hmul : (fun i => (((u i)⁻¹ : Kˣ) : K) * (u i : K)) = fun _ => (1 : K) :=
      funext (fun i => Units.inv_mul (u i))
    rw [hmul, Matrix.diagonal_one]

/-- Applying `shimuraDual` with `J = 1` to `diagUnitsGL u` yields a polarized Satake pair. -/
theorem shimuraDual_diagUnitsGL {K : Type*} [Field K] [CharZero K]
    (X : SimplePelShimura) (hX : IsSimpleAnisotropic X) {n : ℕ} (u : Fin n → Kˣ) :
    shimuraDual X hX 1 (diagUnitsGL u) =
      Matrix.diagonal (fun i => (tateCycloUnit K X hX : K) * (((u i)⁻¹ : Kˣ) : K)) ∧
    IsPolarizedSatake X (fun i => (u i : K))
      (fun i => (tateCycloUnit K X hX : K) * (((u i)⁻¹ : Kˣ) : K)) := by
  constructor
  · rw [shimuraDual, polarizedDual]
    change (tateCycloUnit K X hX : K) • ((1 : Matrix (Fin n) (Fin n) K) *
      (Matrix.diagonal (fun i => (((u i)⁻¹ : Kˣ) : K)))ᵀ * (1 : Matrix (Fin n) (Fin n) K)) = _
    rw [Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_transpose]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]
  · intro i
    rw [tateCycloUnit_coe]
    calc
      (u i : K) * ((X.goodNorm : K) ^ tateShiftExp X * (((u i)⁻¹ : Kˣ) : K))
          = (X.goodNorm : K) ^ tateShiftExp X * ((u i : K) * (((u i)⁻¹ : Kˣ) : K)) := by ring
      _ = (X.goodNorm : K) ^ tateShiftExp X := by rw [Units.mul_inv, mul_one]

/-- Reversed local Euler polynomial `∏ i : Fin n, (1 - α i * X)`. -/
noncomputable def eulerFactorPoly {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) : Polynomial K :=
  ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)

/-- Tate-scaled dual reciprocal polynomial `∏ i : Fin n, (q_w ^ d - β i * X)`. -/
noncomputable def scaledEulerPoly {K : Type*} [CommRing K]
    (X : SimplePelShimura) {n : ℕ} (β : Fin n → K) : Polynomial K :=
  ∏ i : Fin n,
    (Polynomial.C ((X.goodNorm : K) ^ tateShiftExp X) - Polynomial.C (β i) * Polynomial.X)

/-- Pointwise evaluation formula `eval t (eulerFactorPoly α) = ∏ i, (1 - α i * t)`. -/
theorem eulerFactorPoly_eval {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) (t : K) :
    Polynomial.eval t (eulerFactorPoly α) = ∏ i : Fin n, (1 - α i * t) := by
  rw [eulerFactorPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Pointwise evaluation `eval t (scaledEulerPoly X β) = ∏ i, (q_w ^ d - β i * t)`. -/
theorem scaledEulerPoly_eval {K : Type*} [CommRing K]
    (X : SimplePelShimura) {n : ℕ} (β : Fin n → K) (t : K) :
    Polynomial.eval t (scaledEulerPoly X β) =
      ∏ i : Fin n, ((X.goodNorm : K) ^ tateShiftExp X - β i * t) := by
  rw [scaledEulerPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- Reciprocal evaluation `u^n * eval u⁻¹ (eulerFactorPoly α) = eval u (heckeSatakePoly α)`. -/
theorem eulerFactorPoly_reciprocal_unit {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) (u : Kˣ) :
    (u : K) ^ n * Polynomial.eval ((u⁻¹ : Kˣ) : K) (eulerFactorPoly α) =
      Polynomial.eval (u : K) (heckeSatakePoly α) := by
  rw [eulerFactorPoly_eval, heckeSatakePoly_eval]
  have hpow : (u : K) ^ n = ∏ _ : Fin n, (u : K) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  calc
    (u : K) * (1 - α i * ((u⁻¹ : Kˣ) : K))
        = (u : K) - α i * ((u : K) * ((u⁻¹ : Kˣ) : K)) := by ring
    _ = (u : K) - α i := by rw [Units.mul_inv, mul_one]

/-- Exact polynomial identity linking `scaledEulerPoly X β` to `heckeSatakePoly α`. -/
theorem scaledEulerPoly_mul_heckeSatake {K : Type*} [CommRing K]
    (X : SimplePelShimura) {n : ℕ} {α β : Fin n → K} (hP : IsPolarizedSatake X α β) :
    Polynomial.C (∏ i : Fin n, α i) * scaledEulerPoly X β =
      Polynomial.C ((-((X.goodNorm : K) ^ tateShiftExp X)) ^ n) * heckeSatakePoly α := by
  rw [scaledEulerPoly, heckeSatakePoly, map_prod, ← Finset.prod_mul_distrib]
  have hpow : Polynomial.C ((-((X.goodNorm : K) ^ tateShiftExp X)) ^ n) =
      ∏ _ : Fin n, Polynomial.C (-((X.goodNorm : K) ^ tateShiftExp X)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hPi : Polynomial.C (α i) * Polynomial.C (β i) =
      Polynomial.C ((X.goodNorm : K) ^ tateShiftExp X) := by rw [← Polynomial.C_mul, hP i]
  calc
    Polynomial.C (α i) *
        (Polynomial.C ((X.goodNorm : K) ^ tateShiftExp X) - Polynomial.C (β i) * Polynomial.X)
        = Polynomial.C (α i) * Polynomial.C ((X.goodNorm : K) ^ tateShiftExp X) -
            (Polynomial.C (α i) * Polynomial.C (β i)) * Polynomial.X := by ring
    _ = Polynomial.C (α i) * Polynomial.C ((X.goodNorm : K) ^ tateShiftExp X) -
            Polynomial.C ((X.goodNorm : K) ^ tateShiftExp X) * Polynomial.X := by rw [hPi]
    _ = Polynomial.C (-((X.goodNorm : K) ^ tateShiftExp X)) *
          (Polynomial.X - Polynomial.C (α i)) := by
          rw [map_neg]
          ring

/-- Polarized reciprocal functional equation relating `scaledEulerPoly X β` at `u` and
`eulerFactorPoly α` at `u⁻¹` for any unit `u : Kˣ`. -/
theorem polarized_euler_reciprocal_eq {K : Type*} [CommRing K]
    (X : SimplePelShimura) {n : ℕ} {α β : Fin n → K}
    (hP : IsPolarizedSatake X α β) (u : Kˣ) :
    (∏ i : Fin n, α i) * Polynomial.eval (u : K) (scaledEulerPoly X β) =
      (-((X.goodNorm : K) ^ tateShiftExp X) * (u : K)) ^ n *
        Polynomial.eval ((u⁻¹ : Kˣ) : K) (eulerFactorPoly α) := by
  have heval := congr_arg (Polynomial.eval (u : K)) (scaledEulerPoly_mul_heckeSatake X hP)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at heval
  rw [heval, ← eulerFactorPoly_reciprocal_unit α u, mul_pow, ← mul_assoc]

/-! ## Section 3. Generalized Eichler--Shimura Congruence and Charpoly Matching -/

/-- Evenness `2 ∣ j * (j - 1)` of the consecutive product in the Wedhorn Hecke normalization. -/
theorem two_dvd_mul_pred (j : ℕ) : 2 ∣ j * (j - 1) := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k * (k + k - 1), ?_⟩
    ring_nf
  · refine ⟨(2 * k + 1) * k, ?_⟩
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    ring

/-- Wedhorn--Harris--Taylor `q`-binomial scaling factor `q ^ (j * (j - 1) / 2)`. -/
def binomialWedhornScale (q j : ℕ) : ℕ := q ^ (j * (j - 1) / 2)

/-- Zeroth Wedhorn scaling factor `binomialWedhornScale q 0 = 1`. -/
theorem binomialWedhornScale_zero (q : ℕ) : binomialWedhornScale q 0 = 1 := rfl

/-- First Wedhorn scaling factor `binomialWedhornScale q 1 = 1`. -/
theorem binomialWedhornScale_one (q : ℕ) : binomialWedhornScale q 1 = 1 := rfl

/-- Second Wedhorn scaling factor `binomialWedhornScale q 2 = q`. -/
theorem binomialWedhornScale_two (q : ℕ) : binomialWedhornScale q 2 = q := pow_one q

/-- Third Wedhorn scaling factor `binomialWedhornScale q 3 = q ^ 3`. -/
theorem binomialWedhornScale_three (q : ℕ) : binomialWedhornScale q 3 = q ^ 3 := rfl

/-- Recursive triangular-exponent law for `binomialWedhornScale q (j + 1)`. -/
theorem binomialWedhornScale_succ (q j : ℕ) :
    binomialWedhornScale q (j + 1) = binomialWedhornScale q j * q ^ j := by
  rw [binomialWedhornScale, binomialWedhornScale, ← pow_add]
  congr 1
  have hsub : j + 1 - 1 = j := by omega
  rw [hsub]
  rcases j with _ | m
  · simp
  · have hm : m + 1 - 1 = m := by omega
    have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [hm, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Strict positivity `1 ≤ binomialWedhornScale q j` whenever `1 ≤ q`. -/
theorem one_le_binomialWedhornScale {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    1 ≤ binomialWedhornScale q j := Nat.one_le_pow _ q hq

/-- Alternating Wedhorn--Harris--Taylor operator congruence sum
`∑_{j=0}^n (-1)^j q_w^{j(j-1)/2} T_w^{(j)} F^{n - j}`. -/
def wedhornOpSum {K : Type*} [CommRing K] {n : ℕ}
    (q : ℕ) (heckeOp : Fin (n + 1) → Matrix (Fin n) (Fin n) K)
    (F : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ∑ j : Fin (n + 1),
    ((-1 : K) ^ (j : ℕ) * (binomialWedhornScale q (j : ℕ) : K)) •
      (heckeOp j * F ^ (n - (j : ℕ)))

/-- Evaluation of `wedhornOpSum` when `q^{j(j-1)/2} T_w^{(j)}` acts by the `j`-th elementary
symmetric scalar of `heckeSatakePoly α`, recovering `Polynomial.aeval F (heckeSatakePoly α)`. -/
theorem wedhornOpSum_eq_aeval {K : Type*} [CommRing K] {n : ℕ}
    (q : ℕ) (α : Fin n → K) (F : Matrix (Fin n) (Fin n) K)
    (heckeOp : Fin (n + 1) → Matrix (Fin n) (Fin n) K)
    (hScale : ∀ j : Fin (n + 1),
      (binomialWedhornScale q (j : ℕ) : K) • heckeOp j =
        ((-1 : K) ^ (j : ℕ) * (heckeSatakePoly α).coeff (n - (j : ℕ))) • 1) :
    wedhornOpSum q heckeOp F = Polynomial.aeval F (heckeSatakePoly α) := by
  rw [wedhornOpSum]
  have hterm : ∀ j : Fin (n + 1),
      ((-1 : K) ^ (j : ℕ) * (binomialWedhornScale q (j : ℕ) : K)) •
          (heckeOp j * F ^ (n - (j : ℕ))) =
        (heckeSatakePoly α).coeff (n - (j : ℕ)) • F ^ (n - (j : ℕ)) := by
    intro j
    rw [mul_smul, ← Matrix.smul_mul, hScale j, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    calc
      (-1 : K) ^ (j : ℕ) * ((-1 : K) ^ (j : ℕ) * (heckeSatakePoly α).coeff (n - (j : ℕ)))
          = ((-1 : K) * (-1 : K)) ^ (j : ℕ) * (heckeSatakePoly α).coeff (n - (j : ℕ)) := by
            rw [← mul_assoc, ← mul_pow]
      _ = (heckeSatakePoly α).coeff (n - (j : ℕ)) := by norm_num
  simp_rw [hterm]
  have hrev : ∑ j : Fin (n + 1),
      (heckeSatakePoly α).coeff (n - (j : ℕ)) • F ^ (n - (j : ℕ)) =
      ∑ k : Fin (n + 1), (heckeSatakePoly α).coeff (k : ℕ) • F ^ (k : ℕ) := by
    refine Eq.symm ?_
    refine (Equiv.sum_comp Fin.revPerm
      (fun k : Fin (n + 1) => (heckeSatakePoly α).coeff (k : ℕ) • F ^ (k : ℕ))).symm.trans ?_
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hj : n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) := by omega
    rw [hj]
  rw [hrev, Fin.sum_univ_eq_sum_range (fun k => (heckeSatakePoly α).coeff k • F ^ k)]
  have hdeg : (heckeSatakePoly α).natDegree ≤ n := by
    nontriviality K
    rw [heckeSatakePoly_natDegree α]
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

/-- Eichler--Shimura operator congruence `Polynomial.aeval F (heckeSatakePoly α) = 0`. -/
def IsEichlerShimura {K : Type*} [CommRing K] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) K) (α : Fin n → K) : Prop :=
  Polynomial.aeval F (heckeSatakePoly α) = 0

/-- Diagonal Frobenius `Matrix.diagonal α` satisfies `IsEichlerShimura` by Cayley--Hamilton. -/
theorem isEichlerShimura_diagonal {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → K) :
    IsEichlerShimura (Matrix.diagonal α) α := by
  rw [IsEichlerShimura, ← charpoly_diagonal_eq_satake α]
  exact Matrix.aeval_self_charpoly (Matrix.diagonal α)

/-- Invariance of `Matrix.charpoly` under similarity conjugation `P.1 * F * P⁻¹.1`. -/
theorem charpoly_conj_gl {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (F : Matrix (Fin n) (Fin n) K) :
    (P.1 * F * P⁻¹.1).charpoly = F.charpoly := by
  rw [Matrix.charpoly_mul_comm (P.1 * F) P⁻¹.1, ← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]

private def matrixConjAlgHom {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) K where
  toFun M := P.1 * M * P⁻¹.1
  map_one' := by rw [Matrix.mul_one, P.mul_inv]
  map_mul' M N := by
    calc
      P.1 * (M * N) * P⁻¹.1 = P.1 * M * 1 * N * P⁻¹.1 := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = P.1 * M * (P⁻¹.1 * P.1) * N * P⁻¹.1 := by rw [P.inv_mul]
      _ = P.1 * M * P⁻¹.1 * (P.1 * N * P⁻¹.1) := by simp only [Matrix.mul_assoc]
  map_zero' := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, P.mul_inv]

/-- Polynomial evaluation equivariance `aeval (P F P⁻¹) p = P (aeval F p) P⁻¹`. -/
theorem aeval_conj_gl {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (F : Matrix (Fin n) (Fin n) K) (p : Polynomial K) :
    Polynomial.aeval (P.1 * F * P⁻¹.1) p = P.1 * Polynomial.aeval F p * P⁻¹.1 :=
  Polynomial.aeval_algHom_apply (matrixConjAlgHom P) F p

/-- Similarity invariance `IsEichlerShimura (P.1 * F * P⁻¹.1) α ↔ IsEichlerShimura F α`. -/
theorem isEichlerShimura_conj_iff {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    (F : Matrix (Fin n) (Fin n) K) (α : Fin n → K) :
    IsEichlerShimura (P.1 * F * P⁻¹.1) α ↔ IsEichlerShimura F α := by
  rw [IsEichlerShimura, IsEichlerShimura, aeval_conj_gl]
  constructor
  · intro h
    have hmul : P⁻¹.1 * (P.1 * Polynomial.aeval F (heckeSatakePoly α) * P⁻¹.1) * P.1 = 0 := by
      rw [h, Matrix.mul_zero, Matrix.zero_mul]
    calc
      Polynomial.aeval F (heckeSatakePoly α)
          = (P⁻¹.1 * P.1) * Polynomial.aeval F (heckeSatakePoly α) * (P⁻¹.1 * P.1) := by
            rw [P.inv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹.1 * (P.1 * Polynomial.aeval F (heckeSatakePoly α) * P⁻¹.1) * P.1 := by
            simp only [Matrix.mul_assoc]
      _ = 0 := hmul
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Every `GL_n(K)`-diagonalizable matrix has `charpoly = heckeSatakePoly α` and satisfies
`IsEichlerShimura`. -/
theorem isEichlerShimura_conj_diagonal {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (α : Fin n → K) :
    (P.1 * Matrix.diagonal α * P⁻¹.1).charpoly = heckeSatakePoly α ∧
      IsEichlerShimura (P.1 * Matrix.diagonal α * P⁻¹.1) α :=
  ⟨by rw [charpoly_conj_gl, charpoly_diagonal_eq_satake],
    (isEichlerShimura_conj_iff P (Matrix.diagonal α) α).mpr (isEichlerShimura_diagonal α)⟩

/-- Concrete vector-eigenvalue predicate `∃ v ≠ 0, F *ᵥ v = μ • v` for an `n × n` matrix `F`. -/
def IsFrobEigen {K : Type*} [CommRing K] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) K) (μ : K) : Prop :=
  ∃ v : Fin n → K, v ≠ 0 ∧ Matrix.mulVec F v = μ • v

/-- Every diagonal entry `α i` is an explicit eigenvalue of `Matrix.diagonal α`. -/
theorem isFrobEigen_diagonal {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (α : Fin n → K) (i : Fin n) : IsFrobEigen (Matrix.diagonal α) (α i) := by
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro h0
    have h1 : (Pi.single i (1 : K) : Fin n → K) i = 0 := by
      rw [h0]
      rfl
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · ext j
    rw [Matrix.diagonal_mulVec_single, mul_one, Pi.smul_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij
      simp only [Pi.single_eq_same, mul_one]
    · simp only [Pi.single_eq_of_ne hij, mul_zero]

/-- Preservation of `IsFrobEigen` under similarity conjugation `P.1 * F * P⁻¹.1` in `GL_n(K)`. -/
theorem isFrobEigen_conj_gl {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    {F : Matrix (Fin n) (Fin n) K} {μ : K} (hE : IsFrobEigen F μ) :
    IsFrobEigen (P.1 * F * P⁻¹.1) μ := by
  rcases hE with ⟨v, hv, hFv⟩
  refine ⟨Matrix.mulVec P.1 v, ?_, ?_⟩
  · intro hPv
    apply hv
    calc
      v = Matrix.mulVec (P⁻¹.1 * P.1) v := by rw [P.inv_mul, Matrix.one_mulVec]
      _ = Matrix.mulVec P⁻¹.1 (Matrix.mulVec P.1 v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hPv, Matrix.mulVec_zero]
  · calc
      Matrix.mulVec (P.1 * F * P⁻¹.1) (Matrix.mulVec P.1 v)
          = Matrix.mulVec P.1 (Matrix.mulVec F (Matrix.mulVec (P⁻¹.1 * P.1) v)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Matrix.mulVec P.1 (μ • v) := by rw [P.inv_mul, Matrix.one_mulVec, hFv]
      _ = μ • Matrix.mulVec P.1 v := Matrix.mulVec_smul P.1 μ v

/-- Over an integral domain `K`, any eigenvalue `IsFrobEigen F μ` is a root of `F.charpoly`. -/
theorem charpoly_isRoot_of_frobEigen {K : Type*} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) K} {μ : K} (hE : IsFrobEigen F μ) :
    Polynomial.IsRoot F.charpoly μ := by
  rcases hE with ⟨v, hv, hFv⟩
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  let M : Matrix (Fin n) (Fin n) K := Matrix.scalar (Fin n) μ - F
  have hMv : Matrix.mulVec M v = 0 := by
    rw [Matrix.sub_mulVec, hFv]
    ext j
    simp [Matrix.scalar_apply]
  have hAdj : Matrix.mulVec (M.adjugate * M) v = 0 := by
    rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at hAdj
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hj0 : (Matrix.mulVec (M.det • (1 : Matrix (Fin n) (Fin n) K)) v) j = 0 := by
    rw [hAdj]
    rfl
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hj0
  exact (mul_eq_zero.mp hj0).resolve_right hj

/-- Linear factor divisibility `(X - C μ) ∣ F.charpoly` for every eigenvalue `IsFrobEigen F μ`. -/
theorem linear_factor_dvd_charpoly {K : Type*} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) K} {μ : K} (hE : IsFrobEigen F μ) :
    Polynomial.X - Polynomial.C μ ∣ F.charpoly :=
  Polynomial.dvd_iff_isRoot.mpr (charpoly_isRoot_of_frobEigen hE)

/-- Pairwise distinct Satake eigenvalues over a field force `heckeSatakePoly α ∣ F.charpoly`. -/
theorem heckeSatake_dvd_charpoly {K : Type*} [Field K] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) K} {α : Fin n → K}
    (hInj : Function.Injective α) (hEig : ∀ i : Fin n, IsFrobEigen F (α i)) :
    heckeSatakePoly α ∣ F.charpoly := by
  rw [heckeSatakePoly]
  exact Finset.prod_dvd_of_coprime
    (fun i _ j _ hij => Polynomial.pairwise_coprime_X_sub_C hInj hij)
    (fun i _ => linear_factor_dvd_charpoly (hEig i))

/-- **Exact Characteristic-Polynomial Matching Theorem**: over a field `K`, if `F` satisfies
`IsEichlerShimura F α` and admits pairwise distinct eigenvalues `α i`, then
`F.charpoly = heckeSatakePoly α` and `aeval F F.charpoly = 0`. -/
theorem charpoly_eq_heckeSatake_of_eigen {K : Type*} [Field K] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) K) (α : Fin n → K)
    (hES : IsEichlerShimura F α) (hInj : Function.Injective α)
    (hEig : ∀ i : Fin n, IsFrobEigen F (α i)) :
    F.charpoly = heckeSatakePoly α ∧ Polynomial.aeval F F.charpoly = 0 := by
  have hdvd : heckeSatakePoly α ∣ F.charpoly := heckeSatake_dvd_charpoly hInj hEig
  have hchar : F.charpoly = heckeSatakePoly α := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (heckeSatakePoly_monic α) F.charpoly_monic hdvd
    rw [F.charpoly_natDegree_eq_dim, heckeSatakePoly_natDegree α, Fintype.card_fin]
  refine ⟨hchar, ?_⟩
  rw [hchar]
  exact hES

/-- Trace `∑ i, α i` and determinant `∏ i, α i` whenever `F.charpoly = heckeSatakePoly α`. -/
theorem trace_and_det_of_charpoly_satake {K : Type*} [CommRing K] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) K) (α : Fin n → K) (hchar : F.charpoly = heckeSatakePoly α) :
    Matrix.trace F = ∑ i : Fin n, α i ∧ Matrix.det F = ∏ i : Fin n, α i := by
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Matrix.trace]
    · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have htr := @Matrix.trace_eq_neg_charpoly_coeff K _ (Fin n) _ _ hne F
      rw [htr, hchar, Fintype.card_fin, heckeSatakePoly_coeff_sub_one hn α, neg_neg]
  · rw [Matrix.det_eq_sign_charpoly_coeff, hchar, Fintype.card_fin, heckeSatakePoly_coeff_zero]
    rw [← mul_assoc, ← mul_pow]
    norm_num

/-- Full Frobenius characteristic polynomial, trace, and determinant identification. -/
theorem eichler_shimura_trace_and_det {K : Type*} [Field K] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) K) (α : Fin n → K)
    (hES : IsEichlerShimura F α) (hInj : Function.Injective α)
    (hEig : ∀ i : Fin n, IsFrobEigen F (α i)) :
    F.charpoly = heckeSatakePoly α ∧
      Matrix.trace F = ∑ i : Fin n, α i ∧
      Matrix.det F = ∏ i : Fin n, α i := by
  have hchar := (charpoly_eq_heckeSatake_of_eigen F α hES hInj hEig).1
  exact ⟨hchar, (trace_and_det_of_charpoly_satake F α hchar).1,
    (trace_and_det_of_charpoly_satake F α hchar).2⟩

/-! ## Section 4. Pure Weil-Number Eigenvalues and Ramanujan--Petersson Bound -/

/-- Archimedean complex norm-squared `(re i) ^ 2 + (im i) ^ 2` of the `i`-th Satake eigenvalue. -/
def weilNormSq {n : ℕ} (re im : Fin n → ℝ) (i : Fin n) : ℝ := (re i) ^ 2 + (im i) ^ 2

/-- Nonnegativity `0 ≤ weilNormSq re im i` of every archimedean norm-squared coordinate. -/
theorem weilNormSq_nonneg {n : ℕ} (re im : Fin n → ℝ) (i : Fin n) : 0 ≤ weilNormSq re im i := by
  rw [weilNormSq]
  positivity

/-- Vanishing characterization `weilNormSq re im i = 0 ↔ re i = 0 ∧ im i = 0`. -/
theorem weilNormSq_eq_zero_iff {n : ℕ} (re im : Fin n → ℝ) (i : Fin n) :
    weilNormSq re im i = 0 ↔ re i = 0 ∧ im i = 0 := by
  rw [weilNormSq]
  refine ⟨fun h => ?_, fun ⟨hre, him⟩ => ?_⟩
  · have h1 : (re i) ^ 2 ≤ 0 := by linarith [sq_nonneg (im i)]
    have h2 : (im i) ^ 2 ≤ 0 := by linarith [sq_nonneg (re i)]
    exact ⟨sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg (re i))),
      sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg (im i)))⟩
  · rw [hre, him]
    norm_num

/-- Complex-conjugation invariance `weilNormSq re (-im) i = weilNormSq re im i`. -/
theorem weilNormSq_neg_im {n : ℕ} (re im : Fin n → ℝ) (i : Fin n) :
    weilNormSq re (-im) i = weilNormSq re im i := by
  rw [weilNormSq, weilNormSq, Pi.neg_apply, neg_sq]

/-- Brahmagupta--Fibonacci multiplicativity of `weilNormSq` under complex multiplication. -/
theorem weilNormSq_mul_complex {n : ℕ} (re₁ im₁ re₂ im₂ : Fin n → ℝ) (i : Fin n) :
    weilNormSq (fun j => re₁ j * re₂ j - im₁ j * im₂ j)
      (fun j => re₁ j * im₂ j + im₁ j * re₂ j) i =
      weilNormSq re₁ im₁ i * weilNormSq re₂ im₂ i := by
  rw [weilNormSq, weilNormSq, weilNormSq]
  ring

/-- Pure Weil weight condition `|α_i|^2 = q_w ^ tateShiftExp X` for all `i : Fin n`. -/
def IsPureWeil (X : SimplePelShimura) {n : ℕ} (re im : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, weilNormSq re im i = (X.goodNorm : ℝ) ^ tateShiftExp X

/-- At `X.weightShift = 0`, `IsPureWeil X re im` asserts `weilNormSq = q_w ^ (X.rank - 1)`. -/
theorem isPureWeil_weight_zero (X : SimplePelShimura) {n : ℕ} (re im : Fin n → ℝ)
    (hw : X.weightShift = 0) :
    IsPureWeil X re im ↔ ∀ i : Fin n, weilNormSq re im i = (X.goodNorm : ℝ) ^ (X.rank - 1) := by
  have ht : tateShiftExp X = (X.rank - 1) + 2 * X.weightShift := rfl
  simp only [IsPureWeil, ht, hw, mul_zero, add_zero]

/-- Strict lower bound `1 < (X.goodNorm : ℝ) ^ tateShiftExp X` when `IsSimpleAnisotropic X`. -/
theorem one_lt_tateShift_pow {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    1 < (X.goodNorm : ℝ) ^ tateShiftExp X := by
  have hq : (1 : ℝ) < (X.goodNorm : ℝ) := by exact_mod_cast one_lt_goodNorm hX
  have hd : 1 ≤ shimuraDim X := one_le_shimuraDim hX
  have ht : tateShiftExp X = shimuraDim X + 2 * X.weightShift := rfl
  exact one_lt_pow₀ hq (by omega)

/-- Root-of-unity exclusion `1 < weilNormSq re im i` and `weilNormSq re im i ≠ 1`. -/
theorem weilNormSq_ne_one_of_pure {X : SimplePelShimura} (hX : IsSimpleAnisotropic X)
    {n : ℕ} {re im : Fin n → ℝ} (hW : IsPureWeil X re im) (i : Fin n) :
    1 < weilNormSq re im i ∧ weilNormSq re im i ≠ 1 := by
  have hgt : 1 < weilNormSq re im i := by
    rw [hW i]
    exact one_lt_tateShift_pow hX
  exact ⟨hgt, ne_of_gt hgt⟩

/-- Strict nonvanishing `(re i, im i) ≠ (0, 0)` of every pure Weil eigenvalue coordinate pair. -/
theorem weil_pair_ne_zero_of_pure {X : SimplePelShimura} (hX : IsSimpleAnisotropic X)
    {n : ℕ} {re im : Fin n → ℝ} (hW : IsPureWeil X re im) (i : Fin n) :
    (re i, im i) ≠ (0, 0) := by
  intro h0
  have hz : weilNormSq re im i = 0 :=
    (weilNormSq_eq_zero_iff re im i).mpr ⟨congr_arg Prod.fst h0, congr_arg Prod.snd h0⟩
  linarith [(weilNormSq_ne_one_of_pure hX hW i).1]

/-- Complex conjugation `(re, -im)` preserves `IsPureWeil X`. -/
theorem isPureWeil_conj {X : SimplePelShimura} {n : ℕ} {re im : Fin n → ℝ}
    (hW : IsPureWeil X re im) : IsPureWeil X re (-im) := fun i => by
  rw [weilNormSq_neg_im]
  exact hW i

/-- Nonzero real Tate multiplier unit `(X.goodNorm : ℝ) ^ tateShiftExp X ∈ ℝˣ`. -/
noncomputable def realTateUnit (X : SimplePelShimura) (hX : IsSimpleAnisotropic X) : ℝˣ :=
  Units.mk0 ((X.goodNorm : ℝ) ^ tateShiftExp X) (by linarith [one_lt_tateShift_pow hX])

/-- Real part `((realTateUnit X hX)⁻¹ : ℝ) * re i` of the guarded complex inverse `α_i⁻¹`. -/
noncomputable def weilInvRe (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    {n : ℕ} (re : Fin n → ℝ) (i : Fin n) : ℝ :=
  (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) * re i

/-- Imaginary part `-(((realTateUnit X hX)⁻¹ : ℝ) * im i)` of the guarded inverse `α_i⁻¹`. -/
noncomputable def weilInvIm (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    {n : ℕ} (im : Fin n → ℝ) (i : Fin n) : ℝ :=
  -((((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) * im i)

/-- Guarded quotient formulas `weilInvRe = re i / q_w^d` and `weilInvIm = -im i / q_w^d`. -/
theorem weilInv_eq_div (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    {n : ℕ} (re im : Fin n → ℝ) (i : Fin n) :
    weilInvRe X hX re i = re i / ((X.goodNorm : ℝ) ^ tateShiftExp X) ∧
      weilInvIm X hX im i = -im i / ((X.goodNorm : ℝ) ^ tateShiftExp X) := by
  have hinv : (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) = ((X.goodNorm : ℝ) ^ tateShiftExp X)⁻¹ := by
    rw [Units.val_inv_eq_inv_val]
    rfl
  exact ⟨by rw [weilInvRe, hinv, div_eq_mul_inv, mul_comm],
    by rw [weilInvIm, hinv, neg_div, div_eq_mul_inv, mul_comm]⟩

/-- Complex multiplicative inverse law `α_i * (weilInvRe, weilInvIm) = (1, 0)` and reciprocal
norm-squared `(q_w^d)⁻¹` under `IsPureWeil X re im`. -/
theorem weil_mul_inv_reciprocity (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    {n : ℕ} {re im : Fin n → ℝ} (hW : IsPureWeil X re im) (i : Fin n) :
    re i * weilInvRe X hX re i - im i * weilInvIm X hX im i = 1 ∧
      re i * weilInvIm X hX im i + im i * weilInvRe X hX re i = 0 ∧
      weilNormSq (weilInvRe X hX re) (weilInvIm X hX im) i =
        (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) := by
  have hUnit : (realTateUnit X hX : ℝ) * (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) = 1 :=
    Units.mul_inv (realTateUnit X hX)
  have hNorm : (re i) ^ 2 + (im i) ^ 2 = (realTateUnit X hX : ℝ) := hW i
  refine ⟨?_, ?_, ?_⟩
  · rw [weilInvRe, weilInvIm]
    calc
      re i * ((((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) * re i) -
          im i * (-((((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) * im i))
          = ((re i) ^ 2 + (im i) ^ 2) * (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) := by ring
      _ = (realTateUnit X hX : ℝ) * (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) := by rw [hNorm]
      _ = 1 := hUnit
  · rw [weilInvRe, weilInvIm]
    ring
  · rw [weilNormSq, weilInvRe, weilInvIm]
    calc
      ((((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) * re i) ^ 2 +
          (-((((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) * im i)) ^ 2
          = (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) *
              (((re i) ^ 2 + (im i) ^ 2) * (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ)) := by ring
      _ = (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) *
              ((realTateUnit X hX : ℝ) * (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ)) := by rw [hNorm]
      _ = (((realTateUnit X hX)⁻¹ : ℝˣ) : ℝ) := by rw [hUnit, mul_one]

/-- Tate-rescaled conjugate-inverse `(q_w^d * weilInvRe, q_w^d * weilInvIm)` preserves
`IsPureWeil X`, realizing archimedean purity of `r^\vee ⊗ ε_ℓ^{1-n}`. -/
theorem isPureWeil_tate_rescaled_inv (X : SimplePelShimura) (hX : IsSimpleAnisotropic X)
    {n : ℕ} {re im : Fin n → ℝ} (hW : IsPureWeil X re im) :
    IsPureWeil X
      (fun i => (realTateUnit X hX : ℝ) * weilInvRe X hX re i)
      (fun i => (realTateUnit X hX : ℝ) * weilInvIm X hX im i) := by
  intro i
  have hUnit := Units.mul_inv (realTateUnit X hX)
  have hre : (realTateUnit X hX : ℝ) * weilInvRe X hX re i = re i := by
    rw [weilInvRe, ← mul_assoc, hUnit, one_mul]
  have him : (realTateUnit X hX : ℝ) * weilInvIm X hX im i = -im i := by
    rw [weilInvIm, mul_neg, ← mul_assoc, hUnit, one_mul]
  rw [weilNormSq, hre, him, neg_sq]
  exact hW i

private theorem lagrange_real_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    2 * ((n : ℝ) * ∑ i : Fin n, (f i) ^ 2 - (∑ i : Fin n, f i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 := by
  have hexp : ∀ i j : Fin n, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - (2 * f i) * f j :=
    fun i j => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ _ : Fin n, (f i) ^ 2 = (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h2 : ∑ _ : Fin n, ∑ j : Fin n, (f j) ^ 2 = (n : ℝ) * ∑ j : Fin n, (f j) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (2 * f i) * f j = 2 * (∑ i : Fin n, f i) ^ 2 := by
    rw [← Finset.sum_mul_sum, ← Finset.mul_sum, sq]
    ring
  rw [h1, h2, h3]
  ring

/-- Two-component complex Lagrange identity for the Cauchy--Schwarz trace deficit. -/
theorem lagrange_complex_sum_sq {n : ℕ} (re im : Fin n → ℝ) :
    2 * ((n : ℝ) * ∑ i : Fin n, weilNormSq re im i -
        ((∑ i : Fin n, re i) ^ 2 + (∑ i : Fin n, im i) ^ 2)) =
      ∑ i : Fin n, ∑ j : Fin n, ((re i - re j) ^ 2 + (im i - im j) ^ 2) := by
  have hre := lagrange_real_sum_sq re
  have him := lagrange_real_sum_sq im
  have hsum : ∑ i : Fin n, weilNormSq re im i =
      (∑ i : Fin n, (re i) ^ 2) + ∑ i : Fin n, (im i) ^ 2 := by
    simp only [weilNormSq, Finset.sum_add_distrib]
  have hpair : ∑ i : Fin n, ∑ j : Fin n, ((re i - re j) ^ 2 + (im i - im j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, (re i - re j) ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, (im i - im j) ^ 2 := by
    simp only [Finset.sum_add_distrib]
  rw [hsum, hpair]
  linarith

/-- Complex Frobenius trace Cauchy--Schwarz inequality `(∑ re_i)^2 + (∑ im_i)^2 ≤ n * ∑ |α_i|^2`. -/
theorem frob_trace_cauchy_schwarz {n : ℕ} (re im : Fin n → ℝ) :
    (∑ i : Fin n, re i) ^ 2 + (∑ i : Fin n, im i) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, weilNormSq re im i := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((re i - re j) ^ 2 + (im i - im j) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  linarith [lagrange_complex_sum_sq re im]

/-- **Ramanujan--Petersson Frobenius Trace Bound**: `(∑ re_i)^2 + (∑ im_i)^2 ≤ n^2 * q_w^d`. -/
theorem ramanujan_petersson_trace_bound (X : SimplePelShimura) {n : ℕ}
    {re im : Fin n → ℝ} (hW : IsPureWeil X re im) :
    (∑ i : Fin n, re i) ^ 2 + (∑ i : Fin n, im i) ^ 2 ≤
      (n : ℝ) ^ 2 * (X.goodNorm : ℝ) ^ tateShiftExp X := by
  have hcs := frob_trace_cauchy_schwarz re im
  have hsum : ∑ i : Fin n, weilNormSq re im i =
      (n : ℝ) * (X.goodNorm : ℝ) ^ tateShiftExp X := by
    rw [funext hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hcs
  linarith [show (n : ℝ) * ((n : ℝ) * (X.goodNorm : ℝ) ^ tateShiftExp X) =
    (n : ℝ) ^ 2 * (X.goodNorm : ℝ) ^ tateShiftExp X by ring]

/-- Real-part Hasse--Weil projection `(∑ re_i)^2 ≤ n^2 * q_w ^ tateShiftExp X`. -/
theorem ramanujan_petersson_re_bound (X : SimplePelShimura) {n : ℕ}
    {re im : Fin n → ℝ} (hW : IsPureWeil X re im) :
    (∑ i : Fin n, re i) ^ 2 ≤ (n : ℝ) ^ 2 * (X.goodNorm : ℝ) ^ tateShiftExp X := by
  linarith [ramanujan_petersson_trace_bound X hW, sq_nonneg (∑ i : Fin n, im i)]

/-- Scalar rigidity of the Ramanujan--Petersson bound: equality holds iff all eigenvalues agree. -/
theorem ramanujan_petersson_eq_iff (X : SimplePelShimura) {n : ℕ}
    {re im : Fin n → ℝ} (hW : IsPureWeil X re im) :
    (∑ i : Fin n, re i) ^ 2 + (∑ i : Fin n, im i) ^ 2 =
        (n : ℝ) ^ 2 * (X.goodNorm : ℝ) ^ tateShiftExp X ↔
      ∀ i j : Fin n, re i = re j ∧ im i = im j := by
  have hsum : ∑ i : Fin n, weilNormSq re im i =
      (n : ℝ) * (X.goodNorm : ℝ) ^ tateShiftExp X := by
    rw [funext hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlag := lagrange_complex_sum_sq re im
  rw [hsum] at hlag
  constructor
  · intro heq i j
    have hzero : ∑ a : Fin n, ∑ b : Fin n, ((re a - re b) ^ 2 + (im a - im b) ^ 2) = 0 := by
      linarith
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => by positivity))).mp hzero
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by positivity)).mp
      (houter i (Finset.mem_univ i))
    have hij := hinner j (Finset.mem_univ j)
    have h1 : (re i - re j) ^ 2 ≤ 0 := by linarith [sq_nonneg (im i - im j)]
    have h2 : (im i - im j) ^ 2 ≤ 0 := by linarith [sq_nonneg (re i - re j)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg (re i - re j)))),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg (im i - im j))))⟩
  · intro hall
    have hzero : ∑ a : Fin n, ∑ b : Fin n, ((re a - re b) ^ 2 + (im a - im b) ^ 2) = 0 :=
      Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
        rw [(hall a b).1, (hall a b).2]
        norm_num))
    linarith

/-! ## Section 5. Ground Modular/CM Realizations and Sharpness Counterexamples -/

private theorem mat_eq_fin_two {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Ground Witness 1: rank-`2`, trivial-shift (`weightShift = 0`) elliptic CM Shimura curve over
an imaginary quadratic field (`realDeg = 1`) at level `7`, `3`-adic sheaf, and `q_w = 5`. -/
def ellipticCmShimura : SimplePelShimura where
  rank := 2
  realDeg := 1
  levelNorm := 7
  ellPrime := 3
  goodNorm := 5
  weightShift := 0

/-- Signature and level field readouts of `ellipticCmShimura`. -/
theorem ellipticCmShimura_pel_fields :
    ellipticCmShimura.rank = 2 ∧ ellipticCmShimura.realDeg = 1 ∧
      ellipticCmShimura.levelNorm = 7 := ⟨rfl, rfl, rfl⟩

/-- Prime, norm, and weight-shift field readouts of `ellipticCmShimura`. -/
theorem ellipticCmShimura_prime_fields :
    ellipticCmShimura.ellPrime = 3 ∧ ellipticCmShimura.goodNorm = 5 ∧
      ellipticCmShimura.weightShift = 0 := ⟨rfl, rfl, rfl⟩

/-- Anisotropy, unramified good place, `tateShiftExp = 1`, and `divAlgDim = 4` for Witness 1. -/
theorem ellipticCmShimura_anisotropic :
    IsSimpleAnisotropic ellipticCmShimura ∧ IsUnramifiedGoodPlace ellipticCmShimura ∧
      tateShiftExp ellipticCmShimura = 1 ∧ divAlgDim ellipticCmShimura = 4 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, rfl, rfl⟩

/-- Rational `2 × 2` CM Frobenius matrix realizing `1 ± 2i` (`X^2 - 2 X + 5`) at `q_w = 5`. -/
def ellipticCmFrob : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of ![![1, -2], ![2, 1]]
  inv := Matrix.of ![![1 / 5, 2 / 5], ![-2 / 5, 1 / 5]]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num

/-- Real parts `![1, 1]` of the Gaussian CM Weil conjugate pair `1 ± 2i` at `q_w = 5`. -/
def ellipticCmRe : Fin 2 → ℝ := ![1, 1]

/-- Imaginary parts `![2, -2]` of the Gaussian CM Weil conjugate pair `1 ± 2i` at `q_w = 5`. -/
def ellipticCmIm : Fin 2 → ℝ := ![2, -2]

/-- Exact polarized self-duality, pure Weil norm `5`, and trace square `4` for Witness 1. -/
theorem ellipticCm_polarized_and_pure :
    shimuraDual ellipticCmShimura ellipticCmShimura_anisotropic.1 1 ellipticCmFrob =
      ellipticCmFrob.1 ∧
      IsPureWeil ellipticCmShimura ellipticCmRe ellipticCmIm ∧
      (∑ i : Fin 2, ellipticCmRe i) ^ 2 + (∑ i : Fin 2, ellipticCmIm i) ^ 2 = 4 := by
  refine ⟨?_, ?_, by norm_num [Fin.sum_univ_two, ellipticCmRe, ellipticCmIm]⟩
  · rw [shimuraDual, polarizedDual, tateCycloUnit_coe]
    change ((5 : ℚ) ^ 1) • ((1 : Matrix (Fin 2) (Fin 2) ℚ) *
      (Matrix.of ![![(1 / 5 : ℚ), 2 / 5], ![-2 / 5, 1 / 5]])ᵀ * 1) = Matrix.of ![![1, -2], ![2, 1]]
    rw [Matrix.one_mul, Matrix.mul_one]
    exact mat_eq_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro i
    change weilNormSq ellipticCmRe ellipticCmIm i = (5 : ℝ) ^ (1 : ℕ)
    fin_cases i
    · norm_num [weilNormSq, ellipticCmRe, ellipticCmIm]
    · norm_num [weilNormSq, ellipticCmRe, ellipticCmIm]

/-- Ground Witness 2: rank-`3` unitary Picard CM Shimura surface over a real quadratic base
(`realDeg = 2`) at tame level `11`, `7`-adic sheaf, and split prime of norm `q_w = 5`. -/
def unitaryThreeShimura : SimplePelShimura where
  rank := 3
  realDeg := 2
  levelNorm := 11
  ellPrime := 7
  goodNorm := 5
  weightShift := 0

/-- Signature and level field readouts of `unitaryThreeShimura`. -/
theorem unitaryThreeShimura_fields :
    unitaryThreeShimura.rank = 3 ∧ unitaryThreeShimura.realDeg = 2 ∧
      unitaryThreeShimura.levelNorm = 11 := ⟨rfl, rfl, rfl⟩

/-- Prime, norm, weight-shift, and anisotropy verification for `unitaryThreeShimura`. -/
theorem unitaryThreeShimura_anisotropic :
    unitaryThreeShimura.ellPrime = 7 ∧ unitaryThreeShimura.goodNorm = 5 ∧
      unitaryThreeShimura.weightShift = 0 ∧ IsSimpleAnisotropic unitaryThreeShimura :=
  ⟨rfl, rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Block-CM Frobenius matrix in `GL_3(ℚ)` at `q_w = 5` with Tate multiplier `q_w^2 = 25`. -/
def unitaryThreeFrob : Matrix.GeneralLinearGroup (Fin 3) ℚ where
  val := Matrix.of ![![3, -4, 0], ![4, 3, 0], ![0, 0, 5]]
  inv := Matrix.of ![![3 / 25, 4 / 25, 0], ![-4 / 25, 3 / 25, 0], ![0, 0, 1 / 5]]
  val_inv := by
    rw [Matrix.mul_fin_three, Matrix.one_fin_three]
    norm_num
  inv_val := by
    rw [Matrix.mul_fin_three, Matrix.one_fin_three]
    norm_num

/-- Real parts `![3, 3, 5]` of the rank-`3` unitary CM Weil eigenvalues `(3 + 4i, 3 - 4i, 5)`. -/
def unitaryThreeRe : Fin 3 → ℝ := ![3, 3, 5]

/-- Imaginary parts `![4, -4, 0]` of the rank-`3` unitary CM Weil eigenvalues. -/
def unitaryThreeIm : Fin 3 → ℝ := ![4, -4, 0]

/-- Polarized self-duality, unramified good place, and pure Weil norm `25` for Witness 2. -/
theorem unitaryThree_polarized_and_pure :
    IsUnramifiedGoodPlace unitaryThreeShimura ∧
      shimuraDual unitaryThreeShimura unitaryThreeShimura_anisotropic.2.2.2 1 unitaryThreeFrob =
        unitaryThreeFrob.1 ∧
      IsPureWeil unitaryThreeShimura unitaryThreeRe unitaryThreeIm := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · rw [shimuraDual, polarizedDual, tateCycloUnit_coe]
    change ((5 : ℚ) ^ 2) • ((1 : Matrix (Fin 3) (Fin 3) ℚ) *
      (Matrix.of ![![(3 / 25 : ℚ), 4 / 25, 0], ![-4 / 25, 3 / 25, 0], ![0, 0, 1 / 5]])ᵀ * 1) =
      Matrix.of ![![3, -4, 0], ![4, 3, 0], ![0, 0, 5]]
    rw [Matrix.one_mul, Matrix.mul_one]
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num
      · norm_num
      · norm_num
    · fin_cases j
      · norm_num
      · norm_num
      · norm_num
    · fin_cases j
      · norm_num
      · norm_num
      · norm_num
  · intro i
    change weilNormSq unitaryThreeRe unitaryThreeIm i = (5 : ℝ) ^ (2 : ℕ)
    fin_cases i
    · norm_num [weilNormSq, unitaryThreeRe, unitaryThreeIm]
    · norm_num [weilNormSq, unitaryThreeRe, unitaryThreeIm]
    · norm_num [weilNormSq, unitaryThreeRe, unitaryThreeIm]

/-- Ground Witness 3: shifted cocharacter weight `weightShift = 1` over a totally real cubic base
(`realDeg = 3`) at level `5`, `11`-adic sheaf, and `q_w = 13`. -/
def shiftedCmShimura : SimplePelShimura where
  rank := 2
  realDeg := 3
  levelNorm := 5
  ellPrime := 11
  goodNorm := 13
  weightShift := 1

/-- Field readouts `(2, 3, 5)` of `shiftedCmShimura`. -/
theorem shiftedCmShimura_pel_fields :
    shiftedCmShimura.rank = 2 ∧ shiftedCmShimura.realDeg = 3 ∧
      shiftedCmShimura.levelNorm = 5 := ⟨rfl, rfl, rfl⟩

/-- Prime, norm, weight-shift, and anisotropy verification for `shiftedCmShimura`. -/
theorem shiftedCmShimura_anisotropic :
    shiftedCmShimura.ellPrime = 11 ∧ shiftedCmShimura.goodNorm = 13 ∧
      shiftedCmShimura.weightShift = 1 ∧ IsSimpleAnisotropic shiftedCmShimura :=
  ⟨rfl, rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Shifted CM Frobenius matrix in `GL_2(ℚ)` of norm `13^3 = 2197` realizing `13 (3 ± 2i)`. -/
def shiftedCmFrob : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of ![![39, -26], ![26, 39]]
  inv := Matrix.of ![![39 / 2197, 26 / 2197], ![-26 / 2197, 39 / 2197]]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num

/-- Real parts `![39, 39]` of the shifted CM Weil eigenvalues `39 ± 26i`. -/
def shiftedCmRe : Fin 2 → ℝ := ![39, 39]

/-- Imaginary parts `![26, -26]` of the shifted CM Weil eigenvalues `39 ± 26i`. -/
def shiftedCmIm : Fin 2 → ℝ := ![26, -26]

/-- Polarized self-duality and pure Weil norm `39^2 + 26^2 = 2197 = 13^3` for Witness 3. -/
theorem shiftedCm_polarized_and_pure :
    IsUnramifiedGoodPlace shiftedCmShimura ∧
      shimuraDual shiftedCmShimura shiftedCmShimura_anisotropic.2.2.2 1 shiftedCmFrob =
        shiftedCmFrob.1 ∧
      IsPureWeil shiftedCmShimura shiftedCmRe shiftedCmIm := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · rw [shimuraDual, polarizedDual, tateCycloUnit_coe]
    change ((13 : ℚ) ^ 3) • ((1 : Matrix (Fin 2) (Fin 2) ℚ) *
      (Matrix.of ![![(39 / 2197 : ℚ), 26 / 2197], ![-26 / 2197, 39 / 2197]])ᵀ * 1) =
      Matrix.of ![![39, -26], ![26, 39]]
    rw [Matrix.one_mul, Matrix.mul_one]
    exact mat_eq_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro i
    change weilNormSq shiftedCmRe shiftedCmIm i = (13 : ℝ) ^ (3 : ℕ)
    fin_cases i
    · norm_num [weilNormSq, shiftedCmRe, shiftedCmIm]
    · norm_num [weilNormSq, shiftedCmRe, shiftedCmIm]

/-- Sharpness Counterexample (a): unpolarized diagonal Frobenius `diag(2, 3) ∈ GL_2(ℚ)`. -/
def nonPolarFrob : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  diagUnitsGL ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]

/-- Matrix entries, trace `5`, and inverse trace `5 / 6` of `nonPolarFrob`. -/
theorem nonPolarFrob_val_and_trace :
    nonPolarFrob.1 = Matrix.diagonal ![(2 : ℚ), 3] ∧
      Matrix.trace nonPolarFrob.1 = 5 ∧
      Matrix.trace nonPolarFrob⁻¹.1 = 5 / 6 := by
  refine ⟨mat_eq_fin_two rfl rfl rfl rfl, ?_, ?_⟩
  · rw [Matrix.trace, Fin.sum_univ_two]
    norm_num [nonPolarFrob, diagUnitsGL]
  · rw [Matrix.trace, Fin.sum_univ_two]
    norm_num [nonPolarFrob, diagUnitsGL]

/-- Failure of `IsPolarizedSatake` and universal failure of conjugate-self-dual trace matching
`tr(shimuraDual J nonPolarFrob) ≠ tr(nonPolarFrob)` across ALL `J ∈ GL_2(ℚ)`. -/
theorem nonPolarFrob_breaks_trace_duality :
    ¬ IsPolarizedSatake ellipticCmShimura ![(2 : ℚ), 3] ![(2 : ℚ), 3] ∧
      ∀ J : Matrix.GeneralLinearGroup (Fin 2) ℚ,
        Matrix.trace (shimuraDual ellipticCmShimura ellipticCmShimura_anisotropic.1
          J nonPolarFrob) ≠ Matrix.trace nonPolarFrob.1 := by
  refine ⟨?_, ?_⟩
  · intro hP
    have h0 : (![(2 : ℚ), 3] : Fin 2 → ℚ) 0 * (![(2 : ℚ), 3] : Fin 2 → ℚ) 0 = (5 : ℚ) ^ (1 : ℕ) :=
      hP 0
    norm_num at h0
  · intro J htr
    rw [trace_shimuraDual, nonPolarFrob_val_and_trace.2.2, nonPolarFrob_val_and_trace.2.1] at htr
    change (5 : ℚ) ^ (1 : ℕ) * (5 / 6) = 5 at htr
    norm_num at htr

/-- Bad-place Shimura witness at `q_w = 5` dividing `levelNorm = 5`. -/
def badIwahoriShimura : SimplePelShimura where
  rank := 2
  realDeg := 1
  levelNorm := 5
  ellPrime := 3
  goodNorm := 5
  weightShift := 0

/-- Six-field readouts and anisotropy of `badIwahoriShimura` (first half). -/
theorem badIwahoriShimura_pel_fields :
    badIwahoriShimura.rank = 2 ∧ badIwahoriShimura.realDeg = 1 ∧
      badIwahoriShimura.levelNorm = 5 := ⟨rfl, rfl, rfl⟩

/-- Prime, norm, weight-shift, and anisotropy of `badIwahoriShimura` (second half). -/
theorem badIwahoriShimura_anisotropic :
    badIwahoriShimura.ellPrime = 3 ∧ badIwahoriShimura.goodNorm = 5 ∧
      badIwahoriShimura.weightShift = 0 ∧ IsSimpleAnisotropic badIwahoriShimura :=
  ⟨rfl, rfl, rfl, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Verification that `badIwahoriShimura` fails `IsUnramifiedGoodPlace` since `5 ∣ levelNorm`. -/
theorem badIwahoriShimura_ramified : ¬ IsUnramifiedGoodPlace badIwahoriShimura := by
  intro hU
  exact absurd (coprime_goodNorm_factors hU).1 (by decide)

/-- Sharpness Counterexample (b): upper-triangular Iwahori monodromy matrix at a bad place. -/
def iwahoriJordanMat (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![q, 1], ![0, 1]]

/-- For every `q ≥ 2`, `iwahoriJordanMat q` satisfies `IsEichlerShimura` yet fails `IsPureWeil`
for ALL `SimplePelShimura` data and carries nonzero square-zero monodromy `N ≠ 0`, `N^2 = 0`. -/
theorem iwahoriJordanMat_monodromy {q : ℝ} (hq : 2 ≤ q) :
    IsEichlerShimura (iwahoriJordanMat q) ![q, 1] ∧
      (∀ X : SimplePelShimura, ¬ IsPureWeil X ![q, 1] ![0, 0]) ∧
      iwahoriJordanMat q - Matrix.diagonal ![q, 1] ≠ 0 ∧
      (iwahoriJordanMat q - Matrix.diagonal ![q, 1]) ^ 2 = 0 := by
  have hdiff : iwahoriJordanMat q - Matrix.diagonal ![q, 1] =
      Matrix.of ![![(0 : ℝ), 1], ![0, 0]] :=
    mat_eq_fin_two (by simp [iwahoriJordanMat]) (by simp [iwahoriJordanMat])
      (by simp [iwahoriJordanMat]) (by simp [iwahoriJordanMat])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsEichlerShimura, heckeSatakePoly_rank_two]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [sq, iwahoriJordanMat, Algebra.algebraMap_eq_smul_one, Matrix.mul_fin_two]
    refine mat_eq_fin_two ?_
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · intro X hW
    have h0 := hW 0
    have h1 := hW 1
    simp only [weilNormSq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    nlinarith
  · rw [hdiff]
    intro hzero
    have h01 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
      rw [hzero]
      rfl
    norm_num at h01
  · rw [hdiff, sq, Matrix.mul_fin_two]
    exact mat_eq_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Sharpness Counterexample (c): real coordinates `![1, q]` of the untempered Eisenstein tuple. -/
def eisensteinRe (q : ℝ) : Fin 2 → ℝ := ![1, q]

/-- Vanishing imaginary coordinates `![0, 0]` of the untempered Arthur/Eisenstein parameter. -/
def eisensteinIm : Fin 2 → ℝ := ![0, 0]

/-- For every anisotropic `SimplePelShimura`, the untempered Arthur/Eisenstein tuple
`(1, q_w ^ tateShiftExp X)` satisfies `IsPolarizedSatake` yet strictly violates the
Ramanujan--Petersson Frobenius trace bound `4 * q_w ^ d < (1 + q_w ^ d)^2`. -/
theorem eisenstein_violates_trace_bound (X : SimplePelShimura) (hX : IsSimpleAnisotropic X) :
    IsPolarizedSatake X
      (eisensteinRe ((X.goodNorm : ℝ) ^ tateShiftExp X))
      ![(X.goodNorm : ℝ) ^ tateShiftExp X, 1] ∧
      (2 : ℝ) ^ 2 * (X.goodNorm : ℝ) ^ tateShiftExp X <
        (∑ i : Fin 2, eisensteinRe ((X.goodNorm : ℝ) ^ tateShiftExp X) i) ^ 2 +
          (∑ i : Fin 2, eisensteinIm i) ^ 2 ∧
      ¬ IsPureWeil X (eisensteinRe ((X.goodNorm : ℝ) ^ tateShiftExp X)) eisensteinIm := by
  have hQ : 1 < (X.goodNorm : ℝ) ^ tateShiftExp X := one_lt_tateShift_pow hX
  have hStrict :
      (2 : ℝ) ^ 2 * (X.goodNorm : ℝ) ^ tateShiftExp X <
        (∑ i : Fin 2, eisensteinRe ((X.goodNorm : ℝ) ^ tateShiftExp X) i) ^ 2 +
          (∑ i : Fin 2, eisensteinIm i) ^ 2 := by
    simp only [Fin.sum_univ_two, eisensteinRe, eisensteinIm, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpos : 0 < ((X.goodNorm : ℝ) ^ tateShiftExp X - 1) ^ 2 := by
      have hsub : 0 < (X.goodNorm : ℝ) ^ tateShiftExp X - 1 := by linarith
      positivity
    nlinarith
  refine ⟨?_, hStrict, ?_⟩
  · intro i
    fin_cases i
    · simp [eisensteinRe]
    · simp [eisensteinRe]
  · intro hPure
    have hrp := ramanujan_petersson_trace_bound X hPure
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast] at hrp
    linarith

end NumberTheory.GaloisRepresentations.EichlerShimuraCm
