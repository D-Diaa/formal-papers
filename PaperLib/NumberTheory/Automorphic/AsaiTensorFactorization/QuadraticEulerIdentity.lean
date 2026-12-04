module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Quadratic Determinant Factorization, Twisted Asai Operators, and Inert Local Euler Factors

Unconditional algebraic, formal-power-series, and complex-analytic theory of the quadratic
sign-split reverse characteristic polynomial identity
$$\det(I - X T)\det(I + X T) = \det(I - X^2 T^2)$$
over an arbitrary commutative ring `C`, its specialization to Goldberg's twisted transpose Asai
operator $T_{A, B}(M) = A M^{\mathsf{T}} B^{\mathsf{T}}$ whose operator square is the Kronecker
Rankin--Selberg operator $(A B) \otimes (B A)$, twisted $(\mathrm{GL}_n \times \mathrm{GL}_n)$-
conjugation invariance on the non-neutral $L$-group coset, and local complex Euler factorizations
at unramified inert places $q_E = q^2 > 1$ of a quadratic extension $E/F$ (Cartier 1979 and
Goldberg 1994, §§3--5).

## Main declarations

- **Universal reverse characteristic polynomial and quadratic sign-split identity**:
  `AsaiTensorFactorization.QuadraticEulerIdentity.revCharPoly`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.revCharPoly_mul_comm`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.revCharPoly_conj_generalLinearGroup`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.revCharPoly_mul_neg`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.eulerSeriesUnit`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.eulerSeriesUnit_mul_neg`.
- **Twisted Asai operator and exact Kronecker square**:
  `AsaiTensorFactorization.QuadraticEulerIdentity.twistedAsaiEnd`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.twistedAsaiOp`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.twistedAsaiOp_mul_self`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.revCharPoly_twistedAsaiOp_mul_neg`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.kroneckerGL`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.twistedAsaiOp_twistedConj`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.revCharPoly_twistedAsaiOp_fin_two`.
- **Inert-place complex uniformizer parameters and local Euler factorization**:
  `AsaiTensorFactorization.QuadraticEulerIdentity.inertParam`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.quadInertParam`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.quadInertParam_eq_sq`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.invLocalEuler`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.localEuler`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.invLocalEuler_asai_factorization`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.localEuler_asai_factorization`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.localEuler_twistedAsaiOp_diagonal_ne_zero`.
- **Concrete witnesses ($n = 1, 2, 3$) and split-place sharpness counterexamples**:
  `AsaiTensorFactorization.QuadraticEulerIdentity.witnessA2`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.witnessB2`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.witnessA3`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.witnessB3`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.revCharPoly_witness2_asai_factorization_int`,
  `AsaiTensorFactorization.QuadraticEulerIdentity.localEuler_unsquared_ne_asai_product_q3_s1`.
-/

@[expose] public section

namespace AsaiTensorFactorization.QuadraticEulerIdentity

open scoped Polynomial

/-! ### Reverse characteristic polynomial and structural functoriality -/

section ReverseCharMatrix

variable {C : Type*} [CommRing C] {ι : Type*} [DecidableEq ι]

/-- The linear matrix pencil $I - X T \in M_\iota(C[X])$ whose determinant is `revCharPoly T`. -/
noncomputable def revCharMatrix (T : Matrix ι ι C) : Matrix ι ι (Polynomial C) :=
  1 - (Polynomial.X : Polynomial C) • T.map Polynomial.C
/-- Diagonal entry of `revCharMatrix T` at index `i`. -/
@[simp] theorem revCharMatrix_apply_eq (T : Matrix ι ι C) (i : ι) :
    revCharMatrix T i i = 1 - Polynomial.C (T i i) * Polynomial.X := by simp [revCharMatrix]
/-- Off-diagonal entry of `revCharMatrix T` at distinct indices `i ≠ j`. -/
@[simp] theorem revCharMatrix_apply_ne (T : Matrix ι ι C) {i j : ι} (hij : i ≠ j) :
    revCharMatrix T i j = -(Polynomial.C (T i j) * Polynomial.X) := by
  simp [revCharMatrix, Matrix.one_apply_ne hij]
/-- The reverse characteristic pencil of the zero matrix is the identity matrix. -/
@[simp] theorem revCharMatrix_zero : revCharMatrix (0 : Matrix ι ι C) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Matrix.one_apply_ne hij]
/-- Transpose compatibility of `revCharMatrix`. -/
@[simp] theorem revCharMatrix_transpose (T : Matrix ι ι C) :
    revCharMatrix T.transpose = (revCharMatrix T).transpose := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

end ReverseCharMatrix

section ReverseCharPoly

variable {C C' : Type*} [CommRing C] [CommRing C']
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The reverse characteristic polynomial $\det(I - X T) \in C[X]$ of a square matrix
`T : Matrix ι ι C` over an arbitrary commutative ring `C`. -/
noncomputable def revCharPoly (T : Matrix ι ι C) : Polynomial C :=
  (1 - (Polynomial.X : Polynomial C) • T.map Polynomial.C).det
/-- Definitional identification of `revCharPoly T` as `(revCharMatrix T).det`. -/
theorem revCharPoly_eq_det_revCharMatrix (T : Matrix ι ι C) :
    revCharPoly T = (revCharMatrix T).det := rfl
/-- Identification of `revCharPoly` with Mathlib's `Matrix.charpolyRev`. -/
theorem revCharPoly_eq_charpolyRev (T : Matrix ι ι C) : revCharPoly T = T.charpolyRev := rfl
/-- Polynomial reversal of `T.charpoly` equals `revCharPoly T`. -/
theorem reverse_charpoly_eq_revCharPoly (T : Matrix ι ι C) :
    T.charpoly.reverse = revCharPoly T := T.reverse_charpoly
/-- The reverse characteristic polynomial of the zero matrix is `1`. -/
@[simp] theorem revCharPoly_zero : revCharPoly (0 : Matrix ι ι C) = 1 := by
  rw [revCharPoly_eq_det_revCharMatrix, revCharMatrix_zero, Matrix.det_one]
/-- Over an empty index type, `revCharPoly T` is identically `1`. -/
@[simp] theorem revCharPoly_isEmpty [IsEmpty ι] (T : Matrix ι ι C) : revCharPoly T = 1 := by
  simp [revCharPoly]
/-- Pointwise evaluation of `revCharPoly T` at `x : C` computes `(1 - x • T).det`. -/
theorem eval_revCharPoly (T : Matrix ι ι C) (x : C) :
    (revCharPoly T).eval x = (1 - x • T).det := by
  rw [revCharPoly_eq_det_revCharMatrix, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · simp [hij, Matrix.one_apply_ne hij]
    ring
/-- Evaluating `revCharPoly T` at `0` always yields `1`. -/
@[simp] theorem eval_zero_revCharPoly (T : Matrix ι ι C) : (revCharPoly T).eval 0 = 1 := by
  rw [eval_revCharPoly, zero_smul, sub_zero, Matrix.det_one]
/-- The constant term `(revCharPoly T).coeff 0` is unconditionally `1`. -/
@[simp] theorem revCharPoly_coeff_zero (T : Matrix ι ι C) : (revCharPoly T).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_revCharPoly]
/-- Over any nontrivial commutative ring, `revCharPoly T` is nonzero. -/
theorem revCharPoly_ne_zero [Nontrivial C] (T : Matrix ι ι C) : revCharPoly T ≠ 0 := by
  intro h
  have h0 : (revCharPoly T).coeff 0 = 0 := by rw [h, Polynomial.coeff_zero]
  rw [revCharPoly_coeff_zero] at h0
  exact one_ne_zero h0
/-- The linear coefficient of `revCharPoly T` equals `-T.trace`. -/
@[simp] theorem revCharPoly_coeff_one (T : Matrix ι ι C) : (revCharPoly T).coeff 1 = -T.trace :=
  T.coeff_charpolyRev_eq_neg_trace
/-- Universal degree bound `(revCharPoly T).natDegree ≤ Fintype.card ι`. -/
theorem revCharPoly_natDegree_le (T : Matrix ι ι C) :
    (revCharPoly T).natDegree ≤ Fintype.card ι := by
  rcases subsingleton_or_nontrivial C with hC | hC
  · rw [Subsingleton.elim (revCharPoly T) 0, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · rw [← reverse_charpoly_eq_revCharPoly]
    exact (Polynomial.reverse_natDegree_le T.charpoly).trans
      (le_of_eq (Matrix.charpoly_natDegree_eq_dim T))
/-- Top-degree coefficient `(revCharPoly T).coeff (Fintype.card ι) = (-1)^|ι| * T.det`. -/
theorem revCharPoly_coeff_card (T : Matrix ι ι C) :
    (revCharPoly T).coeff (Fintype.card ι) = (-1) ^ Fintype.card ι * T.det := by
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact Subsingleton.elim _ _
  · have hrev : Polynomial.revAt (Fintype.card ι) (Fintype.card ι) = 0 := by
      simp [Polynomial.revAt_le le_rfl]
    rw [← reverse_charpoly_eq_revCharPoly, Polynomial.coeff_reverse,
      Matrix.charpoly_natDegree_eq_dim, hrev, Matrix.det_eq_sign_charpoly_coeff,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
/-- Reverse characteristic polynomial of the identity matrix. -/
theorem revCharPoly_one :
    revCharPoly (1 : Matrix ι ι C) = (1 - Polynomial.X) ^ Fintype.card ι := by
  rw [revCharPoly_eq_det_revCharMatrix]
  have hdiag : revCharMatrix (1 : Matrix ι ι C) =
      Matrix.diagonal fun _ : ι => (1 - Polynomial.X : Polynomial C) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
/-- Reverse characteristic polynomial of a diagonal matrix. -/
theorem revCharPoly_diagonal (d : ι → C) : revCharPoly (Matrix.diagonal d) =
      ∏ i : ι, (1 - Polynomial.C (d i) * Polynomial.X) := by
  rw [revCharPoly_eq_det_revCharMatrix]
  have hdiag : revCharMatrix (Matrix.diagonal d) =
      Matrix.diagonal fun i : ι => 1 - Polynomial.C (d i) * Polynomial.X := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hdiag, Matrix.det_diagonal]
/-- Reverse characteristic polynomial of a scalar matrix. -/
theorem revCharPoly_scalar (c : C) : revCharPoly (Matrix.scalar ι c) =
      (1 - Polynomial.C c * Polynomial.X) ^ Fintype.card ι := by
  rw [Matrix.scalar_apply, revCharPoly_diagonal, Finset.prod_const, Finset.card_univ]
/-- Scalar-rescaling law `revCharPoly (c • T) = (revCharPoly T).comp (C c * X)`. -/
theorem revCharPoly_smul (c : C) (T : Matrix ι ι C) :
    revCharPoly (c • T) = (revCharPoly T).comp (Polynomial.C c * Polynomial.X) := by
  let φ : Polynomial C →+* Polynomial C :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)
  have hcomp : (revCharPoly T).comp (Polynomial.C c * Polynomial.X) = φ (revCharPoly T) := rfl
  rw [hcomp, revCharPoly_eq_det_revCharMatrix, revCharPoly_eq_det_revCharMatrix, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp [φ, Polynomial.coe_eval₂RingHom]
    ring
  · simp [φ, hij, Polynomial.coe_eval₂RingHom]
    ring
/-- Negation of the operator corresponds to substituting `-X` in `revCharPoly`. -/
theorem revCharPoly_neg_eq_comp_neg_X (T : Matrix ι ι C) :
    revCharPoly (-T) = (revCharPoly T).comp (-Polynomial.X) := by
  simpa using revCharPoly_smul (-1 : C) T
/-- Base-change functoriality of `revCharPoly` along any ring homomorphism `f : C →+* C'`. -/
theorem revCharPoly_map (f : C →+* C') (T : Matrix ι ι C) :
    revCharPoly (T.map f) = (revCharPoly T).map f := by
  rw [revCharPoly_eq_det_revCharMatrix, revCharPoly_eq_det_revCharMatrix,
    ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]
/-- Reciprocal evaluation bridge between `revCharPoly T` at `u⁻¹` and `T.charpoly` at `u`. -/
theorem eval_revCharPoly_unit_inv (T : Matrix ι ι C) (u : Cˣ) :
    (u : C) ^ Fintype.card ι * (revCharPoly T).eval (↑u⁻¹ : C) = T.charpoly.eval (u : C) := by
  rw [eval_revCharPoly, Matrix.eval_charpoly, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.scalar_apply, mul_sub, ← mul_assoc]
  · simp [Matrix.one_apply_ne hij, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
      ← mul_assoc]

/-! ### Similarity, block-triangular, Kronecker, and sign-split identities -/

/-- Transpose invariance `revCharPoly T.transpose = revCharPoly T`. -/
@[simp] theorem revCharPoly_transpose (T : Matrix ι ι C) :
    revCharPoly T.transpose = revCharPoly T := by
  rw [revCharPoly_eq_det_revCharMatrix, revCharMatrix_transpose, Matrix.det_transpose,
    revCharPoly_eq_det_revCharMatrix]
/-- Reindexing invariance of `revCharPoly` under any bijection `e : ι ≃ κ`. -/
theorem revCharPoly_reindex (e : ι ≃ κ) (T : Matrix ι ι C) :
    revCharPoly (Matrix.reindex e e T) = revCharPoly T := by
  rw [revCharPoly_eq_det_revCharMatrix, revCharPoly_eq_det_revCharMatrix]
  have hre : revCharMatrix (Matrix.reindex e e T) = Matrix.reindex e e (revCharMatrix T) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have heij : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp [hij, heij]
  rw [hre, Matrix.det_reindex_self]
/-- Weinstein--Aronszajn (Sylvester) commutativity `revCharPoly (A * B) = revCharPoly (B * A)`
for arbitrary rectangular matrices `A : Matrix ι κ C` and `B : Matrix κ ι C`. -/
theorem revCharPoly_mul_comm (A : Matrix ι κ C) (B : Matrix κ ι C) :
    revCharPoly (A * B) = revCharPoly (B * A) := by
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) (Polynomial C) :=
    Matrix.fromBlocks 1 ((Polynomial.X : Polynomial C) • A.map Polynomial.C)
      (B.map Polynomial.C) 1
  let V : Matrix (ι ⊕ κ) (ι ⊕ κ) (Polynomial C) :=
    Matrix.fromBlocks 1 0 (-B.map Polynomial.C) 1
  have hAB : (A * B).map Polynomial.C = A.map Polynomial.C * B.map Polynomial.C := by
    ext i j : 2
    simp [Matrix.mul_apply]
  have hBA : (B * A).map Polynomial.C = B.map Polynomial.C * A.map Polynomial.C := by
    ext i j : 2
    simp [Matrix.mul_apply]
  have hUV : U * V = Matrix.fromBlocks (revCharMatrix (A * B))
      ((Polynomial.X : Polynomial C) • A.map Polynomial.C) 0 1 := by
    simp [U, V, Matrix.fromBlocks_multiply, revCharMatrix, hAB, sub_eq_add_neg, Matrix.smul_mul]
  have hVU : V * U = Matrix.fromBlocks 1 ((Polynomial.X : Polynomial C) • A.map Polynomial.C)
      0 (revCharMatrix (B * A)) := by
    simp [U, V, Matrix.fromBlocks_multiply, revCharMatrix, hBA, sub_eq_add_neg,
      Matrix.mul_smul, add_comm]
  calc
    revCharPoly (A * B)
        = (Matrix.fromBlocks (revCharMatrix (A * B))
            ((Polynomial.X : Polynomial C) • A.map Polynomial.C) 0
            (1 : Matrix κ κ (Polynomial C))).det := by
          rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
            revCharPoly_eq_det_revCharMatrix]
    _ = (U * V).det := by rw [← hUV]
    _ = (V * U).det := Matrix.det_mul_comm U V
    _ = revCharPoly (B * A) := by
          rw [hVU, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
            revCharPoly_eq_det_revCharMatrix]
/-- Conjugation invariance of `revCharPoly` under units `(Matrix ι ι C)ˣ`. -/
@[simp] theorem revCharPoly_units_conj (P : (Matrix ι ι C)ˣ) (T : Matrix ι ι C) :
    revCharPoly (P.val * T * P.val⁻¹) = revCharPoly T := by
  rw [← Matrix.coe_units_inv, revCharPoly_mul_comm (P.val * T) P⁻¹.val, ← mul_assoc,
    Units.inv_mul, one_mul]
/-- Similarity invariance `revCharPoly (P.val * T * P⁻¹.val) = revCharPoly T` for
`P : Matrix.GeneralLinearGroup ι C`. -/
theorem revCharPoly_conj_generalLinearGroup (P : Matrix.GeneralLinearGroup ι C)
    (T : Matrix ι ι C) :
    revCharPoly (P.val * T * P⁻¹.val) = revCharPoly T := by
  rw [Matrix.coe_units_inv, revCharPoly_units_conj]
/-- Multiplicativity of `revCharPoly` on lower-block-triangular matrices. -/
@[simp] theorem revCharPoly_fromBlocks_zero₁₂ (M₁₁ : Matrix ι ι C) (M₂₁ : Matrix κ ι C)
    (M₂₂ : Matrix κ κ C) :
    revCharPoly (Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂) =
      revCharPoly M₁₁ * revCharPoly M₂₂ := by
  rw [revCharPoly_eq_det_revCharMatrix, revCharPoly_eq_det_revCharMatrix,
    revCharPoly_eq_det_revCharMatrix]
  have hblk : revCharMatrix (Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂) =
      Matrix.fromBlocks (revCharMatrix M₁₁) 0
        (-((Polynomial.X : Polynomial C) • M₂₁.map Polynomial.C)) (revCharMatrix M₂₂) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    · simp
    · simp [revCharMatrix]
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂]
/-- Multiplicativity of `revCharPoly` on upper-block-triangular matrices. -/
@[simp] theorem revCharPoly_fromBlocks_zero₂₁ (M₁₁ : Matrix ι ι C) (M₁₂ : Matrix ι κ C)
    (M₂₂ : Matrix κ κ C) :
    revCharPoly (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂) =
      revCharPoly M₁₁ * revCharPoly M₂₂ := by
  rw [← revCharPoly_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    revCharPoly_fromBlocks_zero₁₂, revCharPoly_transpose, revCharPoly_transpose]
/-- Direct-sum multiplicativity of `revCharPoly` on `Matrix.fromBlocks M₁₁ 0 0 M₂₂`. -/
theorem revCharPoly_fromBlocks_zero (M₁₁ : Matrix ι ι C) (M₂₂ : Matrix κ κ C) :
    revCharPoly (Matrix.fromBlocks M₁₁ 0 0 M₂₂) = revCharPoly M₁₁ * revCharPoly M₂₂ :=
  revCharPoly_fromBlocks_zero₁₂ M₁₁ 0 M₂₂
/-- Indexed block-diagonal multiplicativity of `revCharPoly`. -/
theorem revCharPoly_blockDiagonal (M : κ → Matrix ι ι C) :
    revCharPoly (Matrix.blockDiagonal M) = ∏ k : κ, revCharPoly (M k) := by
  rw [revCharPoly_eq_det_revCharMatrix]
  have hbd : revCharMatrix (Matrix.blockDiagonal M) =
      Matrix.blockDiagonal fun k => revCharMatrix (M k) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hij : i = j
      · subst hij
        simp [Matrix.blockDiagonal_apply_eq]
      · have hp : (⟨i, k⟩ : ι × κ) ≠ ⟨j, k⟩ := fun h => hij (Prod.mk.inj h).1
        simp [hij, hp, Matrix.blockDiagonal_apply_eq]
    · have hp : (⟨i, k⟩ : ι × κ) ≠ ⟨j, l⟩ := fun h => hkl (Prod.mk.inj h).2
      simp [Matrix.blockDiagonal_apply, hkl, hp]
  rw [hbd, Matrix.det_blockDiagonal]
  rfl
/-- Right Kronecker-identity power law `revCharPoly (T ⊗ I_κ) = (revCharPoly T) ^ |κ|`. -/
theorem revCharPoly_kronecker_one (T : Matrix ι ι C) :
    revCharPoly (Matrix.kroneckerMap (· * ·) T (1 : Matrix κ κ C)) =
      (revCharPoly T) ^ Fintype.card κ := by
  rw [Matrix.kronecker_one, revCharPoly_blockDiagonal, Finset.prod_const, Finset.card_univ]
/-- Left Kronecker-identity power law `revCharPoly (I_ι ⊗ T) = (revCharPoly T) ^ |ι|`. -/
theorem revCharPoly_one_kronecker (T : Matrix κ κ C) :
    revCharPoly (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι C) T) =
      (revCharPoly T) ^ Fintype.card ι := by
  rw [Matrix.one_kronecker, revCharPoly_reindex, revCharPoly_blockDiagonal,
    Finset.prod_const, Finset.card_univ]
/-- Kronecker product of `T` with `diagonal d` splits `revCharPoly` into rescaled factors. -/
theorem revCharPoly_kronecker_diagonal (T : Matrix ι ι C) (d : κ → C) :
    revCharPoly (Matrix.kroneckerMap (· * ·) T (Matrix.diagonal d)) =
      ∏ k : κ, (revCharPoly T).comp (Polynomial.C (d k) * Polynomial.X) := by
  have hkd : Matrix.kroneckerMap (· * ·) T (Matrix.diagonal d) =
      Matrix.blockDiagonal fun k => d k • T := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l
    · subst hkl
      simp [Matrix.blockDiagonal_apply_eq, mul_comm]
    · simp [Matrix.blockDiagonal_apply, hkl]
  rw [hkd, revCharPoly_blockDiagonal]
  exact Finset.prod_congr rfl fun k _ => revCharPoly_smul (d k) T
/-- Kronecker product of `diagonal d` on the left with an arbitrary matrix `T`. -/
theorem revCharPoly_diagonal_kronecker (d : ι → C) (T : Matrix κ κ C) :
    revCharPoly (Matrix.kroneckerMap (· * ·) (Matrix.diagonal d) T) =
      ∏ i : ι, (revCharPoly T).comp (Polynomial.C (d i) * Polynomial.X) := by
  rw [Matrix.diagonal_kronecker, revCharPoly_reindex, revCharPoly_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ => revCharPoly_smul (d i) T
/-- Diagonal Rankin--Selberg product formula for `Matrix.kroneckerMap (· * ·)` of two diagonal
Satake matrices. -/
theorem revCharPoly_diagonal_kronecker_diagonal (a : ι → C) (b : κ → C) :
    revCharPoly (Matrix.kroneckerMap (· * ·) (Matrix.diagonal a) (Matrix.diagonal b)) =
      ∏ p : ι × κ, (1 - Polynomial.C (a p.1 * b p.2) * Polynomial.X) := by
  rw [Matrix.diagonal_kronecker_diagonal, revCharPoly_diagonal]
/-- Matrix-pencil quadratic difference-of-squares identity
`(I - X T)(I + X T) = I - X^2 T^2` in `Matrix ι ι (Polynomial C)`. -/
theorem revCharMatrix_mul_neg (T : Matrix ι ι C) : revCharMatrix T * revCharMatrix (-T) =
      1 - (Polynomial.X ^ 2 : Polynomial C) • (T * T).map Polynomial.C := by
  let U : Matrix ι ι (Polynomial C) := (Polynomial.X : Polynomial C) • T.map Polynomial.C
  have hneg : revCharMatrix (-T) = 1 + U := by
    ext i j
    simp [revCharMatrix, U, sub_eq_add_neg]
  have hUU : U * U = (Polynomial.X ^ 2 : Polynomial C) • (T * T).map Polynomial.C := by
    have hmap : (T * T).map Polynomial.C = T.map Polynomial.C * T.map Polynomial.C := by
      ext r s : 2
      simp [Matrix.mul_apply]
    rw [hmap, sq]
    exact smul_mul_smul_comm (Polynomial.X : Polynomial C) (T.map Polynomial.C)
      (Polynomial.X : Polynomial C) (T.map Polynomial.C)
  have hring : (1 - U) * (1 + U) = 1 - U * U := by
    rw [sub_mul, one_mul, mul_add, mul_one, add_sub_assoc]
    simp [sub_eq_add_neg]
  rw [hneg, revCharMatrix, hring, hUU]
/-- **Master Sign-Split Factorization Identity**: over EVERY commutative ring `C` and EVERY
finite index type `ι`,
`revCharPoly T * revCharPoly (-T) = (revCharPoly (T * T)).comp (Polynomial.X ^ 2)`. -/
theorem revCharPoly_mul_neg (T : Matrix ι ι C) : revCharPoly T * revCharPoly (-T) =
      (revCharPoly (T * T)).comp (Polynomial.X ^ 2) := by
  let sqHom : Polynomial C →+* Polynomial C :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
  have hcomp : (revCharPoly (T * T)).comp (Polynomial.X ^ 2) =
      sqHom (revCharPoly (T * T)) := rfl
  rw [revCharPoly_eq_det_revCharMatrix, revCharPoly_eq_det_revCharMatrix, ← Matrix.det_mul,
    revCharMatrix_mul_neg, hcomp, revCharPoly_eq_det_revCharMatrix, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp [-Matrix.map_mul, sqHom, Polynomial.coe_eval₂RingHom]
  · simp [-Matrix.map_mul, sqHom, hij, Matrix.one_apply_ne hij, Polynomial.coe_eval₂RingHom]
/-- Pointwise evaluation form of the quadratic sign-split identity. -/
theorem eval_revCharPoly_mul_neg (T : Matrix ι ι C) (x : C) :
    (revCharPoly T).eval x * (revCharPoly (-T)).eval x =
      (revCharPoly (T * T)).eval (x ^ 2) := by
  rw [← Polynomial.eval_mul, revCharPoly_mul_neg, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X]
/-- Symmetric evaluation form `(revCharPoly T).eval x * (revCharPoly T).eval (-x)` equals
`(revCharPoly (T * T)).eval (x ^ 2)`. -/
theorem eval_revCharPoly_mul_eval_neg (T : Matrix ι ι C) (x : C) :
    (revCharPoly T).eval x * (revCharPoly T).eval (-x) =
      (revCharPoly (T * T)).eval (x ^ 2) := by
  rw [← eval_revCharPoly_mul_neg, revCharPoly_neg_eq_comp_neg_X, Polynomial.eval_comp,
    Polynomial.eval_neg, Polynomial.eval_X]
/-- Even coefficients of `revCharPoly T * revCharPoly (-T)` equal the coefficients of
`revCharPoly (T * T)`. -/
theorem coeff_revCharPoly_mul_neg_even (T : Matrix ι ι C) (k : ℕ) :
    (revCharPoly T * revCharPoly (-T)).coeff (2 * k) =
      (revCharPoly (T * T)).coeff k := by
  rw [revCharPoly_mul_neg, ← Polynomial.expand_eq_comp_X_pow]
  exact Polynomial.coeff_expand_mul' two_pos (revCharPoly (T * T)) k
/-- All odd-degree coefficients of `revCharPoly T * revCharPoly (-T)` vanish identically. -/
theorem coeff_revCharPoly_mul_neg_odd (T : Matrix ι ι C) (k : ℕ) :
    (revCharPoly T * revCharPoly (-T)).coeff (2 * k + 1) = 0 := by
  rw [revCharPoly_mul_neg, ← Polynomial.expand_eq_comp_X_pow,
    Polynomial.coeff_expand two_pos]
  have hndvd : ¬ 2 ∣ 2 * k + 1 := by omega
  simp [hndvd]

/-! ### Formal power series unit and reciprocal Euler factorization -/

/-- Formal power series coercion of `revCharPoly T` inside `PowerSeries C`. -/
noncomputable def revCharPowerSeries (T : Matrix ι ι C) : PowerSeries C :=
  (revCharPoly T : PowerSeries C)
/-- Constant coefficient of `revCharPowerSeries T` in `PowerSeries C` is `1`. -/
@[simp] theorem constantCoeff_revCharPowerSeries (T : Matrix ι ι C) :
    PowerSeries.constantCoeff (revCharPowerSeries T) = 1 := by
  rw [revCharPowerSeries, Polynomial.constantCoeff_coe, revCharPoly_coeff_zero]
/-- Formal operator Euler series $(\det(I - X T))^{-1} \in C[[X]]$. -/
noncomputable def eulerSeriesInv (T : Matrix ι ι C) : PowerSeries C :=
  PowerSeries.invOfUnit (revCharPowerSeries T) 1
/-- Bundled unit in `(PowerSeries C)ˣ` whose value is the formal operator Euler series
$(\det(I - X T))^{-1}$ and whose inverse is $\det(I - X T)$. -/
noncomputable def eulerSeriesUnit (T : Matrix ι ι C) : (PowerSeries C)ˣ where
  val := eulerSeriesInv T
  inv := revCharPowerSeries T
  val_inv := PowerSeries.invOfUnit_mul (revCharPowerSeries T) 1
    (by simp [constantCoeff_revCharPowerSeries])
  inv_val := PowerSeries.mul_invOfUnit (revCharPowerSeries T) 1
    (by simp [constantCoeff_revCharPowerSeries])
/-- Value of `(eulerSeriesUnit T)⁻¹` is `revCharPowerSeries T`. -/
@[simp] theorem val_inv_eulerSeriesUnit (T : Matrix ι ι C) :
    ((eulerSeriesUnit T)⁻¹ : (PowerSeries C)ˣ).val = revCharPowerSeries T := rfl
/-- Right cancellation `revCharPowerSeries T * (eulerSeriesUnit T).val = 1` in `PowerSeries C`. -/
@[simp] theorem mul_val_eulerSeriesUnit (T : Matrix ι ι C) :
    revCharPowerSeries T * (eulerSeriesUnit T).val = 1 := (eulerSeriesUnit T).inv_val
/-- Left cancellation `(eulerSeriesUnit T).val * revCharPowerSeries T = 1` in `PowerSeries C`. -/
@[simp] theorem val_eulerSeriesUnit_mul (T : Matrix ι ι C) :
    (eulerSeriesUnit T).val * revCharPowerSeries T = 1 := (eulerSeriesUnit T).val_inv
/-- Compatibility between `Polynomial.comp (X ^ 2)` and `PowerSeries.expand 2`. -/
theorem coe_comp_X_sq_eq_expand (p : Polynomial C) :
    ((p.comp (Polynomial.X ^ 2) : Polynomial C) : PowerSeries C) =
      PowerSeries.expand 2 two_ne_zero (p : PowerSeries C) := by
  ext n
  rw [Polynomial.coeff_coe, ← Polynomial.expand_eq_comp_X_pow,
    Polynomial.coeff_expand two_pos, PowerSeries.coeff_expand 2 two_ne_zero]
  simp [Polynomial.coeff_coe]
/-- Formal power-series unit quadratic Euler factorization over EVERY commutative ring `C`:
expanding `eulerSeriesUnit (T * T)` via $X \mapsto X^2$ splits as
`eulerSeriesUnit T * eulerSeriesUnit (-T)` in `(PowerSeries C)ˣ`. -/
theorem eulerSeriesUnit_mul_neg (T : Matrix ι ι C) :
    Units.map (PowerSeries.expand 2 two_ne_zero).toRingHom.toMonoidHom
        (eulerSeriesUnit (T * T)) =
      eulerSeriesUnit T * eulerSeriesUnit (-T) := by
  apply inv_inj.mp
  apply Units.ext
  change PowerSeries.expand 2 two_ne_zero (revCharPowerSeries (T * T)) =
    ((eulerSeriesUnit T * eulerSeriesUnit (-T))⁻¹ : (PowerSeries C)ˣ).val
  have hmul : revCharPowerSeries T * revCharPowerSeries (-T) =
      ((revCharPoly T * revCharPoly (-T) : Polynomial C) : PowerSeries C) := by
    simp [revCharPowerSeries]
  rw [mul_inv_rev, Units.val_mul, val_inv_eulerSeriesUnit, val_inv_eulerSeriesUnit,
    mul_comm (revCharPowerSeries (-T)), hmul, revCharPoly_mul_neg, revCharPowerSeries,
    coe_comp_X_sq_eq_expand]
/-- Underlying `PowerSeries C` identity for the formal Euler series quadratic factorization. -/
theorem val_eulerSeriesUnit_mul_neg (T : Matrix ι ι C) :
    PowerSeries.expand 2 two_ne_zero (eulerSeriesUnit (T * T)).val =
      (eulerSeriesUnit T).val * (eulerSeriesUnit (-T)).val :=
  congrArg Units.val (eulerSeriesUnit_mul_neg T)

end ReverseCharPoly

/-! ### Twisted Asai transpose operator and Kronecker Rankin--Selberg square -/

section TwistedAsaiOperator

variable {C : Type*} [CommRing C] {n : ℕ}

/-- Goldberg's `C`-linear twisted transpose Asai endomorphism $M \mapsto A M^{\mathsf{T}}
B^{\mathsf{T}}$ on `Matrix (Fin n) (Fin n) C`. -/
def twistedAsaiEnd (A B : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun M := A * M.transpose * B.transpose
  map_add' M N := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp [Matrix.transpose_smul]
/-- Evaluation of `twistedAsaiEnd A B` on `M`. -/
@[simp] theorem twistedAsaiEnd_apply (A B M : Matrix (Fin n) (Fin n) C) :
    twistedAsaiEnd A B M = A * M.transpose * B.transpose := rfl
/-- The Rankin--Selberg `C`-linear endomorphism $M \mapsto P M Q^{\mathsf{T}}$ on
`Matrix (Fin n) (Fin n) C`. -/
def rankinSelbergEnd (P Q : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun M := P * M * Q.transpose
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp
/-- Evaluation of `rankinSelbergEnd P Q` on `M`. -/
@[simp] theorem rankinSelbergEnd_apply (P Q M : Matrix (Fin n) (Fin n) C) :
    rankinSelbergEnd P Q M = P * M * Q.transpose := rfl
/-- Composition of two twisted Asai endomorphisms equals a Rankin--Selberg endomorphism. -/
theorem twistedAsaiEnd_comp (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) C) :
    (twistedAsaiEnd A₁ B₁).comp (twistedAsaiEnd A₂ B₂) =
      rankinSelbergEnd (A₁ * B₂) (B₁ * A₂) := by
  ext M i j
  simp [twistedAsaiEnd_apply, rankinSelbergEnd_apply, Matrix.transpose_mul, Matrix.mul_assoc]
/-- Endomorphism-level square law $T_{A, B}^2(M) = (A B) M (B A)^{\mathsf{T}}$. -/
theorem twistedAsaiEnd_comp_self (A B : Matrix (Fin n) (Fin n) C) :
    (twistedAsaiEnd A B).comp (twistedAsaiEnd A B) =
      rankinSelbergEnd (A * B) (B * A) := twistedAsaiEnd_comp A B A B
/-- Canonical `C`-linear vectorization isomorphism on `Matrix (Fin n) (Fin n) C`. -/
def vecMatrixEquiv : Matrix (Fin n) (Fin n) C ≃ₗ[C] (Fin n × Fin n → C) where
  toFun M p := M p.1 p.2
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv _ := Matrix.ext fun _ _ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Coordinate evaluation of `vecMatrixEquiv M` at `(i, j)`. -/
@[simp] theorem vecMatrixEquiv_apply (M : Matrix (Fin n) (Fin n) C) (i j : Fin n) :
    vecMatrixEquiv M (i, j) = M i j := rfl
/-- Explicit matrix on `Fin n × Fin n` representing Goldberg's twisted Asai operator
$M \mapsto A M^{\mathsf{T}} B^{\mathsf{T}}$, with entries
`(twistedAsaiOp A B) (i, j) (k, l) = A i l * B j k`. -/
def twistedAsaiOp (A B : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) C := Matrix.of fun p q => A p.1 q.2 * B p.2 q.1
/-- Defining entry formula `(twistedAsaiOp A B) (i, j) (k, l) = A i l * B j k`. -/
@[simp] theorem twistedAsaiOp_apply (A B : Matrix (Fin n) (Fin n) C) (i j k l : Fin n) :
    twistedAsaiOp A B (i, j) (k, l) = A i l * B j k := rfl
/-- Matrix-vector verification that `twistedAsaiOp A B` represents `twistedAsaiEnd A B` in the
standard matrix-unit coordinates `vecMatrixEquiv`. -/
theorem mulVec_twistedAsaiOp (A B M : Matrix (Fin n) (Fin n) C) :
    (twistedAsaiOp A B).mulVec (vecMatrixEquiv M) =
      vecMatrixEquiv (twistedAsaiEnd A B M) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, twistedAsaiOp_apply,
    vecMatrixEquiv_apply, twistedAsaiEnd_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- Matrix-vector verification that `Matrix.kroneckerMap (· * ·) P Q` represents
`rankinSelbergEnd P Q` in the coordinates `vecMatrixEquiv`. -/
theorem mulVec_kronecker_rankinSelberg (P Q M : Matrix (Fin n) (Fin n) C) :
    (Matrix.kroneckerMap (· * ·) P Q).mulVec (vecMatrixEquiv M) =
      vecMatrixEquiv (rankinSelbergEnd P Q M) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    vecMatrixEquiv_apply, rankinSelbergEnd_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring
/-- Vanishing of `twistedAsaiOp` when the left matrix is `0`. -/
@[simp] theorem twistedAsaiOp_zero_left (B : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp (0 : Matrix (Fin n) (Fin n) C) B = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp
/-- Vanishing of `twistedAsaiOp` when the right matrix is `0`. -/
@[simp] theorem twistedAsaiOp_zero_right (A : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp A (0 : Matrix (Fin n) (Fin n) C) = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp
/-- Left negation law `twistedAsaiOp (-A) B = -twistedAsaiOp A B`. -/
@[simp] theorem twistedAsaiOp_neg_left (A B : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp (-A) B = -twistedAsaiOp A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp
/-- Right negation law `twistedAsaiOp A (-B) = -twistedAsaiOp A B`. -/
@[simp] theorem twistedAsaiOp_neg_right (A B : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp A (-B) = -twistedAsaiOp A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp
/-- Left scalar linearity of `twistedAsaiOp`. -/
theorem twistedAsaiOp_smul_left (c : C) (A B : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp (c • A) B = c • twistedAsaiOp A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_assoc]
/-- Right scalar linearity of `twistedAsaiOp`. -/
theorem twistedAsaiOp_smul_right (c : C) (A B : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp A (c • B) = c • twistedAsaiOp A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_left_comm]
/-- Transpose of `twistedAsaiOp A B` equals `twistedAsaiOp B.transpose A.transpose`. -/
theorem twistedAsaiOp_transpose (A B : Matrix (Fin n) (Fin n) C) :
    (twistedAsaiOp A B).transpose = twistedAsaiOp B.transpose A.transpose := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_comm]
/-- Asai character trace formula: `(twistedAsaiOp A B).trace = (A * B).trace`. -/
theorem trace_twistedAsaiOp (A B : Matrix (Fin n) (Fin n) C) :
    (twistedAsaiOp A B).trace = (A * B).trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.mul_apply]
/-- Swapping tensor factors via `Equiv.prodComm` exchanges `twistedAsaiOp A B` and
`twistedAsaiOp B A`. -/
theorem reindex_prodComm_twistedAsaiOp (A B : Matrix (Fin n) (Fin n) C) :
    Matrix.reindex (Equiv.prodComm (Fin n) (Fin n)) (Equiv.prodComm (Fin n) (Fin n))
        (twistedAsaiOp A B) =
      twistedAsaiOp B A := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_comm]
/-- Factorization `twistedAsaiOp A B = (A ⊗ B) * twistedAsaiOp 1 1` separating the Kronecker
action from the pure transpose-swap involution `twistedAsaiOp 1 1`. -/
theorem kronecker_mul_twistedAsaiOp_one (A B : Matrix (Fin n) (Fin n) C) :
    Matrix.kroneckerMap (· * ·) A B * twistedAsaiOp 1 1 = twistedAsaiOp A B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    twistedAsaiOp_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro v _ hvk
      simp [hvk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  · intro u _ hul
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hul]
  · intro hl
    exact False.elim (hl (Finset.mem_univ l))
/-- General composition identity for two twisted Asai matrices:
`twistedAsaiOp A₁ B₁ * twistedAsaiOp A₂ B₂ = (A₁ * B₂) ⊗ (B₁ * A₂)`. -/
theorem twistedAsaiOp_mul_twistedAsaiOp (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp A₁ B₁ * twistedAsaiOp A₂ B₂ =
      Matrix.kroneckerMap (· * ·) (A₁ * B₂) (B₁ * A₂) := by
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, twistedAsaiOp_apply,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun l _ => by ring
/-- **Fundamental Operator-Square Identity** (Goldberg 1994, §§3--5): unconditionally for ALL
`n : ℕ`, ALL commutative rings `C`, and ALL `A B : Matrix (Fin n) (Fin n) C`,
`twistedAsaiOp A B * twistedAsaiOp A B = Matrix.kroneckerMap (· * ·) (A * B) (B * A)`. -/
theorem twistedAsaiOp_mul_self (A B : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp A B * twistedAsaiOp A B =
      Matrix.kroneckerMap (· * ·) (A * B) (B * A) := twistedAsaiOp_mul_twistedAsaiOp A B A B
/-- Trace of the squared Asai operator equals `((A * B).trace) ^ 2`. -/
theorem trace_twistedAsaiOp_sq (A B : Matrix (Fin n) (Fin n) C) :
    (twistedAsaiOp A B * twistedAsaiOp A B).trace = (A * B).trace ^ 2 := by
  rw [twistedAsaiOp_mul_self, Matrix.trace_kronecker, Matrix.trace_mul_comm B A, sq]
/-- **Exact Unconditional Asai Polynomial Factorization** in `Polynomial C`:
`revCharPoly (twistedAsaiOp A B) * revCharPoly (-twistedAsaiOp A B)` equals
`(revCharPoly (Matrix.kroneckerMap (· * ·) (A * B) (B * A))).comp (Polynomial.X ^ 2)`. -/
theorem revCharPoly_twistedAsaiOp_mul_neg (A B : Matrix (Fin n) (Fin n) C) :
    revCharPoly (twistedAsaiOp A B) * revCharPoly (-twistedAsaiOp A B) =
      (revCharPoly (Matrix.kroneckerMap (· * ·) (A * B) (B * A))).comp (Polynomial.X ^ 2) := by
  rw [revCharPoly_mul_neg, twistedAsaiOp_mul_self]
/-- Symmetry `revCharPoly (twistedAsaiOp A B) = revCharPoly (twistedAsaiOp B A)`. -/
theorem revCharPoly_twistedAsaiOp_symm (A B : Matrix (Fin n) (Fin n) C) :
    revCharPoly (twistedAsaiOp A B) = revCharPoly (twistedAsaiOp B A) := by
  rw [← reindex_prodComm_twistedAsaiOp A B, revCharPoly_reindex]
/-- Symmetry of the Rankin--Selberg Kronecker `revCharPoly` under swapping `A` and `B`. -/
theorem revCharPoly_kronecker_mul_comm (A B : Matrix (Fin n) (Fin n) C) :
    revCharPoly (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) =
      revCharPoly (Matrix.kroneckerMap (· * ·) (B * A) (A * B)) := by
  rw [Matrix.mul_kronecker_mul A B B A, Matrix.mul_kronecker_mul B A A B, revCharPoly_mul_comm]
/-- Formal power-series Euler unit factorization for `twistedAsaiOp A B` in `(PowerSeries C)ˣ`. -/
theorem eulerSeriesUnit_twistedAsaiOp_mul_neg (A B : Matrix (Fin n) (Fin n) C) :
    Units.map (PowerSeries.expand 2 two_ne_zero).toRingHom.toMonoidHom
        (eulerSeriesUnit (Matrix.kroneckerMap (· * ·) (A * B) (B * A))) =
      eulerSeriesUnit (twistedAsaiOp A B) * eulerSeriesUnit (-twistedAsaiOp A B) := by
  rw [← twistedAsaiOp_mul_self, eulerSeriesUnit_mul_neg]
/-- Explicit Satake eigenvalue product for `revCharPoly (twistedAsaiOp A B) * revCharPoly (-...)`
when `A = Matrix.diagonal a` and `B = Matrix.diagonal b`. -/
theorem revCharPoly_twistedAsaiOp_diagonal_mul_neg (a b : Fin n → C) :
    revCharPoly (twistedAsaiOp (Matrix.diagonal a) (Matrix.diagonal b)) *
        revCharPoly (-twistedAsaiOp (Matrix.diagonal a) (Matrix.diagonal b)) =
      ∏ p : Fin n × Fin n,
        (1 - Polynomial.C (a p.1 * b p.1 * (a p.2 * b p.2)) * Polynomial.X ^ 2) := by
  rw [revCharPoly_twistedAsaiOp_mul_neg, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, revCharPoly_diagonal_kronecker_diagonal, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [mul_comm (b p.2) (a p.2)]
/-- Left multiplication of `twistedAsaiOp A B` by a Kronecker matrix `P₁ ⊗ P₂`. -/
theorem kronecker_mul_twistedAsaiOp (P₁ P₂ A B : Matrix (Fin n) (Fin n) C) :
    Matrix.kroneckerMap (· * ·) P₁ P₂ * twistedAsaiOp A B =
      twistedAsaiOp (P₁ * A) (P₂ * B) := by
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    twistedAsaiOp_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Finset.sum_congr rfl fun v _ => by ring
/-- Right multiplication of `twistedAsaiOp A B` by `Q₁ ⊗ Q₂` twists the two factors:
`twistedAsaiOp A B * (Q₁ ⊗ Q₂) = twistedAsaiOp (A * Q₂) (B * Q₁)`. -/
theorem twistedAsaiOp_mul_kronecker (A B Q₁ Q₂ : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp A B * Matrix.kroneckerMap (· * ·) Q₁ Q₂ =
      twistedAsaiOp (A * Q₂) (B * Q₁) := by
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    twistedAsaiOp_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Finset.sum_congr rfl fun v _ => by ring
/-- General linear Kronecker lift `(H₁, H₂) ↦ H₁ ⊗ H₂` into
`Matrix.GeneralLinearGroup (Fin n × Fin n) C`. -/
def kroneckerGL (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    Matrix.GeneralLinearGroup (Fin n × Fin n) C where
  val := Matrix.kroneckerMap (· * ·) H₁.val H₂.val
  inv := Matrix.kroneckerMap (· * ·) H₁⁻¹.val H₂⁻¹.val
  val_inv := by
    rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
  inv_val := by
    rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul, Matrix.one_kronecker_one]
/-- Underlying matrix of `kroneckerGL H₁ H₂`. -/
@[simp] theorem val_kroneckerGL (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (kroneckerGL H₁ H₂).val = Matrix.kroneckerMap (· * ·) H₁.val H₂.val := rfl
/-- Underlying matrix of `(kroneckerGL H₁ H₂)⁻¹`. -/
@[simp] theorem val_inv_kroneckerGL (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (kroneckerGL H₁ H₂)⁻¹.val = Matrix.kroneckerMap (· * ·) H₁⁻¹.val H₂⁻¹.val := rfl
/-- Explicit `GL (Fin n × Fin n) C` intertwining identity for twisted $(\mathrm{GL}_n \times
\mathrm{GL}_n)$-conjugation on the non-neutral Asai $L$-group coset. -/
theorem twistedAsaiOp_twistedConj (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) C)
    (A B : Matrix (Fin n) (Fin n) C) :
    twistedAsaiOp (H₁.val * A * H₂⁻¹.val) (H₂.val * B * H₁⁻¹.val) =
      (kroneckerGL H₁ H₂).val * twistedAsaiOp A B * (kroneckerGL H₁ H₂)⁻¹.val := by
  rw [val_kroneckerGL, val_inv_kroneckerGL, kronecker_mul_twistedAsaiOp,
    twistedAsaiOp_mul_kronecker]
/-- Explicit `GL (Fin n × Fin n) C` intertwining identity for `-twistedAsaiOp` under twisted
conjugation. -/
theorem neg_twistedAsaiOp_twistedConj (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) C)
    (A B : Matrix (Fin n) (Fin n) C) :
    -twistedAsaiOp (H₁.val * A * H₂⁻¹.val) (H₂.val * B * H₁⁻¹.val) =
      (kroneckerGL H₁ H₂).val * (-twistedAsaiOp A B) * (kroneckerGL H₁ H₂)⁻¹.val := by
  rw [twistedAsaiOp_twistedConj, Matrix.mul_neg, Matrix.neg_mul]
/-- Twisted-conjugation invariance of `revCharPoly (twistedAsaiOp A B)`. -/
theorem revCharPoly_twistedAsaiOp_twistedConj (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) C)
    (A B : Matrix (Fin n) (Fin n) C) :
    revCharPoly (twistedAsaiOp (H₁.val * A * H₂⁻¹.val) (H₂.val * B * H₁⁻¹.val)) =
      revCharPoly (twistedAsaiOp A B) := by
  rw [twistedAsaiOp_twistedConj, revCharPoly_conj_generalLinearGroup]
/-- Twisted-conjugation invariance of `revCharPoly (-twistedAsaiOp A B)`. -/
theorem revCharPoly_neg_twistedAsaiOp_twistedConj (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) C)
    (A B : Matrix (Fin n) (Fin n) C) :
    revCharPoly (-twistedAsaiOp (H₁.val * A * H₂⁻¹.val) (H₂.val * B * H₁⁻¹.val)) =
      revCharPoly (-twistedAsaiOp A B) := by
  rw [neg_twistedAsaiOp_twistedConj, revCharPoly_conj_generalLinearGroup]
/-- Non-neutral $L$-group coset reduction: when `G : Matrix.GeneralLinearGroup (Fin n) C`,
`(A, G)` is twisted-conjugate via `(1, G⁻¹)` to `(A * G, 1)`. -/
theorem twistedAsaiOp_conj_right_gl_to_one (A : Matrix (Fin n) (Fin n) C)
    (G : Matrix.GeneralLinearGroup (Fin n) C) :
    twistedAsaiOp (A * G.val) 1 =
      (kroneckerGL 1 G⁻¹).val * twistedAsaiOp A G.val * (kroneckerGL 1 G⁻¹)⁻¹.val := by
  simpa using twistedAsaiOp_twistedConj (1 : Matrix.GeneralLinearGroup (Fin n) C) G⁻¹ A G.val
/-- When `G : Matrix.GeneralLinearGroup (Fin n) C`, `revCharPoly (twistedAsaiOp A G)` depends only
on the single matrix product `A * G.val`. -/
theorem revCharPoly_twistedAsaiOp_right_gl (A : Matrix (Fin n) (Fin n) C)
    (G : Matrix.GeneralLinearGroup (Fin n) C) :
    revCharPoly (twistedAsaiOp A G.val) = revCharPoly (twistedAsaiOp (A * G.val) 1) := by
  rw [twistedAsaiOp_conj_right_gl_to_one, revCharPoly_conj_generalLinearGroup]
/-- Closed-form `revCharPoly` of any $2 \times 2$ matrix over an arbitrary commutative ring `C`. -/
theorem revCharPoly_fin_two (P : Matrix (Fin 2) (Fin 2) C) : revCharPoly P =
      1 - Polynomial.C P.trace * Polynomial.X + Polynomial.C P.det * Polynomial.X ^ 2 := by
  rw [revCharPoly_eq_det_revCharMatrix, Matrix.det_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [revCharMatrix_apply_eq, revCharMatrix_apply_ne P (by decide : (0 : Fin 2) ≠ 1),
    revCharMatrix_apply_ne P (by decide : (1 : Fin 2) ≠ 0), map_add, map_sub, map_mul]
  ring
/-- Universal $\mathrm{GL}_2$ Asai polynomial decomposition over ANY commutative ring `C`:
`revCharPoly (twistedAsaiOp A B) = revCharPoly (A * B) * (1 - C (A * B).det * X ^ 2)`. -/
theorem revCharPoly_twistedAsaiOp_fin_two (A B : Matrix (Fin 2) (Fin 2) C) :
    revCharPoly (twistedAsaiOp A B) =
      revCharPoly (A * B) * (1 - Polynomial.C (A * B).det * Polynomial.X ^ 2) := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  rw [revCharPoly_fin_two (A * B), ← revCharPoly_reindex e (twistedAsaiOp A B),
    revCharPoly_eq_det_revCharMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have he0 : e.symm 0 = (0, 0) := by decide
  have he1 : e.symm 1 = (0, 1) := by decide
  have he2 : e.symm 2 = (1, 0) := by decide
  have he3 : e.symm 3 = (1, 1) := by decide
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.reindex_apply, revCharMatrix, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((2 : Fin 3).succ : Fin 4) = 3 by rfl, show (3 : Fin 4).val = 3 by rfl,
    Nat.not_lt_zero, Nat.zero_lt_one, Nat.one_lt_two, show (0 : ℕ) < 2 by decide,
    show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
    show ¬ (1 : ℕ) < 1 by decide, show ¬ (2 : ℕ) < 1 by decide, show ¬ (2 : ℕ) < 2 by decide,
    ite_true, ite_false]
  simp only [show (⟨0, by decide⟩ : Fin 4) = 0 by rfl,
    show (⟨1, by decide⟩ : Fin 4) = 1 by rfl,
    show (⟨2, by decide⟩ : Fin 4) = 2 by rfl,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    ite_true, ite_false, he0, he1, he2, he3, twistedAsaiOp_apply,
    Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    map_add, map_sub, map_mul, pow_zero, pow_one, pow_two,
    show (-1 : Polynomial C) ^ 3 = -1 by ring]
  ring

end TwistedAsaiOperator

/-! ### Inert-place complex uniformizer parameters and analytic Euler factors -/

section InertComplexEulerFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Base-field complex Satake uniformizer parameter $q^{-s} \in \mathbb{C}$. -/
noncomputable def inertParam (q : ℝ) (s : ℂ) : ℂ := (q : ℂ) ^ (-s)
/-- Quadratic inert-extension uniformizer parameter $(q^2)^{-s} \in \mathbb{C}$. -/
noncomputable def quadInertParam (q : ℝ) (s : ℂ) : ℂ := ((q ^ 2 : ℝ) : ℂ) ^ (-s)
/-- Definitional equality `quadInertParam q s = inertParam (q ^ 2) s`. -/
@[simp] theorem quadInertParam_eq_inertParam_sq_base (q : ℝ) (s : ℂ) :
    quadInertParam q s = inertParam (q ^ 2) s := rfl
/-- Normalization `inertParam q 0 = 1`. -/
@[simp] theorem inertParam_zero_right (q : ℝ) : inertParam q 0 = 1 := by simp [inertParam]
/-- Normalization `inertParam 1 s = 1`. -/
@[simp] theorem inertParam_one_left (s : ℂ) : inertParam 1 s = 1 := by simp [inertParam]
/-- Quadratic `Complex.cpow` squaring law for nonnegative real bases `0 ≤ q`. -/
theorem quadInertParam_eq_sq_of_nonneg {q : ℝ} (hq : 0 ≤ q) (s : ℂ) :
    quadInertParam q s = (inertParam q s) ^ 2 := by
  rw [quadInertParam, inertParam, sq q, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hq hq (-s), sq]
/-- Quadratic `Complex.cpow` squaring law for positive real bases `0 < q`:
`quadInertParam q s = (inertParam q s) ^ 2`. -/
theorem quadInertParam_eq_sq {q : ℝ} (hq : 0 < q) (s : ℂ) :
    quadInertParam q s = (inertParam q s) ^ 2 := quadInertParam_eq_sq_of_nonneg hq.le s
/-- Specialization of `quadInertParam_eq_sq` to local residue cardinalities `1 < q`. -/
theorem quadInertParam_eq_sq_of_one_lt {q : ℝ} (hq : 1 < q) (s : ℂ) :
    quadInertParam q s = (inertParam q s) ^ 2 := quadInertParam_eq_sq (zero_lt_one.trans hq) s
/-- Exponent-doubling identity `inertParam q (2 * s) = (inertParam q s) ^ 2`. -/
theorem inertParam_two_mul (q : ℝ) (s : ℂ) : inertParam q (2 * s) = (inertParam q s) ^ 2 := by
  have h2 : -(2 * s) = ((2 : ℕ) : ℂ) * (-s) := by
    push_cast
    ring
  rw [inertParam, inertParam, h2, Complex.cpow_nat_mul]
/-- Equivalence between squaring `q ↦ q^2` and doubling `s ↦ 2 * s` when `0 < q`. -/
theorem quadInertParam_eq_inertParam_two_mul {q : ℝ} (hq : 0 < q) (s : ℂ) :
    quadInertParam q s = inertParam q (2 * s) := by
  rw [quadInertParam_eq_sq hq, inertParam_two_mul]
/-- Non-vanishing of `inertParam q s` across the entire `s`-plane when `0 < q`. -/
theorem inertParam_ne_zero {q : ℝ} (hq : 0 < q) (s : ℂ) : inertParam q s ≠ 0 := by
  rw [inertParam, Complex.cpow_ne_zero_iff]
  exact Or.inl (Complex.ofReal_ne_zero.mpr hq.ne')
/-- Exact complex norm `‖inertParam q s‖ = q ^ (-s.re)` for `0 < q`. -/
theorem norm_inertParam {q : ℝ} (hq : 0 < q) (s : ℂ) : ‖inertParam q s‖ = q ^ (-s.re) := by
  rw [inertParam, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]
/-- Strict contraction `‖inertParam q s‖ < 1` in the right half-plane `0 < s.re` for `1 < q`. -/
theorem norm_inertParam_lt_one {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖inertParam q s‖ < 1 := by
  rw [norm_inertParam (zero_lt_one.trans hq)]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)
/-- Inverse local Euler factor $P_v(M, s) = (\mathrm{revCharPoly}\,M)(q^{-s})$ on `ℂ`. -/
noncomputable def invLocalEuler (q : ℝ) (s : ℂ) (M : Matrix ι ι ℂ) : ℂ :=
  (revCharPoly M).eval (inertParam q s)
/-- Local complex Euler factor $L_v(M, s) = \det(I - q^{-s} M)^{-1} \in \mathbb{C}$. -/
noncomputable def localEuler (q : ℝ) (s : ℂ) (M : Matrix ι ι ℂ) : ℂ := (invLocalEuler q s M)⁻¹
/-- Determinant formula `invLocalEuler q s M = (1 - inertParam q s • M).det`. -/
theorem invLocalEuler_eq_det (q : ℝ) (s : ℂ) (M : Matrix ι ι ℂ) :
    invLocalEuler q s M = (1 - inertParam q s • M).det := eval_revCharPoly M (inertParam q s)
/-- Normalization `invLocalEuler q s 0 = 1`. -/
@[simp] theorem invLocalEuler_zero (q : ℝ) (s : ℂ) :
    invLocalEuler q s (0 : Matrix ι ι ℂ) = 1 := by simp [invLocalEuler]
/-- Normalization `localEuler q s 0 = 1`. -/
@[simp] theorem localEuler_zero (q : ℝ) (s : ℂ) :
    localEuler q s (0 : Matrix ι ι ℂ) = 1 := by simp [localEuler]
/-- Transpose invariance of `invLocalEuler`. -/
@[simp] theorem invLocalEuler_transpose (q : ℝ) (s : ℂ) (M : Matrix ι ι ℂ) :
    invLocalEuler q s M.transpose = invLocalEuler q s M := by simp [invLocalEuler]
/-- Transpose invariance of `localEuler`. -/
@[simp] theorem localEuler_transpose (q : ℝ) (s : ℂ) (M : Matrix ι ι ℂ) :
    localEuler q s M.transpose = localEuler q s M := by simp [localEuler]
/-- Similarity invariance of `invLocalEuler` under `Matrix.GeneralLinearGroup ι ℂ`. -/
theorem invLocalEuler_conj_generalLinearGroup (q : ℝ) (s : ℂ)
    (P : Matrix.GeneralLinearGroup ι ℂ) (M : Matrix ι ι ℂ) :
    invLocalEuler q s (P.val * M * P⁻¹.val) = invLocalEuler q s M := by
  rw [invLocalEuler, revCharPoly_conj_generalLinearGroup, invLocalEuler]
/-- Similarity invariance of `localEuler` under `Matrix.GeneralLinearGroup ι ℂ`. -/
theorem localEuler_conj_generalLinearGroup (q : ℝ) (s : ℂ)
    (P : Matrix.GeneralLinearGroup ι ℂ) (M : Matrix ι ι ℂ) :
    localEuler q s (P.val * M * P⁻¹.val) = localEuler q s M := by
  rw [localEuler, invLocalEuler_conj_generalLinearGroup, localEuler]
/-- Quadratic `invLocalEuler` identity on any matrix `T` when `0 < q`. -/
theorem invLocalEuler_sq_mul_eq {q : ℝ} (hq : 0 < q) (s : ℂ) (T : Matrix ι ι ℂ) :
    invLocalEuler (q ^ 2) s (T * T) =
      invLocalEuler q s T * invLocalEuler q s (-T) := by
  rw [invLocalEuler, invLocalEuler, invLocalEuler, ← quadInertParam_eq_inertParam_sq_base,
    quadInertParam_eq_sq hq, eval_revCharPoly_mul_neg]
/-- Universal quadratic Euler-factor identity for `localEuler` on any matrix `T` when `0 < q`. -/
theorem localEuler_sq_mul_eq {q : ℝ} (hq : 0 < q) (s : ℂ) (T : Matrix ι ι ℂ) :
    localEuler (q ^ 2) s (T * T) =
      localEuler q s T * localEuler q s (-T) := by
  rw [localEuler, localEuler, localEuler, invLocalEuler_sq_mul_eq hq, mul_inv_rev, mul_comm]
/-- Simultaneous non-vanishing characterization for `invLocalEuler (q ^ 2) s (T * T)`. -/
theorem invLocalEuler_sq_ne_zero_iff {q : ℝ} (hq : 0 < q) (s : ℂ) (T : Matrix ι ι ℂ) :
    invLocalEuler (q ^ 2) s (T * T) ≠ 0 ↔
      invLocalEuler q s T ≠ 0 ∧ invLocalEuler q s (-T) ≠ 0 := by
  rw [invLocalEuler_sq_mul_eq hq, mul_ne_zero_iff]
/-- Inverse Asai Euler factorization for `0 < q` and all `s : ℂ`. -/
theorem invLocalEuler_asai_factorization_of_pos {q : ℝ} (hq : 0 < q) (s : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    invLocalEuler (q ^ 2) s (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) =
      invLocalEuler q s (twistedAsaiOp A B) * invLocalEuler q s (-twistedAsaiOp A B) := by
  rw [← twistedAsaiOp_mul_self, invLocalEuler_sq_mul_eq hq]
/-- **Exact Complex Analytic Inverse Asai Euler Factorization** for `1 < q` and all `s : ℂ`. -/
theorem invLocalEuler_asai_factorization {q : ℝ} (hq : 1 < q) (s : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    invLocalEuler (q ^ 2) s (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) =
      invLocalEuler q s (twistedAsaiOp A B) * invLocalEuler q s (-twistedAsaiOp A B) :=
  invLocalEuler_asai_factorization_of_pos (zero_lt_one.trans hq) s A B
/-- Complex analytic Asai Euler factorization for `0 < q` and all `s : ℂ`. -/
theorem localEuler_asai_factorization_of_pos {q : ℝ} (hq : 0 < q) (s : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    localEuler (q ^ 2) s (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) =
      localEuler q s (twistedAsaiOp A B) * localEuler q s (-twistedAsaiOp A B) := by
  rw [← twistedAsaiOp_mul_self, localEuler_sq_mul_eq hq]
/-- **Exact Complex Analytic Asai Euler Factorization** (Goldberg 1994, §§3--5): for `1 < q`,
ALL `s : ℂ`, and ALL `A B : Matrix (Fin n) (Fin n) ℂ`,
`localEuler (q ^ 2) s ((A * B) ⊗ (B * A))` equals
`localEuler q s (twistedAsaiOp A B) * localEuler q s (-twistedAsaiOp A B)`. -/
theorem localEuler_asai_factorization {q : ℝ} (hq : 1 < q) (s : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    localEuler (q ^ 2) s (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) =
      localEuler q s (twistedAsaiOp A B) * localEuler q s (-twistedAsaiOp A B) :=
  localEuler_asai_factorization_of_pos (zero_lt_one.trans hq) s A B
/-- Simultaneous non-vanishing / pole-matching equivalence for inverse Asai Euler factors. -/
theorem invLocalEuler_asai_ne_zero_iff {q : ℝ} (hq : 1 < q) (s : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    invLocalEuler (q ^ 2) s (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) ≠ 0 ↔
      invLocalEuler q s (twistedAsaiOp A B) ≠ 0 ∧
        invLocalEuler q s (-twistedAsaiOp A B) ≠ 0 := by
  rw [invLocalEuler_asai_factorization hq, mul_ne_zero_iff]
/-- Simultaneous non-vanishing equivalence for the reciprocal `localEuler` factors. -/
theorem localEuler_asai_ne_zero_iff {q : ℝ} (hq : 1 < q) (s : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    localEuler (q ^ 2) s (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) ≠ 0 ↔
      localEuler q s (twistedAsaiOp A B) ≠ 0 ∧
        localEuler q s (-twistedAsaiOp A B) ≠ 0 := by
  simp [localEuler, invLocalEuler_asai_ne_zero_iff hq]
/-- Genuine two-sided multiplicative inverse cancellation away from Euler poles. -/
theorem invLocalEuler_mul_localEuler_asai {q : ℝ} (hq : 1 < q) (s : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (h1 : invLocalEuler q s (twistedAsaiOp A B) ≠ 0)
    (h2 : invLocalEuler q s (-twistedAsaiOp A B) ≠ 0) :
    invLocalEuler (q ^ 2) s (Matrix.kroneckerMap (· * ·) (A * B) (B * A)) *
        (localEuler q s (twistedAsaiOp A B) * localEuler q s (-twistedAsaiOp A B)) = 1 := by
  rw [← localEuler_asai_factorization hq]
  exact mul_inv_cancel₀ ((invLocalEuler_asai_ne_zero_iff hq s A B).mpr ⟨h1, h2⟩)
/-- Twisted-conjugation invariance of `invLocalEuler q s (twistedAsaiOp A B)`. -/
theorem invLocalEuler_twistedAsaiOp_twistedConj (q : ℝ) (s : ℂ)
    (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    invLocalEuler q s (twistedAsaiOp (H₁.val * A * H₂⁻¹.val) (H₂.val * B * H₁⁻¹.val)) =
      invLocalEuler q s (twistedAsaiOp A B) := by
  rw [invLocalEuler, revCharPoly_twistedAsaiOp_twistedConj, invLocalEuler]
/-- Twisted-conjugation invariance of the untwisted complex Asai Euler factor. -/
theorem localEuler_twistedAsaiOp_twistedConj (q : ℝ) (s : ℂ)
    (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    localEuler q s (twistedAsaiOp (H₁.val * A * H₂⁻¹.val) (H₂.val * B * H₁⁻¹.val)) =
      localEuler q s (twistedAsaiOp A B) := by
  rw [localEuler, invLocalEuler_twistedAsaiOp_twistedConj, localEuler]
/-- Twisted-conjugation invariance of the quadratic-character-twisted complex Asai Euler factor. -/
theorem localEuler_neg_twistedAsaiOp_twistedConj (q : ℝ) (s : ℂ)
    (H₁ H₂ : Matrix.GeneralLinearGroup (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    localEuler q s (-twistedAsaiOp (H₁.val * A * H₂⁻¹.val) (H₂.val * B * H₁⁻¹.val)) =
      localEuler q s (-twistedAsaiOp A B) := by
  rw [localEuler, invLocalEuler, revCharPoly_neg_twistedAsaiOp_twistedConj, localEuler,
    invLocalEuler]
/-- Non-vanishing of `invLocalEuler q s (Matrix.diagonal d)` on `0 < s.re` when `‖d i‖ ≤ 1`. -/
theorem invLocalEuler_diagonal_ne_zero_of_norm_le_one {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hs : 0 < s.re) {d : ι → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) :
    invLocalEuler q s (Matrix.diagonal d) ≠ 0 := by
  rw [invLocalEuler, revCharPoly_diagonal, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  intro hsub
  have heq : d i * inertParam q s = 1 := (sub_eq_zero.mp hsub).symm
  have hnorm : ‖d i * inertParam q s‖ = 1 := by rw [heq, norm_one]
  have hlt : ‖d i * inertParam q s‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd i)).trans_lt (norm_inertParam_lt_one hq hs)
  exact hlt.ne hnorm
/-- Tempered Satake non-vanishing on $\mathrm{Re}(s) > 0$: for diagonal Satake parameters `a, b`
with `‖a i‖ ≤ 1` and `‖b i‖ ≤ 1`, both Asai inverse Euler factors are non-vanishing. -/
theorem invLocalEuler_asai_diagonal_ne_zero_of_norm_le_one {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hs : 0 < s.re) {a b : Fin n → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    invLocalEuler q s (twistedAsaiOp (Matrix.diagonal a) (Matrix.diagonal b)) ≠ 0 ∧
      invLocalEuler q s (-twistedAsaiOp (Matrix.diagonal a) (Matrix.diagonal b)) ≠ 0 := by
  rw [← invLocalEuler_asai_ne_zero_iff hq, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_kronecker_diagonal]
  refine invLocalEuler_diagonal_ne_zero_of_norm_le_one (one_lt_pow₀ hq two_ne_zero) hs fun p => ?_
  calc
    ‖(a p.1 * b p.1) * (b p.2 * a p.2)‖
        = (‖a p.1‖ * ‖b p.1‖) * (‖b p.2‖ * ‖a p.2‖) := by simp only [norm_mul]
    _ ≤ (1 * 1) * (1 * 1) := by
          gcongr
          · exact ha p.1
          · exact hb p.1
          · exact hb p.2
          · exact ha p.2
    _ = 1 := by norm_num
/-- Non-vanishing of both reciprocal `localEuler` Asai factors on `0 < s.re` for tempered diagonal
Satake parameters (`‖a i‖ ≤ 1`, `‖b i‖ ≤ 1`) and `1 < q`. -/
theorem localEuler_twistedAsaiOp_diagonal_ne_zero {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hs : 0 < s.re) {a b : Fin n → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    localEuler q s (twistedAsaiOp (Matrix.diagonal a) (Matrix.diagonal b)) ≠ 0 ∧
      localEuler q s (-twistedAsaiOp (Matrix.diagonal a) (Matrix.diagonal b)) ≠ 0 := by
  obtain ⟨h1, h2⟩ := invLocalEuler_asai_diagonal_ne_zero_of_norm_le_one hq hs ha hb
  exact ⟨inv_ne_zero h1, inv_ne_zero h2⟩

end InertComplexEulerFactors

/-! ### Concrete witnesses in ranks 1, 2, 3 and split-place sharpness -/

section WitnessesAndSharpness

/-- Rank-1 scalar matrix `Matrix.of fun _ _ : Fin 1 => a`. -/
def scalarMat1 {C : Type*} (a : C) : Matrix (Fin 1) (Fin 1) C := Matrix.of fun _ _ => a
/-- Rank-1 closed form `revCharPoly (twistedAsaiOp (scalarMat1 a) (scalarMat1 b))`. -/
theorem revCharPoly_twistedAsaiOp_scalarMat1 {C : Type*} [CommRing C] (a b : C) :
    revCharPoly (twistedAsaiOp (scalarMat1 a) (scalarMat1 b)) =
      1 - Polynomial.C (a * b) * Polynomial.X := by
  let e : Fin 1 × Fin 1 ≃ Fin 1 := finProdFinEquiv
  rw [← revCharPoly_reindex e, revCharPoly_eq_det_revCharMatrix, Matrix.det_fin_one]
  have he0 : e.symm 0 = (0, 0) := by decide
  simp [he0, scalarMat1]
/-- Rank-1 closed form for the Kronecker Rankin--Selberg operator of `scalarMat1`. -/
theorem revCharPoly_kronecker_scalarMat1 {C : Type*} [CommRing C] (a b : C) :
    revCharPoly (Matrix.kroneckerMap (· * ·)
        (scalarMat1 a * scalarMat1 b) (scalarMat1 b * scalarMat1 a)) =
      1 - Polynomial.C ((a * b) ^ 2) * Polynomial.X := by
  let e : Fin 1 × Fin 1 ≃ Fin 1 := finProdFinEquiv
  rw [← revCharPoly_reindex e, revCharPoly_eq_det_revCharMatrix, Matrix.det_fin_one]
  have he0 : e.symm 0 = (0, 0) := by decide
  simp [he0, scalarMat1, Matrix.mul_apply, sq, mul_comm b a]
/-- Explicit evaluation `inertParam 3 1 = 1 / 3` in `ℂ`. -/
theorem inertParam_three_one : inertParam 3 1 = (1 / 3 : ℂ) := by
  rw [inertParam, Complex.cpow_neg, Complex.cpow_one]
  norm_num
/-- Explicit evaluation `inertParam 3 2 = 1 / 9` in `ℂ`. -/
theorem inertParam_three_two : inertParam 3 2 = (1 / 9 : ℂ) := by
  rw [inertParam, Complex.cpow_neg, Complex.cpow_ofNat]
  norm_num
/-- Explicit quadratic inert parameter evaluation `quadInertParam 3 2 = 1 / 81` in `ℂ`. -/
theorem quadInertParam_three_two : quadInertParam 3 2 = (1 / 81 : ℂ) := by
  rw [quadInertParam_eq_sq (by norm_num : (0 : ℝ) < 3), inertParam_three_two]
  norm_num
/-- Rank-1 complex Euler-factor witness at `q = 3`, `s = 2`: `(9 / 8) * (9 / 10) = 81 / 80`. -/
theorem localEuler_fin_one_q3_s2 :
    localEuler 3 2 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (9 / 8 : ℂ) ∧
      localEuler 3 2 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (9 / 10 : ℂ) ∧
      localEuler (3 ^ 2) 2 (Matrix.kroneckerMap (· * ·)
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) =
        (81 / 80 : ℂ) := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) = scalarMat1 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hp : localEuler 3 2 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (9 / 8 : ℂ) := by
    rw [localEuler, invLocalEuler, h1, revCharPoly_twistedAsaiOp_scalarMat1, inertParam_three_two]
    simp
    norm_num
  have hm : localEuler 3 2 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (9 / 10 : ℂ) := by
    rw [localEuler, invLocalEuler, ← twistedAsaiOp_neg_left, h1]
    have hneg1 : (-scalarMat1 (1 : ℂ)) = scalarMat1 (-1 : ℂ) := Matrix.ext fun _ _ => rfl
    rw [hneg1, revCharPoly_twistedAsaiOp_scalarMat1, inertParam_three_two]
    simp
    norm_num
  refine ⟨hp, hm, ?_⟩
  have hfac := localEuler_asai_factorization (by norm_num : (1 : ℝ) < 3) 2
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
  rw [hfac, hp, hm]
  norm_num
/-- Concrete non-diagonal $2 \times 2$ matrix $\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$. -/
def witnessA2 {C : Type*} [CommRing C] : Matrix (Fin 2) (Fin 2) C :=
  Matrix.diagonal ![1, 2] + Matrix.single 0 1 1
/-- Concrete non-diagonal $2 \times 2$ matrix $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
def witnessB2 {C : Type*} [CommRing C] : Matrix (Fin 2) (Fin 2) C := 1 + Matrix.single 1 0 1
/-- Non-diagonality of `witnessA2`: distinct from `Matrix.diagonal d` for every `d`. -/
theorem witnessA2_ne_diagonal {C : Type*} [CommRing C] [Nontrivial C] (d : Fin 2 → C) :
    (witnessA2 : Matrix (Fin 2) (Fin 2) C) ≠ Matrix.diagonal d := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) C => M 0 1) h
  simp [witnessA2] at h01
/-- Non-diagonality of `witnessB2`: distinct from `Matrix.diagonal d` for every `d`. -/
theorem witnessB2_ne_diagonal {C : Type*} [CommRing C] [Nontrivial C] (d : Fin 2 → C) :
    (witnessB2 : Matrix (Fin 2) (Fin 2) C) ≠ Matrix.diagonal d := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) C => M 1 0) h
  simp [witnessB2] at h10
/-- Non-commutativity of `witnessA2` and `witnessB2` over `ℤ` (`2 ≠ 1` at `(0, 0)`). -/
theorem witnessA2_mul_witnessB2_ne_comm_int :
    (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) * witnessB2 ≠
      (witnessB2 : Matrix (Fin 2) (Fin 2) ℤ) * witnessA2 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp [witnessA2, witnessB2, Matrix.mul_apply, Fin.sum_univ_two] at h00
/-- Trace `4` and determinant `2` of `witnessA2 * witnessB2` over any commutative ring `C`. -/
theorem trace_and_det_witnessA2_mul_witnessB2 {C : Type*} [CommRing C] :
    ((witnessA2 : Matrix (Fin 2) (Fin 2) C) * witnessB2).trace = 4 ∧
      ((witnessA2 : Matrix (Fin 2) (Fin 2) C) * witnessB2).det = 2 := by
  constructor
  · simp [witnessA2, witnessB2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [witnessA2, witnessB2, Matrix.det_fin_two]
/-- Closed-form degree-4 polynomial for `revCharPoly (twistedAsaiOp witnessA2 witnessB2)`. -/
theorem revCharPoly_twistedAsaiOp_witness2 {C : Type*} [CommRing C] :
    revCharPoly (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) C) witnessB2) =
      1 - 4 * Polynomial.X + 8 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 := by
  obtain ⟨htr, hdet⟩ := trace_and_det_witnessA2_mul_witnessB2 (C := C)
  rw [revCharPoly_twistedAsaiOp_fin_two, revCharPoly_fin_two, htr, hdet]
  simp only [map_ofNat]
  ring
/-- Closed-form degree-4 polynomial for `revCharPoly (-twistedAsaiOp witnessA2 witnessB2)`. -/
theorem revCharPoly_neg_twistedAsaiOp_witness2 {C : Type*} [CommRing C] :
    revCharPoly (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) C) witnessB2) =
      1 + 4 * Polynomial.X - 8 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 := by
  rw [revCharPoly_neg_eq_comp_neg_X, revCharPoly_twistedAsaiOp_witness2]
  simp
  ring
/-- Concrete non-diagonal $2 \times 2$ Asai polynomial factorization witness over `ℤ`. -/
theorem revCharPoly_witness2_asai_factorization_int :
    revCharPoly (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) *
        revCharPoly (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) =
      1 - 16 * Polynomial.X ^ 2 + 56 * Polynomial.X ^ 4 -
        64 * Polynomial.X ^ 6 + 16 * Polynomial.X ^ 8 ∧
      (revCharPoly (Matrix.kroneckerMap (· * ·)
        ((witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) * witnessB2)
        (witnessB2 * witnessA2))).comp (Polynomial.X ^ 2) =
      1 - 16 * Polynomial.X ^ 2 + 56 * Polynomial.X ^ 4 -
        64 * Polynomial.X ^ 6 + 16 * Polynomial.X ^ 8 := by
  have hprod :
      revCharPoly (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) *
          revCharPoly (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) =
        1 - 16 * Polynomial.X ^ 2 + 56 * Polynomial.X ^ 4 -
          64 * Polynomial.X ^ 6 + 16 * Polynomial.X ^ 8 := by
    rw [revCharPoly_twistedAsaiOp_witness2, revCharPoly_neg_twistedAsaiOp_witness2]
    ring
  refine ⟨hprod, ?_⟩
  rw [← revCharPoly_twistedAsaiOp_mul_neg]
  exact hprod
/-- Concrete non-diagonal $2 \times 2$ Asai polynomial witness over `ℚ`. -/
theorem revCharPoly_witness2_asai_factorization_rat :
    revCharPoly (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℚ) witnessB2) *
        revCharPoly (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℚ) witnessB2) =
      (revCharPoly (Matrix.kroneckerMap (· * ·)
        ((witnessA2 : Matrix (Fin 2) (Fin 2) ℚ) * witnessB2)
        (witnessB2 * witnessA2))).comp (Polynomial.X ^ 2) ∧
      (revCharPoly (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℚ) witnessB2)).eval
        (1 / 9 : ℚ) = 3713 / 6561 := by
  refine ⟨revCharPoly_twistedAsaiOp_mul_neg _ _, ?_⟩
  rw [revCharPoly_twistedAsaiOp_witness2]
  simp
  norm_num
/-- Concrete non-diagonal $2 \times 2$ complex analytic Euler witness at `q = 3`, `s = 2`:
`6561 / 3713 * (6561 / 9401) = 43046721 / 34905913`. -/
theorem localEuler_witness2_q3_s2 :
    localEuler 3 2 (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℂ) witnessB2) =
        (6561 / 3713 : ℂ) ∧
      localEuler 3 2 (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℂ) witnessB2) =
        (6561 / 9401 : ℂ) ∧
      localEuler (3 ^ 2) 2 (Matrix.kroneckerMap (· * ·)
        ((witnessA2 : Matrix (Fin 2) (Fin 2) ℂ) * witnessB2)
        (witnessB2 * witnessA2)) = (43046721 / 34905913 : ℂ) := by
  have hp : localEuler 3 2
      (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℂ) witnessB2) = (6561 / 3713 : ℂ) := by
    rw [localEuler, invLocalEuler, revCharPoly_twistedAsaiOp_witness2, inertParam_three_two]
    simp
    norm_num
  have hm : localEuler 3 2
      (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℂ) witnessB2) = (6561 / 9401 : ℂ) := by
    rw [localEuler, invLocalEuler, revCharPoly_neg_twistedAsaiOp_witness2, inertParam_three_two]
    simp
    norm_num
  refine ⟨hp, hm, ?_⟩
  have hfac := localEuler_asai_factorization (by norm_num : (1 : ℝ) < 3) 2
    (witnessA2 : Matrix (Fin 2) (Fin 2) ℂ) witnessB2
  rw [hfac, hp, hm]
  norm_num
/-- Concrete non-diagonal $3 \times 3$ upper bidiagonal matrix over any commutative ring `C`. -/
def witnessA3 {C : Type*} [CommRing C] : Matrix (Fin 3) (Fin 3) C :=
  Matrix.diagonal ![1, 2, 3] + Matrix.single 0 1 1 + Matrix.single 1 2 1
/-- Concrete non-diagonal $3 \times 3$ lower unipotent matrix over any commutative ring `C`. -/
def witnessB3 {C : Type*} [CommRing C] : Matrix (Fin 3) (Fin 3) C :=
  1 + Matrix.single 1 0 1 + Matrix.single 2 1 1
/-- Non-diagonality of `witnessA3`: distinct from `Matrix.diagonal d` for every `d`. -/
theorem witnessA3_ne_diagonal {C : Type*} [CommRing C] [Nontrivial C] (d : Fin 3 → C) :
    (witnessA3 : Matrix (Fin 3) (Fin 3) C) ≠ Matrix.diagonal d := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) C => M 0 1) h
  simp [witnessA3] at h01
/-- Concrete rank-3 ($9 \times 9$ operator) witness over `ℤ`: non-commutativity, trace `8`,
squared trace `64`, and exact polynomial factorization. -/
theorem revCharPoly_witness3_asai_factorization_int :
    (witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) * witnessB3 ≠
        (witnessB3 : Matrix (Fin 3) (Fin 3) ℤ) * witnessA3 ∧
      (twistedAsaiOp (witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) witnessB3).trace = 8 ∧
      (twistedAsaiOp (witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) witnessB3 *
        twistedAsaiOp (witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) witnessB3).trace = 64 ∧
      revCharPoly (twistedAsaiOp (witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) witnessB3) *
        revCharPoly (-twistedAsaiOp (witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) witnessB3) =
        (revCharPoly (Matrix.kroneckerMap (· * ·)
          ((witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) * witnessB3)
          (witnessB3 * witnessA3))).comp (Polynomial.X ^ 2) := by
  have hne : (witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) * witnessB3 ≠
      (witnessB3 : Matrix (Fin 3) (Fin 3) ℤ) * witnessA3 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
    simp [witnessA3, witnessB3, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have htr : ((witnessA3 : Matrix (Fin 3) (Fin 3) ℤ) * witnessB3).trace = 8 := by
    simp [witnessA3, witnessB3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hne, ?_, ?_, revCharPoly_twistedAsaiOp_mul_neg _ _⟩
  · rw [trace_twistedAsaiOp, htr]
  · rw [trace_twistedAsaiOp_sq, htr]
    norm_num
/-- Concrete rank-3 complex Euler-factor witness at `q = 3`, `s = 2` over `ℂ`. -/
theorem localEuler_witness3_q3_s2 : localEuler (3 ^ 2) 2 (Matrix.kroneckerMap (· * ·)
        ((witnessA3 : Matrix (Fin 3) (Fin 3) ℂ) * witnessB3) (witnessB3 * witnessA3)) =
      localEuler 3 2 (twistedAsaiOp (witnessA3 : Matrix (Fin 3) (Fin 3) ℂ) witnessB3) *
        localEuler 3 2 (-twistedAsaiOp (witnessA3 : Matrix (Fin 3) (Fin 3) ℂ) witnessB3) :=
  localEuler_asai_factorization (by norm_num : (1 : ℝ) < 3) 2 witnessA3 witnessB3
/-- **Polynomial Split-vs-Inert Sharpness Counterexample**: omitting `.comp (Polynomial.X ^ 2)`
falsifies the Asai polynomial factorization even for `n = 1`, `A = 1`, `B = 1` over `ℤ`. -/
theorem revCharPoly_twistedAsaiOp_mul_neg_ne_unsquared_fin_one :
    revCharPoly (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) *
        revCharPoly (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) ≠
      revCharPoly (Matrix.kroneckerMap (· * ·)
        ((1 : Matrix (Fin 1) (Fin 1) ℤ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℤ) * 1)) := by
  intro h
  have hc1 := congrArg (fun p : Polynomial ℤ => p.coeff 1) h
  have hlhs : (revCharPoly (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) *
      revCharPoly (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℤ) 1)).coeff 1 = 0 :=
    coeff_revCharPoly_mul_neg_odd (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) 0
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℤ) = scalarMat1 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  rw [hlhs, h1, revCharPoly_kronecker_scalarMat1] at hc1
  simp [Polynomial.coeff_one] at hc1
/-- Non-diagonal rank-2 sharpness counterexample: omitting `.comp (Polynomial.X ^ 2)` also fails
for `(witnessA2, witnessB2)` over `ℤ` (`0 ≠ -16` at degree `1`). -/
theorem revCharPoly_twistedAsaiOp_mul_neg_ne_unsquared_witness2 :
    revCharPoly (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) *
        revCharPoly (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) ≠
      revCharPoly (Matrix.kroneckerMap (· * ·)
        ((witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) * witnessB2) (witnessB2 * witnessA2)) := by
  intro h
  have hc1 := congrArg (fun p : Polynomial ℤ => p.coeff 1) h
  have hlhs : (revCharPoly (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) *
      revCharPoly (-twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2)).coeff 1 = 0 :=
    coeff_revCharPoly_mul_neg_odd
      (twistedAsaiOp (witnessA2 : Matrix (Fin 2) (Fin 2) ℤ) witnessB2) 0
  rw [hlhs, revCharPoly_coeff_one, Matrix.trace_kronecker,
    Matrix.trace_mul_comm (witnessB2 : Matrix (Fin 2) (Fin 2) ℤ) witnessA2,
    (trace_and_det_witnessA2_mul_witnessB2 (C := ℤ)).1] at hc1
  norm_num at hc1
/-- **Analytic Residue-Degree Sharpness Counterexample (`invLocalEuler`, `q = 3`, `s = 1`)**:
`(1 - 3⁻¹)(1 + 3⁻¹) = 8 / 9 = 1 - (3^2)⁻¹`, whereas un-squared `q = 3` gives `2 / 3 ≠ 8 / 9`. -/
theorem invLocalEuler_unsquared_ne_asai_product_q3_s1 :
    invLocalEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
        invLocalEuler 3 1 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (8 / 9 : ℂ) ∧
      invLocalEuler 3 1 (Matrix.kroneckerMap (· * ·)
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) =
        (2 / 3 : ℂ) ∧
      invLocalEuler 3 1 (Matrix.kroneckerMap (· * ·)
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) ≠
        invLocalEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
          invLocalEuler 3 1 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) = scalarMat1 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hfac := invLocalEuler_asai_factorization (by norm_num : (1 : ℝ) < 3) 1
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
  have hprod : invLocalEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
      invLocalEuler 3 1 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (8 / 9 : ℂ) := by
    rw [← hfac, invLocalEuler, ← quadInertParam_eq_inertParam_sq_base,
      quadInertParam_eq_sq (by norm_num : (0 : ℝ) < 3), inertParam_three_one,
      h1, revCharPoly_kronecker_scalarMat1]
    simp
    norm_num
  have hunsq : invLocalEuler 3 1 (Matrix.kroneckerMap (· * ·)
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) =
      (2 / 3 : ℂ) := by
    rw [invLocalEuler, inertParam_three_one, h1, revCharPoly_kronecker_scalarMat1]
    simp
    norm_num
  refine ⟨hprod, hunsq, ?_⟩
  rw [hunsq, hprod]
  norm_num
/-- **Analytic Residue-Degree Sharpness Counterexample (`localEuler`, `q = 3`, `s = 1`)**:
`localEuler` with un-squared base `q = 3` gives `3 / 2 ≠ 9 / 8`. -/
theorem localEuler_unsquared_ne_asai_product_q3_s1 : localEuler 3 1 (Matrix.kroneckerMap (· * ·)
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) ≠
      localEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
        localEuler 3 1 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) := by
  obtain ⟨hprod, hunsq, _⟩ := invLocalEuler_unsquared_ne_asai_product_q3_s1
  rw [localEuler, hunsq, localEuler, localEuler, ← mul_inv, hprod]
  norm_num
/-- **Analytic Residue-Degree Sharpness Counterexample (`localEuler`, `q = 3`, `s = 2`)**:
at `q = 3, s = 2`, un-squared `localEuler 3 2` equals `9 / 8 ≠ 81 / 80`. -/
theorem localEuler_unsquared_ne_asai_product_q3_s2 : localEuler 3 2 (Matrix.kroneckerMap (· * ·)
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) ≠
      localEuler 3 2 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
        localEuler 3 2 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) := by
  obtain ⟨hp, hm, _⟩ := localEuler_fin_one_q3_s2
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) = scalarMat1 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hunsq : localEuler 3 2 (Matrix.kroneckerMap (· * ·)
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) =
      (9 / 8 : ℂ) := by
    rw [localEuler, invLocalEuler, inertParam_three_two, h1, revCharPoly_kronecker_scalarMat1]
    simp
    norm_num
  rw [hunsq, hp, hm]
  norm_num
/-- **Quadratic-Character Sign-Twist Sharpness Counterexample**: replacing `-twistedAsaiOp` by a
second untwisted copy `twistedAsaiOp` fails (`9 / 4 ≠ 9 / 8` at `q = 3`, `s = 1`). -/
theorem localEuler_untwisted_sq_ne_asai_product_q3_s1 :
    localEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
        localEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) ≠
      localEuler (3 ^ 2) 1 (Matrix.kroneckerMap (· * ·)
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) = scalarMat1 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hp : localEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (3 / 2 : ℂ) := by
    rw [localEuler, invLocalEuler, inertParam_three_one, h1, revCharPoly_twistedAsaiOp_scalarMat1]
    simp
    norm_num
  obtain ⟨hprod, _, _⟩ := invLocalEuler_unsquared_ne_asai_product_q3_s1
  have hrhs : localEuler 3 1 (twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
      localEuler 3 1 (-twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) = (9 / 8 : ℂ) := by
    rw [localEuler, localEuler, ← mul_inv, hprod]
    norm_num
  have hfac := localEuler_asai_factorization (by norm_num : (1 : ℝ) < 3) 1
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
  rw [hfac, hrhs, hp]
  norm_num

end WitnessesAndSharpness

end AsaiTensorFactorization.QuadraticEulerIdentity

end
