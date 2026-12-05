module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Geometric Frobenius Characteristic Polynomials and Trace-Power Rigidity

In the arithmetic geometry of Shimura varieties at an unramified place $v$ (R. E. Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5** (1992), 373–444;
M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals of
Mathematics Studies **151**, Princeton University Press, 2001, Chapter V), local Hasse–Weil and
Grothendieck–Verdier $L$-factors are governed by the reciprocal Euler polynomial
$\det(1 - T \cdot F_v)$ of the geometric Frobenius operator $F_v$, while the Lefschetz–Grothendieck
and Arthur–Selberg trace formulas evaluate the Frobenius power traces $\mathrm{tr}(F_v^m)$ for
$m \ge 1$. Recovering the unramified Satake parameters and the exact characteristic polynomial
$\det(X I - F_v) = \prod_{i=1}^n (X - \beta_i)$ from those finite-window power traces rests on the
algebraic interplay between reciprocal characteristic polynomials, elementary symmetric functions,
and the Newton–Girard identities in characteristic zero.

## Main declarations

* Reciprocal Euler polynomial & coefficient duality:
  `frobeniusEulerPoly`, `frobeniusEulerPoly_def`, `frobeniusEulerPoly_eq_charpolyRev`,
  `frobeniusEulerPoly_eq_reverse_charpoly`, `frobeniusEulerPoly_eq_reflect_charpoly`,
  `coeff_frobeniusEulerPoly_zero`, `eval_one_frobeniusEulerPoly`,
  `frobeniusEulerPoly_zero`, `frobeniusEulerPoly_one`, `frobeniusEulerPoly_transpose`,
  `frobeniusEulerPoly_map`, `coeff_frobeniusEulerPoly_eq_coeff_charpoly`,
  `coeff_frobeniusEulerPoly_of_gt`, `degree_frobeniusEulerPoly_le`,
  `frobeniusEulerPoly_eq_sum_charpoly_coeff`, `frobeniusEulerPoly_eq_iff`,
  `charpoly_coeff_pred_eq_neg_trace`, `charpoly_coeff_zero_eq_sign_det`,
  `coeff_frobeniusEulerPoly_one`, `coeff_frobeniusEulerPoly_one_of_one_le`,
  `coeff_frobeniusEulerPoly_dim`, `coeff_frobeniusEulerPoly_eq_signed_sum_minors`,
  `charpoly_units_inv_eq_frobeniusEulerPoly`, `charpoly_toMatrix_fin`,
  `frobeniusEulerPoly_toMatrix_fin`.
* Similarity invariance & diagonal / upper-triangular spectra:
  `charpoly_units_conj_eq`, `frobeniusEulerPoly_units_conj`, `units_conj_pow`,
  `trace_units_conj_pow`, `det_units_conj`, `frobeniusEulerPoly_mul_comm`,
  `charpoly_diagonal_eq_prod`, `frobeniusEulerPoly_diagonal`, `trace_diagonal_pow`,
  `charpoly_of_isUpperTriangular_eq_prod`, `frobeniusEulerPoly_of_isUpperTriangular`,
  `isUpperTriangular_pow`, `pow_diag_of_isUpperTriangular`, `trace_pow_of_isUpperTriangular`.
* Newton–Girard identities & characteristic-zero rigidity:
  `spectralEsymm`, `spectralEsymm_def`, `spectralEsymm_zero`, `spectralEsymm_one`,
  `spectralEsymm_dim`, `spectralEsymm_of_gt`, `spectralEsymm_perm`,
  `coeff_prod_one_sub_C_mul_X`, `coeff_prod_X_sub_C`, `newton_girard_spectralEsymm`,
  `mul_spectralEsymm_eq_sum_Icc`, `newton_girard_frobeniusEulerPoly`,
  `exists_eigenvalue_tuple_of_splits`, `exists_perm_of_prod_X_sub_C_eq`,
  `spectralEsymm_eq_of_sum_pow_eq`, `prod_X_sub_C_eq_of_sum_pow_eq`,
  `sum_pow_eq_Icc_iff_exists_perm`, `charpoly_eq_of_trace_pow_eq_Icc`,
  `frobeniusEulerPoly_eq_of_trace_pow_eq_Icc`, `trace_pow_eq_all_of_trace_pow_eq_Icc`,
  `charpoly_eq_prod_of_trace_pow_eq`, `charpoly_eq_prod_of_splits_of_trace_pow_eq`,
  `frobeniusEulerPoly_eq_prod_of_trace_pow_eq`, `charpoly_eq_of_algebraMap_trace_pow_eq_Icc`.
* Spectral predicates, rational witnesses & characteristic-$p$ sharpness:
  `HasFrobeniusEigenvalues`, `hasFrobeniusEigenvalues_def`, `hasFrobeniusEigenvalues_iff`,
  `hasFrobeniusEigenvalues_iff_frobeniusEulerPoly`, `hasFrobeniusEigenvalues_diagonal`,
  `hasFrobeniusEigenvalues_of_isUpperTriangular`, `HasFrobeniusEigenvalues.units_conj`,
  `HasFrobeniusEigenvalues.perm`, `HasFrobeniusEigenvalues.frobeniusEulerPoly_eq`,
  `HasFrobeniusEigenvalues.splits`, `HasFrobeniusEigenvalues.trace_eq_sum`,
  `HasFrobeniusEigenvalues.det_eq_prod`, `HasFrobeniusEigenvalues.trace_pow_eq`,
  `MatchesFrobeniusTraces`, `matchesFrobeniusTraces_def`, `matchesFrobeniusTraces_iff`,
  `matchesFrobeniusTraces_diagonal`, `matchesFrobeniusTraces_of_isUpperTriangular`,
  `MatchesFrobeniusTraces.units_conj`, `MatchesFrobeniusTraces.perm`,
  `HasFrobeniusEigenvalues.matchesFrobeniusTraces`, `hasFrobeniusEigenvalues_of_trace_pow_eq`,
  `matchesFrobeniusTraces_iff_hasFrobeniusEigenvalues`, `qFrobeniusEigenvalues2`,
  `qFrobeniusEigenvalues2_def`, `qFrobeniusEigenvalues2_zero`, `qFrobeniusEigenvalues2_one`,
  `qFrobeniusBasis2`, `qFrobeniusBasis2_val`, `qFrobeniusBasis2_inv`, `qFrobeniusMat2`,
  `qFrobeniusMat2_def`, `qFrobeniusMat2_apply`, `qFrobeniusMat2_eq_conj`,
  `hasFrobeniusEigenvalues_qFrobeniusMat2`, `matchesFrobeniusTraces_qFrobeniusMat2`,
  `charpoly_qFrobeniusMat2`, `frobeniusEulerPoly_qFrobeniusMat2`,
  `trace_pows_and_det_qFrobeniusMat2`, `qFrobeniusEigenvalues3`, `qFrobeniusEigenvalues3_def`,
  `qFrobeniusEigenvalues3_zero`, `qFrobeniusEigenvalues3_one`, `qFrobeniusEigenvalues3_two`,
  `qFrobeniusBasis3`, `qFrobeniusBasis3_val`, `qFrobeniusBasis3_inv`, `qFrobeniusMat3`,
  `qFrobeniusMat3_def`, `qFrobeniusMat3_apply`, `qFrobeniusMat3_eq_conj`,
  `hasFrobeniusEigenvalues_qFrobeniusMat3`, `matchesFrobeniusTraces_qFrobeniusMat3`,
  `charpoly_qFrobeniusMat3`, `frobeniusEulerPoly_qFrobeniusMat3`,
  `trace_pows_and_det_qFrobeniusMat3`, `zmod_two_trace_pow_one_eq_zero`,
  `zmod_two_charpoly_one_eq_X_sq_add_one`, `zmod_two_sharpness_charZero`,
  `zmod_prime_sharpness_charZero`.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace ShimuraVarieties.FrobeniusCharpoly

/-! ### 1. Reciprocal Co-Frobenius Euler Polynomial and Coefficient Duality -/

section CommRingEuler

variable {m n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- The reciprocal (Grothendieck–Verdier / Hasse–Weil) Euler determinant polynomial
$\det(1 - X \cdot M) \in R[X]$ of a concrete $n \times n$ matrix `M` over a commutative ring `R`. -/
noncomputable def frobeniusEulerPoly (M : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • M.map Polynomial.C)

/-- Explicit definitional unfolding of `frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_def (M : Matrix (Fin n) (Fin n) R) : frobeniusEulerPoly M =
      Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        (Polynomial.X : Polynomial R) • M.map Polynomial.C) := rfl

/-- `frobeniusEulerPoly M` coincides with `Matrix.charpolyRev M`. -/
theorem frobeniusEulerPoly_eq_charpolyRev (M : Matrix (Fin n) (Fin n) R) :
    frobeniusEulerPoly M = M.charpolyRev := rfl

/-- `frobeniusEulerPoly M` equals the polynomial reversal `M.charpoly.reverse`. -/
theorem frobeniusEulerPoly_eq_reverse_charpoly (M : Matrix (Fin n) (Fin n) R) :
    frobeniusEulerPoly M = M.charpoly.reverse := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.reverse_charpoly]

/-- `frobeniusEulerPoly M` is the degree-`n` reflection `Polynomial.reflect n M.charpoly`. -/
theorem frobeniusEulerPoly_eq_reflect_charpoly (M : Matrix (Fin n) (Fin n) R) :
    frobeniusEulerPoly M = Polynomial.reflect n M.charpoly := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.charpolyRev_eq_reflect, Fintype.card_fin]

/-- The constant coefficient of `frobeniusEulerPoly M` is `1`. -/
@[simp] theorem coeff_frobeniusEulerPoly_zero (M : Matrix (Fin n) (Fin n) R) :
    (frobeniusEulerPoly M).coeff 0 = 1 := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.coeff_charpolyRev_zero]

/-- Evaluating `frobeniusEulerPoly M` at `X = 1` gives `det (1 - M)`. -/
@[simp] theorem eval_one_frobeniusEulerPoly (M : Matrix (Fin n) (Fin n) R) :
    (frobeniusEulerPoly M).eval 1 = (1 - M).det := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.eval_one_charpolyRev]

/-- The reciprocal Euler polynomial of the zero matrix is `1`. -/
@[simp] theorem frobeniusEulerPoly_zero :
    frobeniusEulerPoly (0 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.charpolyRev_zero]

/-- The reciprocal Euler polynomial of the `n × n` identity matrix is `(1 - X) ^ n`. -/
@[simp] theorem frobeniusEulerPoly_one :
    frobeniusEulerPoly (1 : Matrix (Fin n) (Fin n) R) = (1 - Polynomial.X) ^ n := by
  have h1 : (1 : Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun _ : Fin n => (1 : R)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [h1, frobeniusEulerPoly_eq_charpolyRev, Matrix.charpolyRev_diagonal]
  simp

/-- Transposition preserves `frobeniusEulerPoly`. -/
@[simp] theorem frobeniusEulerPoly_transpose (M : Matrix (Fin n) (Fin n) R) :
    frobeniusEulerPoly Mᵀ = frobeniusEulerPoly M := by
  rw [frobeniusEulerPoly_eq_charpolyRev, frobeniusEulerPoly_eq_charpolyRev,
    Matrix.charpolyRev_transpose]

/-- Ring homomorphisms commute with `frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_map (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    frobeniusEulerPoly (M.map f) = (frobeniusEulerPoly M).map f := by
  rw [frobeniusEulerPoly_eq_charpolyRev, frobeniusEulerPoly_eq_charpolyRev,
    Matrix.charpolyRev_map]

/-- **Reciprocal Coefficient Law**: for every `k ≤ n`, `(frobeniusEulerPoly M).coeff k =
M.charpoly.coeff (n - k)`. -/
theorem coeff_frobeniusEulerPoly_eq_coeff_charpoly (M : Matrix (Fin n) (Fin n) R)
    {k : ℕ} (hk : k ≤ n) : (frobeniusEulerPoly M).coeff k = M.charpoly.coeff (n - k) := by
  rw [frobeniusEulerPoly_eq_reflect_charpoly, Polynomial.coeff_reflect, Polynomial.revAt_le hk]

/-- All coefficients of `frobeniusEulerPoly M` strictly above degree `n` vanish. -/
theorem coeff_frobeniusEulerPoly_of_gt (M : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : n < k) :
    (frobeniusEulerPoly M).coeff k = 0 := by
  rw [frobeniusEulerPoly_eq_charpolyRev]
  exact Matrix.coeff_charpolyRev_eq_zero M (by simpa [Fintype.card_fin] using hk)

/-- The polynomial degree of `frobeniusEulerPoly M` is bounded above by `n`. -/
theorem degree_frobeniusEulerPoly_le (M : Matrix (Fin n) (Fin n) R) :
    (frobeniusEulerPoly M).degree ≤ n := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  exact coeff_frobeniusEulerPoly_of_gt M (WithBot.coe_lt_coe.mp hk)

/-- Explicit polynomial expansion of `frobeniusEulerPoly M` in terms of `M.charpoly`. -/
theorem frobeniusEulerPoly_eq_sum_charpoly_coeff (M : Matrix (Fin n) (Fin n) R) :
    frobeniusEulerPoly M =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (M.charpoly.coeff (n - k)) := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hm : m ≤ n
  · have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    simp only [hmem, ite_true]
    exact coeff_frobeniusEulerPoly_eq_coeff_charpoly M hm
  · have hgt : n < m := Nat.lt_of_not_ge hm
    have hnot : m ∉ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    rw [coeff_frobeniusEulerPoly_of_gt M hgt]
    simp [hnot]

/-- Mutual determination: `frobeniusEulerPoly M₁ = frobeniusEulerPoly M₂ ↔
M₁.charpoly = M₂.charpoly`. -/
theorem frobeniusEulerPoly_eq_iff {M₁ M₂ : Matrix (Fin n) (Fin n) R} :
    frobeniusEulerPoly M₁ = frobeniusEulerPoly M₂ ↔ M₁.charpoly = M₂.charpoly := by
  rw [frobeniusEulerPoly_eq_charpolyRev, frobeniusEulerPoly_eq_charpolyRev]
  exact Matrix.charpolyRev_eq_charpolyRev_iff rfl

/-- When `1 ≤ n`, the subleading coefficient `M.charpoly.coeff (n - 1)` is `-M.trace`. -/
theorem charpoly_coeff_pred_eq_neg_trace (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff (n - 1) = -M.trace := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have htr := Matrix.trace_eq_neg_charpoly_coeff M
  rw [Fintype.card_fin] at htr
  linear_combination htr

/-- The constant coefficient `M.charpoly.coeff 0` equals `(-1) ^ n * M.det`. -/
theorem charpoly_coeff_zero_eq_sign_det (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff 0 = (-1) ^ n * M.det := by
  have hdet := Matrix.det_eq_sign_charpoly_coeff M
  rw [Fintype.card_fin] at hdet
  have hsign : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← mul_pow]
    simp
  calc
    M.charpoly.coeff 0 = ((-1 : R) ^ n * (-1 : R) ^ n) * M.charpoly.coeff 0 := by
      rw [hsign, one_mul]
    _ = (-1 : R) ^ n * ((-1 : R) ^ n * M.charpoly.coeff 0) := by ring
    _ = (-1 : R) ^ n * M.det := by rw [← hdet]

/-- The linear coefficient of `frobeniusEulerPoly M` is `-M.trace` in every dimension `n`. -/
@[simp] theorem coeff_frobeniusEulerPoly_one (M : Matrix (Fin n) (Fin n) R) :
    (frobeniusEulerPoly M).coeff 1 = -M.trace := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.coeff_charpolyRev_eq_neg_trace]

/-- Derivation of `(frobeniusEulerPoly M).coeff 1 = -M.trace` for `1 ≤ n` directly from the
Reciprocal Coefficient Law and `charpoly_coeff_pred_eq_neg_trace`. -/
theorem coeff_frobeniusEulerPoly_one_of_one_le (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    (frobeniusEulerPoly M).coeff 1 = -M.trace := by
  rw [coeff_frobeniusEulerPoly_eq_coeff_charpoly M hn, charpoly_coeff_pred_eq_neg_trace hn M]

/-- The degree-`n` coefficient of `frobeniusEulerPoly M` equals `(-1) ^ n * M.det`. -/
theorem coeff_frobeniusEulerPoly_dim (M : Matrix (Fin n) (Fin n) R) :
    (frobeniusEulerPoly M).coeff n = (-1) ^ n * M.det := by
  rw [coeff_frobeniusEulerPoly_eq_coeff_charpoly M le_rfl, Nat.sub_self,
    charpoly_coeff_zero_eq_sign_det]

/-- Principal-minor expansion of the `k`-th coefficient of `frobeniusEulerPoly M`. -/
theorem coeff_frobeniusEulerPoly_eq_signed_sum_minors (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (frobeniusEulerPoly M).coeff k = (-1) ^ k * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.coeff_charpolyRev]

/-- Relation between `P.inv.charpoly` for `P : (Matrix (Fin n) (Fin n) R)ˣ` (geometric vs.
arithmetic Frobenius `F_v = Φ_v⁻¹`) and `frobeniusEulerPoly P.val`. -/
theorem charpoly_units_inv_eq_frobeniusEulerPoly (P : (Matrix (Fin n) (Fin n) R)ˣ) :
    P.inv.charpoly = (-1) ^ n * Polynomial.C P.inv.det * frobeniusEulerPoly P.val := by
  have hmat : P.inv.map Polynomial.C *
      ((1 : Matrix (Fin n) (Fin n) R[X]) - (Polynomial.X : R[X]) • P.val.map Polynomial.C) =
      -(Matrix.charmatrix P.inv) := by
    ext i j
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul,
      P.inv_val, Matrix.charmatrix, RingHom.mapMatrix_apply, neg_sub]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Matrix.det_neg, Fintype.card_fin] at hdet
  change Polynomial.C P.inv.det * frobeniusEulerPoly P.val = (-1) ^ n * P.inv.charpoly at hdet
  have hsign : (-1 : Polynomial R) ^ n * (-1 : Polynomial R) ^ n = 1 := by
    rw [← mul_pow]
    simp
  calc
    P.inv.charpoly = ((-1 : Polynomial R) ^ n * (-1 : Polynomial R) ^ n) * P.inv.charpoly := by
      rw [hsign, one_mul]
    _ = (-1) ^ n * ((-1) ^ n * P.inv.charpoly) := by ring
    _ = (-1) ^ n * (Polynomial.C P.inv.det * frobeniusEulerPoly P.val) := by rw [← hdet]
    _ = (-1) ^ n * Polynomial.C P.inv.det * frobeniusEulerPoly P.val := by ring

/-- Basis bridge `(LinearMap.toMatrix b b f).charpoly = f.charpoly` on finite free `R`-modules. -/
theorem charpoly_toMatrix_fin {V : Type*} [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V] (b : Module.Basis (Fin n) R V) (f : Module.End R V) :
    (LinearMap.toMatrix b b f).charpoly = f.charpoly := LinearMap.charpoly_toMatrix f b

/-- Basis bridge `frobeniusEulerPoly (LinearMap.toMatrix b b f) = f.charpoly.reverse`. -/
theorem frobeniusEulerPoly_toMatrix_fin {V : Type*} [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V] (b : Module.Basis (Fin n) R V) (f : Module.End R V) :
    frobeniusEulerPoly (LinearMap.toMatrix b b f) = f.charpoly.reverse := by
  rw [frobeniusEulerPoly_eq_reverse_charpoly, LinearMap.charpoly_toMatrix]

/-! ### 2. Similarity Invariance and Diagonal / Upper-Triangular Frobenius Spectra -/

/-- Conjugation by `P : (Matrix (Fin n) (Fin n) R)ˣ` preserves `Matrix.charpoly`. -/
theorem charpoly_units_conj_eq (P : (Matrix (Fin n) (Fin n) R)ˣ) (M : Matrix (Fin n) (Fin n) R) :
    (P.val * M * P.inv).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, P.inv_val, one_mul]

/-- Conjugation by `P : (Matrix (Fin n) (Fin n) R)ˣ` preserves `frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_units_conj (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (M : Matrix (Fin n) (Fin n) R) :
    frobeniusEulerPoly (P.val * M * P.inv) = frobeniusEulerPoly M := by
  rw [frobeniusEulerPoly_eq_iff]
  exact charpoly_units_conj_eq P M

/-- Conjugation by `P : (Matrix (Fin n) (Fin n) R)ˣ` commutes with all natural matrix powers. -/
theorem units_conj_pow (P : (Matrix (Fin n) (Fin n) R)ˣ) (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (P.val * M * P.inv) ^ k = P.val * M ^ k * P.inv := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact P.val_inv.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      P.val * M ^ k * P.inv * (P.val * M * P.inv)
          = P.val * M ^ k * (P.inv * P.val) * M * P.inv := by simp only [mul_assoc]
      _ = P.val * (M ^ k * M) * P.inv := by simp only [P.inv_val, mul_one, mul_assoc]

/-- Conjugation by `P : (Matrix (Fin n) (Fin n) R)ˣ` preserves all power traces. -/
theorem trace_units_conj_pow (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) : ((P.val * M * P.inv) ^ k).trace = (M ^ k).trace := by
  rw [units_conj_pow, Matrix.trace_mul_comm, ← mul_assoc, P.inv_val, one_mul]

/-- Conjugation by `P : (Matrix (Fin n) (Fin n) R)ˣ` preserves the determinant. -/
theorem det_units_conj (P : (Matrix (Fin n) (Fin n) R)ˣ) (M : Matrix (Fin n) (Fin n) R) :
    (P.val * M * P.inv).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, P.val_inv,
    Matrix.det_one, one_mul]

/-- Rectangular cyclicity `frobeniusEulerPoly (A * B) = frobeniusEulerPoly (B * A)`. -/
theorem frobeniusEulerPoly_mul_comm (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    frobeniusEulerPoly (A * B) = frobeniusEulerPoly (B * A) := by
  rw [frobeniusEulerPoly_eq_charpolyRev, frobeniusEulerPoly_eq_charpolyRev,
    Matrix.charpolyRev_mul_comm]

/-- Characteristic polynomial factorization of `Matrix.diagonal β`. -/
theorem charpoly_diagonal_eq_prod (β : Fin n → R) :
    (Matrix.diagonal β).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) :=
  Matrix.charpoly_diagonal β

/-- Reciprocal Frobenius Euler factorization of `Matrix.diagonal β`. -/
theorem frobeniusEulerPoly_diagonal (β : Fin n → R) : frobeniusEulerPoly (Matrix.diagonal β) =
      ∏ i : Fin n, (1 - Polynomial.C (β i) * Polynomial.X) := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.charpolyRev_diagonal]

/-- Power-trace formula `((Matrix.diagonal β) ^ k).trace = ∑ i : Fin n, (β i) ^ k`. -/
theorem trace_diagonal_pow (β : Fin n → R) (k : ℕ) :
    ((Matrix.diagonal β) ^ k).trace = ∑ i : Fin n, (β i) ^ k := by
  rw [Matrix.diagonal_pow]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Characteristic polynomial of an upper-triangular matrix `M` along its diagonal. -/
theorem charpoly_of_isUpperTriangular_eq_prod {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsUpperTriangular) : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (M i i)) :=
  Matrix.charpoly_of_isUpperTriangular M hM

/-- Reciprocal Frobenius Euler polynomial of an upper-triangular matrix `M`. -/
theorem frobeniusEulerPoly_of_isUpperTriangular {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsUpperTriangular) :
    frobeniusEulerPoly M = ∏ i : Fin n, (1 - Polynomial.C (M i i) * Polynomial.X) := by
  rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.charpolyRev_of_isUpperTriangular hM]

private lemma upperTriangular_mul_diag {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_trichotomy i j with hij | rfl | hji_lt
    · rw [hB hij, mul_zero]
    · exact False.elim (hji rfl)
    · rw [hA hji_lt, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Natural powers `M ^ k` of an upper-triangular matrix remain upper-triangular. -/
theorem isUpperTriangular_pow {M : Matrix (Fin n) (Fin n) R} (hM : M.IsUpperTriangular) (k : ℕ) :
    (M ^ k).IsUpperTriangular := by
  induction k with
  | zero => exact Matrix.blockTriangular_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hM

/-- Diagonal entries of powers of an upper-triangular matrix satisfy `(M ^ k) i i = (M i i) ^ k`. -/
theorem pow_diag_of_isUpperTriangular {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsUpperTriangular) (k : ℕ) (i : Fin n) : (M ^ k) i i = (M i i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, upperTriangular_mul_diag (isUpperTriangular_pow hM k) hM i, ih, pow_succ]

/-- For an upper-triangular matrix `M`, `(M ^ k).trace = ∑ i : Fin n, (M i i) ^ k`. -/
theorem trace_pow_of_isUpperTriangular {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsUpperTriangular) (k : ℕ) : (M ^ k).trace = ∑ i : Fin n, (M i i) ^ k := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, pow_diag_of_isUpperTriangular hM k i]

/-! ### 3. Elementary Symmetric Functions and Newton–Girard Identities -/

/-- The `k`-th elementary symmetric function `e_k(β)` of an `n`-tuple `β : Fin n → R`. -/
def spectralEsymm (β : Fin n → R) (k : ℕ) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, β i

/-- Explicit definitional unfolding of `spectralEsymm`. -/
theorem spectralEsymm_def (β : Fin n → R) (k : ℕ) :
    spectralEsymm β k = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, β i := rfl

/-- The `0`-th elementary symmetric function of any tuple is `1`. -/
@[simp] theorem spectralEsymm_zero (β : Fin n → R) : spectralEsymm β 0 = 1 := by
  simp [spectralEsymm]

/-- The `1`-st elementary symmetric function of `β` is `∑ i, β i`. -/
@[simp] theorem spectralEsymm_one (β : Fin n → R) : spectralEsymm β 1 = ∑ i : Fin n, β i := by
  rw [spectralEsymm, Finset.powersetCard_one]
  simp

/-- The `n`-th elementary symmetric function of `β` is `∏ i, β i`. -/
@[simp] theorem spectralEsymm_dim (β : Fin n → R) : spectralEsymm β n = ∏ i : Fin n, β i := by
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa only [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [spectralEsymm, hpow]
  simp

/-- For `k > n`, `spectralEsymm β k` vanishes. -/
theorem spectralEsymm_of_gt (β : Fin n → R) {k : ℕ} (hk : n < k) : spectralEsymm β k = 0 := by
  have hcard : (Finset.univ : Finset (Fin n)).card < k := by simpa [Finset.card_fin] using hk
  rw [spectralEsymm, Finset.powersetCard_eq_empty.mpr hcard]
  simp

/-- Permuting `β` by `σ : Equiv.Perm (Fin n)` leaves `spectralEsymm` invariant. -/
theorem spectralEsymm_perm (σ : Equiv.Perm (Fin n)) (β : Fin n → R) (k : ℕ) :
    spectralEsymm (β ∘ σ) k = spectralEsymm β k := by
  rw [spectralEsymm, spectralEsymm]
  refine Finset.sum_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map]
    exact hs.2
  · intro s₁ _ s₂ _ hmap
    exact Finset.map_injective σ.toEmbedding hmap
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_map]
      exact ht.2
    · ext x
      simp
  · intro s _
    rw [Finset.prod_map]
    rfl

/-- **Vieta's Formula (Reciprocal Form)**: `(∏ i, (1 - C (β i) * X)).coeff k =
(-1) ^ k * spectralEsymm β k`. -/
theorem coeff_prod_one_sub_C_mul_X (β : Fin n → R) (k : ℕ) :
    (∏ i : Fin n, (1 - Polynomial.C (β i) * Polynomial.X)).coeff k =
      (-1) ^ k * spectralEsymm β k := by
  rw [← frobeniusEulerPoly_diagonal, coeff_frobeniusEulerPoly_eq_signed_sum_minors, spectralEsymm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hdiag : (Matrix.diagonal β).submatrix (Subtype.val : s → Fin n) Subtype.val =
      Matrix.diagonal (fun x : s => β x.1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have hval : (i : Fin n) ≠ (j : Fin n) := fun hv => hij (Subtype.ext hv)
      simp [hij, hval]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_coe_sort s β

/-- **Vieta's Formula (Characteristic Form)**: for `k ≤ n`, `(∏ i, (X - C (β i))).coeff (n - k) =
(-1) ^ k * spectralEsymm β k`. -/
theorem coeff_prod_X_sub_C (β : Fin n → R) {k : ℕ} (hk : k ≤ n) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))).coeff (n - k) =
      (-1) ^ k * spectralEsymm β k := by
  rw [← charpoly_diagonal_eq_prod, ← coeff_frobeniusEulerPoly_eq_coeff_charpoly _ hk,
    frobeniusEulerPoly_diagonal, coeff_prod_one_sub_C_mul_X]

/-- **Newton–Girard Identity for Eigenvalue Tuples**: over any commutative ring `R`,
`k • spectralEsymm β k = ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j - 1) * spectralEsymm β (k - j) *
(∑ i, (β i) ^ j)`. -/
theorem newton_girard_spectralEsymm (β : Fin n → R) (k : ℕ) : k • spectralEsymm β k =
      ∑ j ∈ Finset.Icc 1 k,
        (-1) ^ (j - 1) * spectralEsymm β (k - j) * (∑ i : Fin n, (β i) ^ j) := by
  have hM := Matrix.mul_coeff_charpolyRev_eq_neg_sum (Matrix.diagonal β) k
  have hc : ∀ r : ℕ, (Matrix.diagonal β).charpolyRev.coeff r = (-1) ^ r * spectralEsymm β r := by
    intro r
    rw [Matrix.charpolyRev_diagonal, coeff_prod_one_sub_C_mul_X]
  simp only [hc, trace_diagonal_pow] at hM
  have hmul := congrArg (fun x : R => (-1 : R) ^ k * x) hM
  have hlhs : (-1 : R) ^ k * ((k : R) * ((-1) ^ k * spectralEsymm β k)) =
      k • spectralEsymm β k := by
    rw [nsmul_eq_mul]
    have h1 : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
      rw [← mul_pow]
      simp
    calc
      (-1 : R) ^ k * ((k : R) * ((-1 : R) ^ k * spectralEsymm β k))
          = (k : R) * (((-1 : R) ^ k * (-1 : R) ^ k) * spectralEsymm β k) := by ring
      _ = (k : R) * spectralEsymm β k := by rw [h1, one_mul]
  rw [hlhs] at hmul
  rw [hmul, mul_neg, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ heq
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    set d := k - (j + 1)
    have hkd : k = d + j + 1 := by omega
    have hsign : (-((-1 : R) ^ k)) * (-1 : R) ^ d = (-1 : R) ^ j := by
      rw [hkd]
      have hsq : (-1 : R) ^ d * (-1 : R) ^ d = 1 := by
        rw [← mul_pow]
        simp
      calc
        (-((-1 : R) ^ (d + j + 1))) * (-1 : R) ^ d
            = ((-1 : R) ^ d * (-1 : R) ^ d) * ((-1 : R) ^ j * (-((-1 : R) ^ 1))) := by ring
        _ = 1 * ((-1 : R) ^ j * 1) := by
              rw [hsq]
              norm_num
        _ = (-1 : R) ^ j := by ring
    simp only [Nat.add_sub_cancel]
    calc
      (-((-1 : R) ^ k)) * ((-1 : R) ^ d * spectralEsymm β d * ∑ i : Fin n, β i ^ (j + 1))
          = ((-((-1 : R) ^ k)) * (-1 : R) ^ d) *
              spectralEsymm β d * ∑ i : Fin n, β i ^ (j + 1) := by ring
      _ = (-1 : R) ^ j * spectralEsymm β d * ∑ i : Fin n, β i ^ (j + 1) := by rw [hsign]

/-- Ring-cast multiplication form of the Newton–Girard identity for `spectralEsymm`. -/
theorem mul_spectralEsymm_eq_sum_Icc (β : Fin n → R) (k : ℕ) : (k : R) * spectralEsymm β k =
      ∑ j ∈ Finset.Icc 1 k,
        (-1) ^ (j - 1) * spectralEsymm β (k - j) * (∑ i : Fin n, (β i) ^ j) := by
  rw [← nsmul_eq_mul]
  exact newton_girard_spectralEsymm β k

/-- **Matrix Newton–Girard Identity for `frobeniusEulerPoly`**: over any commutative ring `R`,
`k • (frobeniusEulerPoly M).coeff k = -∑ j ∈ Finset.Icc 1 k, (frobeniusEulerPoly M).coeff (k - j) *
(M ^ j).trace`. -/
theorem newton_girard_frobeniusEulerPoly (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    k • (frobeniusEulerPoly M).coeff k =
      -∑ j ∈ Finset.Icc 1 k, (frobeniusEulerPoly M).coeff (k - j) * (M ^ j).trace := by
  rw [nsmul_eq_mul, frobeniusEulerPoly_eq_charpolyRev, Matrix.mul_coeff_charpolyRev_eq_neg_sum]
  congr 1
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ heq
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

end CommRingEuler

/-! ### 4. Split Frobenius Characteristic Polynomials and Root-Tuple Extraction -/

section DomainSplits

variable {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]

private lemma exists_fin_tuple_of_multiset_card {α : Type*} (s : Multiset α)
    (hs : Multiset.card s = n) : ∃ μ : Fin n → α, Multiset.map μ Finset.univ.val = s := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  have hl : l.length = n := hs
  refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
  rw [Fin.univ_val_map]
  apply congrArg Quotient.mk''
  apply List.ext_getElem
  · simp [hl]
  · intro k _ _
    simp

private lemma exists_perm_of_multiset_map_eq {α : Type*} (β γ : Fin n → α)
    (h : Multiset.map β Finset.univ.val = Multiset.map γ Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, β (σ i) = γ i := by classical
  have hcard : ∀ x : α, Fintype.card {i : Fin n // γ i = x} =
      Fintype.card {i : Fin n // β i = x} := by
    intro x
    have hc := congrArg (Multiset.count x) h
    simp only [Multiset.count_map] at hc
    have hβ : Fintype.card {i : Fin n // β i = x} =
        Multiset.card (Multiset.filter (fun i : Fin n => x = β i) Finset.univ.val) := by
      rw [Fintype.card_subtype]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    have hγ : Fintype.card {i : Fin n // γ i = x} =
        Multiset.card (Multiset.filter (fun i : Fin n => x = γ i) Finset.univ.val) := by
      rw [Fintype.card_subtype]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    rw [hγ, hβ, hc]
  have heq : ∀ x : α, {i : Fin n // γ i = x} ≃ {i : Fin n // β i = x} :=
    fun x => Fintype.equivOfCardEq (hcard x)
  exact ⟨Equiv.ofFiberEquiv heq, fun i => Equiv.ofFiberEquiv_map heq i⟩

private lemma roots_fin_prod_X_sub_C (β : Fin n → D) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))).roots = Multiset.map β Finset.univ.val := by
  have hmap : (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) =
      (Multiset.map (fun x : D => Polynomial.X - Polynomial.C x)
        (Multiset.map β Finset.univ.val)).prod := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- Over an integral domain `D`, whenever `M.charpoly` splits over `D`, there exists an eigenvalue
tuple `μ : Fin n → D` factoring `M.charpoly`, factoring `frobeniusEulerPoly M`, and expressing all
power traces `(M ^ k).trace` as power sums `∑ j, (μ j) ^ k`. -/
theorem exists_eigenvalue_tuple_of_splits {M : Matrix (Fin n) (Fin n) D} (hM : M.charpoly.Splits) :
    ∃ μ : Fin n → D, M.charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (μ j)) ∧
      frobeniusEulerPoly M = ∏ j : Fin n, (1 - Polynomial.C (μ j) * Polynomial.X) ∧
      ∀ k : ℕ, (M ^ k).trace = ∑ j : Fin n, (μ j) ^ k := by
  have hcard : Multiset.card M.charpoly.roots = n := by
    rw [← hM.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨μ, hμ⟩ := exists_fin_tuple_of_multiset_card M.charpoly.roots hcard
  refine ⟨μ, ?_, ?_, ?_⟩
  · have hprod := hM.eq_prod_roots_of_monic M.charpoly_monic
    rw [← hμ, Multiset.map_map] at hprod
    exact hprod
  · rw [frobeniusEulerPoly_eq_charpolyRev, Matrix.charpolyRev_eq_prod_roots_charpoly_of_splits hM,
      ← hμ, Multiset.map_map]
    rfl
  · intro k
    have htr := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hM (Polynomial.X ^ k)
    simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] at htr
    rw [htr, ← hμ, Multiset.map_map]
    rfl

/-- Over an integral domain `D`, `∏ i, (X - C (β i)) = ∏ i, (X - C (γ i))` implies `β` and `γ`
differ by a coordinate permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_prod_X_sub_C_eq {β γ : Fin n → D}
    (h : (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (γ i))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, β (σ i) = γ i := by
  have hroots := congrArg Polynomial.roots h
  rw [roots_fin_prod_X_sub_C, roots_fin_prod_X_sub_C] at hroots
  exact exists_perm_of_multiset_map_eq β γ hroots

end DomainSplits

/-! ### 5. Characteristic-Zero Trace-to-Polynomial Rigidity -/

section CharZeroRigidity

variable {n : ℕ} {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

/-- **Newton–Girard Symmetric Rigidity in Characteristic Zero**: if `β, γ : Fin n → K` have equal
power sums on `Finset.Icc 1 n`, then `spectralEsymm β k = spectralEsymm γ k` for all `k : ℕ`. -/
theorem spectralEsymm_eq_of_sum_pow_eq {β γ : Fin n → K}
    (hpow : ∀ m ∈ Finset.Icc 1 n, (∑ i : Fin n, (β i) ^ m) = ∑ i : Fin n, (γ i) ^ m) (k : ℕ) :
    spectralEsymm β k = spectralEsymm γ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rcases le_or_gt k n with hkn | hkn
      · have hβ := mul_spectralEsymm_eq_sum_Icc β k
        have hγ := mul_spectralEsymm_eq_sum_Icc γ k
        have hsum : ∑ j ∈ Finset.Icc 1 k,
            (-1) ^ (j - 1) * spectralEsymm β (k - j) * (∑ i : Fin n, (β i) ^ j) =
          ∑ j ∈ Finset.Icc 1 k,
            (-1) ^ (j - 1) * spectralEsymm γ (k - j) * (∑ i : Fin n, (γ i) ^ j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hlt : k - j < k := by omega
          have hjIcc : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans hkn⟩
          rw [ih (k - j) hlt, hpow j hjIcc]
        have hkne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
        apply mul_left_cancel₀ hkne
        rw [hβ, hsum, ← hγ]
      · rw [spectralEsymm_of_gt β hkn, spectralEsymm_of_gt γ hkn]

/-- **Characteristic-Zero Tuple Power-Sum Rigidity**: over `[Field K] [CharZero K]`, equality of
power sums on `Finset.Icc 1 n` implies `∏ i, (X - C (β i)) = ∏ i, (X - C (γ i))`. -/
theorem prod_X_sub_C_eq_of_sum_pow_eq {β γ : Fin n → K}
    (hpow : ∀ m ∈ Finset.Icc 1 n, (∑ i : Fin n, (β i) ^ m) = ∑ i : Fin n, (γ i) ^ m) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (γ i)) := by
  rw [← charpoly_diagonal_eq_prod, ← charpoly_diagonal_eq_prod, ← frobeniusEulerPoly_eq_iff,
    frobeniusEulerPoly_diagonal, frobeniusEulerPoly_diagonal]
  ext k
  rw [coeff_prod_one_sub_C_mul_X, coeff_prod_one_sub_C_mul_X,
    spectralEsymm_eq_of_sum_pow_eq hpow k]

/-- **Weyl-Orbit Power-Sum Criterion in Characteristic Zero**: `β, γ : Fin n → K` have identical
power sums for `1 ≤ m ≤ n` if and only if they lie in the same `Equiv.Perm (Fin n)` orbit. -/
theorem sum_pow_eq_Icc_iff_exists_perm {β γ : Fin n → K} :
    (∀ m ∈ Finset.Icc 1 n, (∑ i : Fin n, (β i) ^ m) = ∑ i : Fin n, (γ i) ^ m) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, β (σ i) = γ i := by
  constructor
  · intro hpow
    exact exists_perm_of_prod_X_sub_C_eq (prod_X_sub_C_eq_of_sum_pow_eq hpow)
  · rintro ⟨σ, hσ⟩ m _
    have hbij : ∑ i : Fin n, (β (σ i)) ^ m = ∑ j : Fin n, (β j) ^ m :=
      Equiv.sum_comp σ (fun j => (β j) ^ m)
    rw [← hbij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ i]

/-- **Characteristic-Zero Matrix Trace-to-Polynomial Rigidity**: over `[Field K] [CharZero K]`, two
`n × n` matrices whose power traces agree for `m ∈ Finset.Icc 1 n` have equal `charpoly`. -/
theorem charpoly_eq_of_trace_pow_eq_Icc {M₁ M₂ : Matrix (Fin n) (Fin n) K}
    (htr : ∀ m ∈ Finset.Icc 1 n, (M₁ ^ m).trace = (M₂ ^ m).trace) : M₁.charpoly = M₂.charpoly := by
  refine Matrix.charpoly_eq_of_trace_pow_eq rfl fun j hj hjn => ?_
  rw [Fintype.card_fin] at hjn
  exact htr j (Finset.mem_Icc.mpr ⟨hj, hjn⟩)

/-- Equality of matrix power traces on `Finset.Icc 1 n` determines `frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_eq_of_trace_pow_eq_Icc {M₁ M₂ : Matrix (Fin n) (Fin n) K}
    (htr : ∀ m ∈ Finset.Icc 1 n, (M₁ ^ m).trace = (M₂ ^ m).trace) :
    frobeniusEulerPoly M₁ = frobeniusEulerPoly M₂ := by
  rw [frobeniusEulerPoly_eq_iff]
  exact charpoly_eq_of_trace_pow_eq_Icc htr

/-- Equality of matrix power traces on `Finset.Icc 1 n` implies `(M₁ ^ m).trace = (M₂ ^ m).trace`
for all `m : ℕ`. -/
theorem trace_pow_eq_all_of_trace_pow_eq_Icc {M₁ M₂ : Matrix (Fin n) (Fin n) K}
    (htr : ∀ m ∈ Finset.Icc 1 n, (M₁ ^ m).trace = (M₂ ^ m).trace) (m : ℕ) :
    (M₁ ^ m).trace = (M₂ ^ m).trace := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · have hrev : M₁.charpolyRev = M₂.charpolyRev := by
      rw [← frobeniusEulerPoly_eq_charpolyRev, ← frobeniusEulerPoly_eq_charpolyRev]
      exact frobeniusEulerPoly_eq_of_trace_pow_eq_Icc htr
    exact Matrix.trace_pow_eq_of_charpolyRev_eq hrev hmpos

/-- **Trace-Formula Recovery of `Matrix.charpoly`**: over `[Field K] [CharZero K]`, if
`(M ^ m).trace = ∑ i : Fin n, (β i) ^ m` for all `m ∈ Finset.Icc 1 n`, then
`M.charpoly = ∏ i : Fin n, (X - C (β i))`. -/
theorem charpoly_eq_prod_of_trace_pow_eq {M : Matrix (Fin n) (Fin n) K} {β : Fin n → K}
    (htr : ∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (β i) ^ m) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) := by
  rw [← charpoly_diagonal_eq_prod]
  refine charpoly_eq_of_trace_pow_eq_Icc fun m hm => ?_
  rw [htr m hm, trace_diagonal_pow]

/-- Split-spectrum trace-formula recovery over `[Field K] [CharZero K]` when `M.charpoly.Splits` is
given, proved directly via `exists_eigenvalue_tuple_of_splits` and
`prod_X_sub_C_eq_of_sum_pow_eq`. -/
theorem charpoly_eq_prod_of_splits_of_trace_pow_eq {M : Matrix (Fin n) (Fin n) K}
    {β : Fin n → K} (hsplit : M.charpoly.Splits)
    (htr : ∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (β i) ^ m) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) := by
  obtain ⟨μ, hcp, _, hμtr⟩ := exists_eigenvalue_tuple_of_splits hsplit
  rw [hcp]
  refine prod_X_sub_C_eq_of_sum_pow_eq fun m hm => ?_
  rw [← hμtr m, htr m hm]

/-- **Trace-Formula Recovery of `frobeniusEulerPoly`** over `[Field K] [CharZero K]`. -/
theorem frobeniusEulerPoly_eq_prod_of_trace_pow_eq {M : Matrix (Fin n) (Fin n) K} {β : Fin n → K}
    (htr : ∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (β i) ^ m) :
    frobeniusEulerPoly M = ∏ i : Fin n, (1 - Polynomial.C (β i) * Polynomial.X) := by
  rw [← frobeniusEulerPoly_diagonal]
  refine frobeniusEulerPoly_eq_of_trace_pow_eq_Icc fun m hm => ?_
  rw [htr m hm, trace_diagonal_pow]

/-- **Extension-Field Descent of `charpoly` Equality**: if `M₁, M₂` over `K` have equal power traces
on `Finset.Icc 1 n` after base-change along `algebraMap K L`, then `M₁.charpoly = M₂.charpoly`. -/
theorem charpoly_eq_of_algebraMap_trace_pow_eq_Icc {M₁ M₂ : Matrix (Fin n) (Fin n) K}
    (htr : ∀ m ∈ Finset.Icc 1 n,
      ((M₁.map (algebraMap K L)) ^ m).trace = ((M₂.map (algebraMap K L)) ^ m).trace) :
    M₁.charpoly = M₂.charpoly := by
  have hinj : Function.Injective (algebraMap K L) := RingHom.injective (algebraMap K L)
  refine charpoly_eq_of_trace_pow_eq_Icc fun m hm => hinj ?_
  have hmap := htr m hm
  simpa only [← Matrix.map_pow, AddMonoidHom.map_trace] using hmap

end CharZeroRigidity

/-! ### 6. Spectral Predicates and General Producers -/

section SpectralPredicates

variable {n : ℕ} {R : Type*} [CommRing R]

/-- `HasFrobeniusEigenvalues M β` states `M.charpoly = ∏ i : Fin n, (X - C (β i))`. -/
def HasFrobeniusEigenvalues (M : Matrix (Fin n) (Fin n) R) (β : Fin n → R) : Prop :=
  M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))

/-- Explicit definitional unfolding of `HasFrobeniusEigenvalues`. -/
theorem hasFrobeniusEigenvalues_def (M : Matrix (Fin n) (Fin n) R) (β : Fin n → R) :
    HasFrobeniusEigenvalues M β =
      (M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) := rfl

/-- `@[simp]` characterization of `HasFrobeniusEigenvalues`. -/
@[simp] theorem hasFrobeniusEigenvalues_iff {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R} :
    HasFrobeniusEigenvalues M β ↔
      M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) := Iff.rfl

/-- Reciprocal Euler characterization of `HasFrobeniusEigenvalues`. -/
theorem hasFrobeniusEigenvalues_iff_frobeniusEulerPoly
    {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R} : HasFrobeniusEigenvalues M β ↔
      frobeniusEulerPoly M = ∏ i : Fin n, (1 - Polynomial.C (β i) * Polynomial.X) := by
  rw [hasFrobeniusEigenvalues_iff, ← charpoly_diagonal_eq_prod, ← frobeniusEulerPoly_eq_iff,
    frobeniusEulerPoly_diagonal]

/-- `MatchesFrobeniusTraces M β` states `(M ^ m).trace = ∑ i : Fin n, (β i) ^ m` for all
`m ∈ Finset.Icc 1 n`. -/
def MatchesFrobeniusTraces (M : Matrix (Fin n) (Fin n) R) (β : Fin n → R) : Prop :=
  ∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (β i) ^ m

/-- Explicit definitional unfolding of `MatchesFrobeniusTraces`. -/
theorem matchesFrobeniusTraces_def (M : Matrix (Fin n) (Fin n) R) (β : Fin n → R) :
    MatchesFrobeniusTraces M β =
      (∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (β i) ^ m) := rfl

/-- `@[simp]` characterization of `MatchesFrobeniusTraces`. -/
@[simp] theorem matchesFrobeniusTraces_iff {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R} :
    MatchesFrobeniusTraces M β ↔
      ∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (β i) ^ m := Iff.rfl

/-- Diagonal producer for `HasFrobeniusEigenvalues`. -/
theorem hasFrobeniusEigenvalues_diagonal (β : Fin n → R) :
    HasFrobeniusEigenvalues (Matrix.diagonal β) β := charpoly_diagonal_eq_prod β

/-- Upper-triangular producer for `HasFrobeniusEigenvalues`. -/
theorem hasFrobeniusEigenvalues_of_isUpperTriangular {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsUpperTriangular) : HasFrobeniusEigenvalues M (fun i => M i i) :=
  charpoly_of_isUpperTriangular_eq_prod hM

/-- Similarity invariance producer for `HasFrobeniusEigenvalues`. -/
theorem HasFrobeniusEigenvalues.units_conj (P : (Matrix (Fin n) (Fin n) R)ˣ)
    {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R} (h : HasFrobeniusEigenvalues M β) :
    HasFrobeniusEigenvalues (P.val * M * P.inv) β := by
  rw [hasFrobeniusEigenvalues_iff, charpoly_units_conj_eq]
  exact h

/-- Weyl-permutation invariance of `HasFrobeniusEigenvalues`. -/
theorem HasFrobeniusEigenvalues.perm (σ : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R} (h : HasFrobeniusEigenvalues M β) :
    HasFrobeniusEigenvalues M (β ∘ σ) := by
  rw [hasFrobeniusEigenvalues_iff] at h ⊢
  rw [h]
  exact (Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (β i))).symm

/-- Reciprocal Euler factorization from `HasFrobeniusEigenvalues`. -/
theorem HasFrobeniusEigenvalues.frobeniusEulerPoly_eq {M : Matrix (Fin n) (Fin n) R}
    {β : Fin n → R} (h : HasFrobeniusEigenvalues M β) :
    frobeniusEulerPoly M = ∏ i : Fin n, (1 - Polynomial.C (β i) * Polynomial.X) :=
  hasFrobeniusEigenvalues_iff_frobeniusEulerPoly.mp h

/-- Complete splitting of `M.charpoly` from `HasFrobeniusEigenvalues`. -/
theorem HasFrobeniusEigenvalues.splits {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R}
    (h : HasFrobeniusEigenvalues M β) : M.charpoly.Splits := by
  rw [hasFrobeniusEigenvalues_iff] at h
  rw [h]
  exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (β i)

/-- Trace identity `M.trace = ∑ i, β i` from `HasFrobeniusEigenvalues`. -/
theorem HasFrobeniusEigenvalues.trace_eq_sum {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R}
    (h : HasFrobeniusEigenvalues M β) : M.trace = ∑ i : Fin n, β i := by
  have hc := congrArg (fun p : Polynomial R => p.coeff 1) h.frobeniusEulerPoly_eq
  rw [coeff_frobeniusEulerPoly_one, coeff_prod_one_sub_C_mul_X, pow_one, spectralEsymm_one,
    neg_one_mul, neg_inj] at hc
  exact hc

/-- Determinant identity `M.det = ∏ i, β i` from `HasFrobeniusEigenvalues`. -/
theorem HasFrobeniusEigenvalues.det_eq_prod {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R}
    (h : HasFrobeniusEigenvalues M β) : M.det = ∏ i : Fin n, β i := by
  have hc := congrArg (fun p : Polynomial R => p.coeff n) h.frobeniusEulerPoly_eq
  rw [coeff_frobeniusEulerPoly_dim, coeff_prod_one_sub_C_mul_X, spectralEsymm_dim] at hc
  have hsign : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← mul_pow]
    simp
  calc
    M.det = ((-1 : R) ^ n * (-1 : R) ^ n) * M.det := by rw [hsign, one_mul]
    _ = (-1 : R) ^ n * ((-1 : R) ^ n * M.det) := by ring
    _ = (-1 : R) ^ n * ((-1 : R) ^ n * ∏ i : Fin n, β i) := by rw [hc]
    _ = ((-1 : R) ^ n * (-1 : R) ^ n) * ∏ i : Fin n, β i := by ring
    _ = ∏ i : Fin n, β i := by rw [hsign, one_mul]

/-- Diagonal producer for `MatchesFrobeniusTraces`. -/
theorem matchesFrobeniusTraces_diagonal (β : Fin n → R) :
    MatchesFrobeniusTraces (Matrix.diagonal β) β := fun m _ => trace_diagonal_pow β m

/-- Upper-triangular producer for `MatchesFrobeniusTraces`. -/
theorem matchesFrobeniusTraces_of_isUpperTriangular {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsUpperTriangular) : MatchesFrobeniusTraces M (fun i => M i i) :=
  fun m _ => trace_pow_of_isUpperTriangular hM m

/-- Similarity invariance producer for `MatchesFrobeniusTraces`. -/
theorem MatchesFrobeniusTraces.units_conj (P : (Matrix (Fin n) (Fin n) R)ˣ)
    {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R} (h : MatchesFrobeniusTraces M β) :
    MatchesFrobeniusTraces (P.val * M * P.inv) β := by
  intro m hm
  rw [trace_units_conj_pow]
  exact h m hm

/-- Weyl-permutation invariance of `MatchesFrobeniusTraces`. -/
theorem MatchesFrobeniusTraces.perm (σ : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin n) R} {β : Fin n → R} (h : MatchesFrobeniusTraces M β) :
    MatchesFrobeniusTraces M (β ∘ σ) := by
  intro m hm
  rw [h m hm]
  exact (Equiv.sum_comp σ (fun i => (β i) ^ m)).symm

end SpectralPredicates

section DomainAndCharZeroPredicates

/-- Over an integral domain `D`, `HasFrobeniusEigenvalues M β` implies `(M ^ m).trace =
∑ i, (β i) ^ m` for every `m : ℕ`. -/
theorem HasFrobeniusEigenvalues.trace_pow_eq {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]
    {M : Matrix (Fin n) (Fin n) D} {β : Fin n → D} (h : HasFrobeniusEigenvalues M β) (m : ℕ) :
    (M ^ m).trace = ∑ i : Fin n, (β i) ^ m := by
  have htr := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits h.splits (Polynomial.X ^ m)
  simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] at htr
  have hroots : M.charpoly.roots = Multiset.map β Finset.univ.val := by
    have hcp : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) := h
    rw [hcp, roots_fin_prod_X_sub_C]
  rw [htr, hroots, Multiset.map_map]
  rfl

/-- Over an integral domain `D`, `HasFrobeniusEigenvalues` implies `MatchesFrobeniusTraces`. -/
theorem HasFrobeniusEigenvalues.matchesFrobeniusTraces {n : ℕ} {D : Type*}
    [CommRing D] [IsDomain D] {M : Matrix (Fin n) (Fin n) D} {β : Fin n → D}
    (h : HasFrobeniusEigenvalues M β) : MatchesFrobeniusTraces M β := fun m _ => h.trace_pow_eq m

/-- Characteristic-zero trace-formula producer for `HasFrobeniusEigenvalues`. -/
theorem hasFrobeniusEigenvalues_of_trace_pow_eq {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin n) (Fin n) K} {β : Fin n → K} (h : MatchesFrobeniusTraces M β) :
    HasFrobeniusEigenvalues M β := charpoly_eq_prod_of_trace_pow_eq h

/-- **Master Equivalence in Characteristic Zero**: `MatchesFrobeniusTraces M β` is equivalent to
`HasFrobeniusEigenvalues M β` over `[Field K] [CharZero K]`. -/
theorem matchesFrobeniusTraces_iff_hasFrobeniusEigenvalues {n : ℕ} {K : Type*}
    [Field K] [CharZero K] {M : Matrix (Fin n) (Fin n) K} {β : Fin n → K} :
    MatchesFrobeniusTraces M β ↔ HasFrobeniusEigenvalues M β :=
  ⟨hasFrobeniusEigenvalues_of_trace_pow_eq, HasFrobeniusEigenvalues.matchesFrobeniusTraces⟩

end DomainAndCharZeroPredicates

/-! ### 7. Concrete Non-Diagonal $2 \times 2$ and $3 \times 3$ Rational Frobenius Witnesses -/

private lemma fin2_mul_eq {R : Type*} [Semiring R] (A B C : Matrix (Fin 2) (Fin 2) R)
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0) (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) : A * B = C := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma fin3_mul_eq {R : Type*} [Semiring R] (A B C : Matrix (Fin 3) (Fin 3) R)
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0 = C 0 0)
    (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 + A 0 2 * B 2 1 = C 0 1)
    (h02 : A 0 0 * B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2 = C 0 2)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 + A 1 2 * B 2 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1 = C 1 1)
    (h12 : A 1 0 * B 0 2 + A 1 1 * B 1 2 + A 1 2 * B 2 2 = C 1 2)
    (h20 : A 2 0 * B 0 0 + A 2 1 * B 1 0 + A 2 2 * B 2 0 = C 2 0)
    (h21 : A 2 0 * B 0 1 + A 2 1 * B 1 1 + A 2 2 * B 2 1 = C 2 1)
    (h22 : A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 = C 2 2) : A * B = C := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22

/-- Prescribed Frobenius eigenvalue pair `![2, 3]` over `ℚ`. -/
def qFrobeniusEigenvalues2 : Fin 2 → ℚ := ![2, 3]

/-- Explicit definitional unfolding of `qFrobeniusEigenvalues2`. -/
theorem qFrobeniusEigenvalues2_def : qFrobeniusEigenvalues2 = ![(2 : ℚ), 3] := rfl

/-- First coordinate of `qFrobeniusEigenvalues2`. -/
@[simp] theorem qFrobeniusEigenvalues2_zero : qFrobeniusEigenvalues2 0 = 2 := rfl

/-- Second coordinate of `qFrobeniusEigenvalues2`. -/
@[simp] theorem qFrobeniusEigenvalues2_one : qFrobeniusEigenvalues2 1 = 3 := rfl

/-- Invertible $GL_2(\mathbb{Z}) \subset GL_2(\mathbb{Q})$ change-of-basis unit. -/
def qFrobeniusBasis2 : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := Matrix.of ![![1, 1], ![1, 2]]
  inv := Matrix.of ![![2, -1], ![-1, 1]]
  val_inv := by exact fin2_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  inv_val := by exact fin2_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Forward matrix of `qFrobeniusBasis2`. -/
@[simp] theorem qFrobeniusBasis2_val :
    qFrobeniusBasis2.val = Matrix.of ![![(1 : ℚ), 1], ![1, 2]] := rfl

/-- Inverse matrix of `qFrobeniusBasis2`. -/
theorem qFrobeniusBasis2_inv : qFrobeniusBasis2.inv = Matrix.of ![![(2 : ℚ), -1], ![-1, 1]] := rfl

/-- Concrete non-diagonal, non-triangular $2 \times 2$ Frobenius matrix over `ℚ`. -/
def qFrobeniusMat2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![-2, 4]]

/-- Explicit definitional unfolding of `qFrobeniusMat2`. -/
theorem qFrobeniusMat2_def : qFrobeniusMat2 = Matrix.of ![![(1 : ℚ), 1], ![-2, 4]] := rfl

/-- Entrywise `@[simp]` unfolding of `qFrobeniusMat2`. -/
@[simp] theorem qFrobeniusMat2_apply (i j : Fin 2) :
    qFrobeniusMat2 i j = ![![(1 : ℚ), 1], ![-2, 4]] i j := rfl

/-- `qFrobeniusMat2` is conjugate via `qFrobeniusBasis2` to `Matrix.diagonal ![2, 3]`. -/
theorem qFrobeniusMat2_eq_conj : qFrobeniusMat2 =
      qFrobeniusBasis2.val * Matrix.diagonal qFrobeniusEigenvalues2 * qFrobeniusBasis2.inv := by
  rw [qFrobeniusMat2_def, qFrobeniusBasis2_val, qFrobeniusBasis2_inv, qFrobeniusEigenvalues2_def]
  have h1 : Matrix.of ![![(1 : ℚ), 1], ![1, 2]] * Matrix.diagonal ![(2 : ℚ), 3] =
      Matrix.of ![![(2 : ℚ), 3], ![2, 6]] :=
    fin2_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  exact (fin2_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm

/-- Concrete $2 \times 2$ non-diagonal producer for `HasFrobeniusEigenvalues` over `ℚ`. -/
theorem hasFrobeniusEigenvalues_qFrobeniusMat2 :
    HasFrobeniusEigenvalues qFrobeniusMat2 qFrobeniusEigenvalues2 := by
  rw [qFrobeniusMat2_eq_conj]
  exact (hasFrobeniusEigenvalues_diagonal qFrobeniusEigenvalues2).units_conj qFrobeniusBasis2

/-- Concrete $2 \times 2$ non-diagonal producer for `MatchesFrobeniusTraces` over `ℚ`. -/
theorem matchesFrobeniusTraces_qFrobeniusMat2 :
    MatchesFrobeniusTraces qFrobeniusMat2 qFrobeniusEigenvalues2 :=
  hasFrobeniusEigenvalues_qFrobeniusMat2.matchesFrobeniusTraces

/-- Explicit characteristic polynomial `X ^ 2 - 5 * X + 6` of `qFrobeniusMat2`. -/
theorem charpoly_qFrobeniusMat2 :
    qFrobeniusMat2.charpoly = Polynomial.X ^ 2 - 5 * Polynomial.X + 6 := by
  have hcp : qFrobeniusMat2.charpoly =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (qFrobeniusEigenvalues2 i)) :=
    hasFrobeniusEigenvalues_qFrobeniusMat2
  rw [hcp, Fin.prod_univ_two]
  simp only [qFrobeniusEigenvalues2_zero, qFrobeniusEigenvalues2_one, map_ofNat]
  ring

/-- Explicit reciprocal Euler polynomial `1 - 5 * X + 6 * X ^ 2` of `qFrobeniusMat2`. -/
theorem frobeniusEulerPoly_qFrobeniusMat2 :
    frobeniusEulerPoly qFrobeniusMat2 = 1 - 5 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
  rw [hasFrobeniusEigenvalues_qFrobeniusMat2.frobeniusEulerPoly_eq, Fin.prod_univ_two]
  simp only [qFrobeniusEigenvalues2_zero, qFrobeniusEigenvalues2_one, map_ofNat]
  ring

/-- Explicit power traces `tr(M₂) = 5`, `tr(M₂²) = 13`, and determinant `det(M₂) = 6`. -/
theorem trace_pows_and_det_qFrobeniusMat2 :
    qFrobeniusMat2.trace = 5 ∧ (qFrobeniusMat2 ^ 2).trace = 13 ∧ qFrobeniusMat2.det = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hasFrobeniusEigenvalues_qFrobeniusMat2.trace_eq_sum, Fin.sum_univ_two]
    norm_num
  · rw [hasFrobeniusEigenvalues_qFrobeniusMat2.trace_pow_eq 2, Fin.sum_univ_two]
    norm_num
  · rw [hasFrobeniusEigenvalues_qFrobeniusMat2.det_eq_prod, Fin.prod_univ_two]
    norm_num

/-- Prescribed Frobenius eigenvalue triple `![1, 2, 5]` over `ℚ`. -/
def qFrobeniusEigenvalues3 : Fin 3 → ℚ := ![1, 2, 5]

/-- Explicit definitional unfolding of `qFrobeniusEigenvalues3`. -/
theorem qFrobeniusEigenvalues3_def : qFrobeniusEigenvalues3 = ![(1 : ℚ), 2, 5] := rfl

/-- First coordinate of `qFrobeniusEigenvalues3`. -/
@[simp] theorem qFrobeniusEigenvalues3_zero : qFrobeniusEigenvalues3 0 = 1 := rfl

/-- Second coordinate of `qFrobeniusEigenvalues3`. -/
@[simp] theorem qFrobeniusEigenvalues3_one : qFrobeniusEigenvalues3 1 = 2 := rfl

/-- Third coordinate of `qFrobeniusEigenvalues3`. -/
@[simp] theorem qFrobeniusEigenvalues3_two : qFrobeniusEigenvalues3 2 = 5 := rfl

/-- Invertible $GL_3(\mathbb{Z}) \subset GL_3(\mathbb{Q})$ change-of-basis unit. -/
def qFrobeniusBasis3 : (Matrix (Fin 3) (Fin 3) ℚ)ˣ where
  val := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 1, 1]]
  inv := Matrix.of ![![0, -1, 1], ![1, 1, -1], ![-1, 0, 1]]
  val_inv := by
    exact fin3_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  inv_val := by
    exact fin3_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Forward matrix of `qFrobeniusBasis3`. -/
@[simp] theorem qFrobeniusBasis3_val :
    qFrobeniusBasis3.val = Matrix.of ![![(1 : ℚ), 1, 0], ![0, 1, 1], ![1, 1, 1]] := rfl

/-- Inverse matrix of `qFrobeniusBasis3`. -/
theorem qFrobeniusBasis3_inv :
    qFrobeniusBasis3.inv = Matrix.of ![![(0 : ℚ), -1, 1], ![1, 1, -1], ![-1, 0, 1]] := rfl

/-- Concrete non-diagonal, non-triangular $3 \times 3$ Frobenius matrix over `ℚ`. -/
def qFrobeniusMat3 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 1, -1], ![-3, 2, 3], ![-3, 1, 4]]

/-- Explicit definitional unfolding of `qFrobeniusMat3`. -/
theorem qFrobeniusMat3_def :
    qFrobeniusMat3 = Matrix.of ![![(2 : ℚ), 1, -1], ![-3, 2, 3], ![-3, 1, 4]] := rfl

/-- Entrywise `@[simp]` unfolding of `qFrobeniusMat3`. -/
@[simp] theorem qFrobeniusMat3_apply (i j : Fin 3) :
    qFrobeniusMat3 i j = ![![(2 : ℚ), 1, -1], ![-3, 2, 3], ![-3, 1, 4]] i j := rfl

/-- `qFrobeniusMat3` is conjugate via `qFrobeniusBasis3` to `Matrix.diagonal ![1, 2, 5]`. -/
theorem qFrobeniusMat3_eq_conj : qFrobeniusMat3 =
      qFrobeniusBasis3.val * Matrix.diagonal qFrobeniusEigenvalues3 * qFrobeniusBasis3.inv := by
  rw [qFrobeniusMat3_def, qFrobeniusBasis3_val, qFrobeniusBasis3_inv, qFrobeniusEigenvalues3_def]
  have h1 : Matrix.of ![![(1 : ℚ), 1, 0], ![0, 1, 1], ![1, 1, 1]] *
      Matrix.diagonal ![(1 : ℚ), 2, 5] = Matrix.of ![![(1 : ℚ), 2, 0], ![0, 2, 5], ![1, 2, 5]] :=
    fin3_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  exact (fin3_mul_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm

/-- Concrete $3 \times 3$ non-diagonal producer for `HasFrobeniusEigenvalues` over `ℚ`. -/
theorem hasFrobeniusEigenvalues_qFrobeniusMat3 :
    HasFrobeniusEigenvalues qFrobeniusMat3 qFrobeniusEigenvalues3 := by
  rw [qFrobeniusMat3_eq_conj]
  exact (hasFrobeniusEigenvalues_diagonal qFrobeniusEigenvalues3).units_conj qFrobeniusBasis3

/-- Concrete $3 \times 3$ non-diagonal producer for `MatchesFrobeniusTraces` over `ℚ`. -/
theorem matchesFrobeniusTraces_qFrobeniusMat3 :
    MatchesFrobeniusTraces qFrobeniusMat3 qFrobeniusEigenvalues3 :=
  hasFrobeniusEigenvalues_qFrobeniusMat3.matchesFrobeniusTraces

/-- Explicit characteristic polynomial `X ^ 3 - 8 * X ^ 2 + 17 * X - 10` of `qFrobeniusMat3`. -/
theorem charpoly_qFrobeniusMat3 : qFrobeniusMat3.charpoly =
      Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 + 17 * Polynomial.X - 10 := by
  have hcp : qFrobeniusMat3.charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (qFrobeniusEigenvalues3 i)) :=
    hasFrobeniusEigenvalues_qFrobeniusMat3
  rw [hcp, Fin.prod_univ_three]
  simp only [qFrobeniusEigenvalues3_zero, qFrobeniusEigenvalues3_one, qFrobeniusEigenvalues3_two,
    map_one, map_ofNat]
  ring

/-- Explicit reciprocal Euler polynomial `1 - 8 * X + 17 * X ^ 2 - 10 * X ^ 3` of
`qFrobeniusMat3`. -/
theorem frobeniusEulerPoly_qFrobeniusMat3 : frobeniusEulerPoly qFrobeniusMat3 =
      1 - 8 * Polynomial.X + 17 * Polynomial.X ^ 2 - 10 * Polynomial.X ^ 3 := by
  rw [hasFrobeniusEigenvalues_qFrobeniusMat3.frobeniusEulerPoly_eq, Fin.prod_univ_three]
  simp only [qFrobeniusEigenvalues3_zero, qFrobeniusEigenvalues3_one, qFrobeniusEigenvalues3_two,
    map_one, map_ofNat]
  ring

/-- Explicit power traces `tr(M₃) = 8`, `tr(M₃²) = 30`, `tr(M₃³) = 134`, and `det(M₃) = 10`. -/
theorem trace_pows_and_det_qFrobeniusMat3 :
    qFrobeniusMat3.trace = 8 ∧ (qFrobeniusMat3 ^ 2).trace = 30 ∧
      (qFrobeniusMat3 ^ 3).trace = 134 ∧ qFrobeniusMat3.det = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hasFrobeniusEigenvalues_qFrobeniusMat3.trace_eq_sum, Fin.sum_univ_three]
    norm_num
  · rw [hasFrobeniusEigenvalues_qFrobeniusMat3.trace_pow_eq 2, Fin.sum_univ_three]
    norm_num
  · rw [hasFrobeniusEigenvalues_qFrobeniusMat3.trace_pow_eq 3, Fin.sum_univ_three]
    norm_num
  · rw [hasFrobeniusEigenvalues_qFrobeniusMat3.det_eq_prod, Fin.prod_univ_three]
    norm_num

/-! ### 8. Indispensability of `[CharZero K]`: Characteristic-$p$ Obstruction -/

/-- Over `ZMod 2`, every power `((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ m)` has trace `0`. -/
theorem zmod_two_trace_pow_one_eq_zero (m : ℕ) :
    (((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ m)).trace = 0 := by
  rw [one_pow, Matrix.trace_one, Fintype.card_fin]
  exact ZMod.natCast_self 2

/-- Over `ZMod 2`, `(1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly = X ^ 2 + 1`. -/
theorem zmod_two_charpoly_one_eq_X_sq_add_one :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly = Polynomial.X ^ 2 + 1 := by
  rw [Matrix.charpoly_one, Fintype.card_fin]
  have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← Polynomial.C_ofNat]
    have hz : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [hz, map_zero]
  calc
    (Polynomial.X - 1 : Polynomial (ZMod 2)) ^ 2
        = Polynomial.X ^ 2 - (2 : Polynomial (ZMod 2)) * Polynomial.X + 1 := by ring
    _ = Polynomial.X ^ 2 + 1 := by rw [htwo, zero_mul, sub_zero]

/-- **Sharpness of `[CharZero K]` over `ZMod 2`**: `M₁ = 1` and `M₂ = 0` over `ZMod 2` share all
positive power traces and split characteristic polynomials `(X - 1) ^ 2` and `X ^ 2`, yet
`M₁.charpoly ≠ M₂.charpoly` and `¬ HasFrobeniusEigenvalues M₁ 0`. -/
theorem zmod_two_sharpness_charZero :
    let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let M₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 0
    (∀ m : ℕ, 1 ≤ m → (M₁ ^ m).trace = (M₂ ^ m).trace) ∧
      (M₁.charpoly = (Polynomial.X - 1) ^ 2 ∧ M₂.charpoly = Polynomial.X ^ 2) ∧
      (M₁.charpoly.Splits ∧ M₂.charpoly.Splits) ∧
      (M₁.charpoly ≠ M₂.charpoly ∧ frobeniusEulerPoly M₁ ≠ frobeniusEulerPoly M₂) ∧
      (MatchesFrobeniusTraces M₁ 0 ∧ ¬ HasFrobeniusEigenvalues M₁ 0) := by
  dsimp only
  have hcp1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly = (Polynomial.X - 1) ^ 2 := by
    rw [Matrix.charpoly_one, Fintype.card_fin]
  have hcp0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly = Polynomial.X ^ 2 := by
    rw [Matrix.charpoly_zero, Fintype.card_fin]
  have hne : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly ≠
      (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly := by
    intro heq
    have hc0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) heq
    rw [zmod_two_charpoly_one_eq_X_sq_add_one, hcp0] at hc0
    simp at hc0
  refine ⟨?_, ⟨hcp1, hcp0⟩, ⟨?_, ?_⟩, ⟨hne, mt frobeniusEulerPoly_eq_iff.mp hne⟩, ⟨?_, ?_⟩⟩
  · intro m hm
    rw [zmod_two_trace_pow_one_eq_zero m, zero_pow (Nat.pos_iff_ne_zero.mp hm), Matrix.trace_zero]
  · rw [hcp1]
    exact (Polynomial.Splits.X_sub_C (1 : ZMod 2)).pow 2
  · rw [hcp0]
    exact Polynomial.Splits.X.pow 2
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [zmod_two_trace_pow_one_eq_zero m]
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hm.1)]
  · rw [hasFrobeniusEigenvalues_iff]
    have hprod0 : (∏ _i : Fin 2, (Polynomial.X - Polynomial.C ((0 : Fin 2 → ZMod 2) _i))) =
        (Polynomial.X : Polynomial (ZMod 2)) ^ 2 := by simp [sq]
    rw [hprod0, ← hcp0]
    exact hne

/-- **General Characteristic-$p$ Sharpness (`ZMod p` for any prime `p`)**: on `Fin p × Fin p`
matrices over `ZMod p`, `M₁ = 1` and `M₂ = 0` have identical vanishing positive power traces and
completely split characteristic polynomials `(X - 1) ^ p` and `X ^ p`, yet
`M₁.charpoly ≠ M₂.charpoly` and `frobeniusEulerPoly M₁ ≠ frobeniusEulerPoly M₂`. -/
theorem zmod_prime_sharpness_charZero (p : ℕ) [Fact (Nat.Prime p)] :
    let M₁ : Matrix (Fin p) (Fin p) (ZMod p) := 1
    let M₂ : Matrix (Fin p) (Fin p) (ZMod p) := 0
    (∀ m : ℕ, 1 ≤ m → (M₁ ^ m).trace = 0 ∧ (M₂ ^ m).trace = 0) ∧
      (M₁.charpoly = (Polynomial.X - 1) ^ p ∧ M₂.charpoly = Polynomial.X ^ p) ∧
      (M₁.charpoly.Splits ∧ M₂.charpoly.Splits) ∧
      (M₁.charpoly ≠ M₂.charpoly ∧ frobeniusEulerPoly M₁ ≠ frobeniusEulerPoly M₂) := by
  dsimp only
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hcp1 : (1 : Matrix (Fin p) (Fin p) (ZMod p)).charpoly = (Polynomial.X - 1) ^ p := by
    rw [Matrix.charpoly_one, Fintype.card_fin]
  have hcp0 : (0 : Matrix (Fin p) (Fin p) (ZMod p)).charpoly = Polynomial.X ^ p := by
    rw [Matrix.charpoly_zero, Fintype.card_fin]
  have hne : (1 : Matrix (Fin p) (Fin p) (ZMod p)).charpoly ≠
      (0 : Matrix (Fin p) (Fin p) (ZMod p)).charpoly := by
    intro heq
    have hc0 := congrArg (fun q : Polynomial (ZMod p) => q.coeff 0) heq
    have hr0 : ((Polynomial.X : Polynomial (ZMod p)) ^ p).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow]
      simp [hp_pos.ne]
    rw [charpoly_coeff_zero_eq_sign_det, Matrix.det_one, mul_one, hcp0, hr0] at hc0
    exact pow_ne_zero p (neg_ne_zero.mpr one_ne_zero) hc0
  refine ⟨?_, ⟨hcp1, hcp0⟩, ⟨?_, ?_⟩, ⟨hne, mt frobeniusEulerPoly_eq_iff.mp hne⟩⟩
  · intro m hm
    have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
    refine ⟨?_, ?_⟩
    · rw [one_pow, Matrix.trace_one, Fintype.card_fin]
      exact ZMod.natCast_self p
    · rw [zero_pow hm0, Matrix.trace_zero]
  · rw [hcp1]
    exact (Polynomial.Splits.X_sub_C (1 : ZMod p)).pow p
  · rw [hcp0]
    exact Polynomial.Splits.X.pow p

end ShimuraVarieties.FrobeniusCharpoly
