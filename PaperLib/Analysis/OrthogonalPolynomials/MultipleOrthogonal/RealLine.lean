module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Polynomial

/-!
# Multiple Orthogonal Polynomials on the Real Line

Algebraic and measure-theoretic foundations of multiple orthogonal polynomials on the real line
(MOPRL) for `M : Fin r → (R[X] →ₗ[R] R)` and `n : Fin r → ℕ` under standard Lean axioms:
block-Hankel moment matrices and multi-index normality, constructive canonical Type II (`moprlPoly`)
and Type I (`moprlTypeI`) polynomials, the Beckermann–Coussement–Van Assche / Kozhan–Vaktnäs
perfection criterion, Van Assche's nearest-neighbour recurrence relations, real-measure moment
functionals, and Angelesco's perfection theorem on pairwise disjoint compact intervals.

## Main declarations

* Moment matrix & perfection: `Polynomial.moprlMomentMatrix`, `Polynomial.moprlMomentMatrix_single`,
  `Polynomial.moprlMomentMatrix_single_det`, `Polynomial.IsMoprlNormal`,
  `Polynomial.isMoprlNormal_zero`, `Polynomial.isMoprlNormal_single_iff`,
  `Polynomial.IsMoprlPerfect`, `Polynomial.isMoprlPerfect_fin_one_iff`,
  `Polynomial.not_isMoprlNormal_const_pair`, `Polynomial.not_isMoprlPerfect_const_pair`.
* Type II & Type I MOPRL: `Polynomial.IsMoprlTypeII`, `Polynomial.exists_ne_zero_isMoprlTypeII`,
  `Polynomial.isMoprlNormal_iff_eq_zero_of_degree_lt`,
  `Polynomial.isMoprlNormal_iff_existsUnique_monic`, `Polynomial.moprlPoly`,
  `Polynomial.isMoprlTypeII_moprlPoly`, `Polynomial.moprlPoly_unique`,
  `Polynomial.eq_coeff_smul_moprlPoly`, `Polynomial.isMoprlNormal_add_single_iff`,
  `Polynomial.coeff_sum_ne_zero_of_isMoprlTypeII`, `Polynomial.moprlPoly_eq_inv_coeff_smul`,
  `Polynomial.isMoprlPerfect_of_exists_isMoprlTypeII`, `Polynomial.IsMoprlTypeI`,
  `Polynomial.moprlTypeI`, `Polynomial.isMoprlTypeI_moprlTypeI`, `Polynomial.moprlTypeI_norm`,
  `Polynomial.moprlTypeI_unique`, `Polynomial.isMoprlNormal_iff_existsUnique_typeI`.
* Nearest-neighbour recurrences & Angelesco perfection: `Polynomial.moprlRecurrenceA`,
  `Polynomial.moprlRecurrenceB`, `Polynomial.X_mul_moprlPoly`,
  `Polynomial.IsMoprlPerfect.X_mul_moprlPoly`, `Polynomial.X_mul_moprlTypeI`,
  `Polynomial.IsMoprlPerfect.X_mul_moprlTypeI`, `MeasureTheory.realMomentFunctional`,
  `MeasureTheory.realMomentFunctional_eq_integral`,
  `Polynomial.exists_sign_and_roots_nonneg_on_Icc`, `Polynomial.eq_zero_of_orthog_on_disjoint_Icc`,
  `MeasureTheory.isMoprlPerfect_realMomentFunctional_of_disjoint_Icc`,
  `MeasureTheory.isMoprlPerfect_volume_restrict_Icc`,
  `MeasureTheory.isMoprlPerfect_lebesgue_disjoint_pair`.
-/

@[expose] public section

open PaperLib.Polynomial
noncomputable section

open Finset MeasureTheory
open scoped Matrix Polynomial

namespace Polynomial

/-! ### 1. Block-Hankel Moment Matrix, Multi-Index Normality, and Perfection -/

section CommRing
variable {R : Type*} [CommRing R] {r : ℕ}

/-- The `|n| × |n|` block-Hankel moment matrix attached to `M : Fin r → (R[X] →ₗ[R] R)` and
`n : Fin r → ℕ`, with `(finSigmaFinEquiv ⟨j, p⟩, col)` entry `M j (X ^ (col.1 + p.1))`. -/
def moprlMomentMatrix (M : Fin r → (R[X] →ₗ[R] R)) (n : Fin r → ℕ) :
    Matrix (Fin (∑ j : Fin r, n j)) (Fin (∑ j : Fin r, n j)) R :=
  Matrix.of fun row col ↦ let jp := finSigmaFinEquiv.symm row; M jp.1 (X ^ (col.1 + jp.2.1))

theorem moprlMomentMatrix_def (M : Fin r → (R[X] →ₗ[R] R)) (n : Fin r → ℕ) :
    moprlMomentMatrix M n = Matrix.of fun row col ↦
      let jp := finSigmaFinEquiv.symm row; M jp.1 (X ^ (col.1 + jp.2.1)) := rfl

@[simp, grind =] theorem moprlMomentMatrix_apply (M : Fin r → (R[X] →ₗ[R] R)) (n : Fin r → ℕ)
    (row col : Fin (∑ j : Fin r, n j)) :
    moprlMomentMatrix M n row col =
      let jp := finSigmaFinEquiv.symm row; M jp.1 (X ^ (col.1 + jp.2.1)) := rfl

private lemma sigma_pair_apply {n : Fin r → ℕ} {α : Type*}
    (f : (jp : (i : Fin r) × Fin (n i)) → α) (j : Fin r) (p : Fin (n j)) :
    f (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, p⟩)) = f ⟨j, p⟩ := by
  rw [Equiv.symm_apply_apply]

/-- Evaluating `moprlMomentMatrix` at a block-row index `finSigmaFinEquiv ⟨j, p⟩`. -/
theorem moprlMomentMatrix_apply_sigma (M : Fin r → (R[X] →ₗ[R] R)) (n : Fin r → ℕ)
    (j : Fin r) (p : Fin (n j)) (col : Fin (∑ i : Fin r, n i)) :
    moprlMomentMatrix M n (finSigmaFinEquiv ⟨j, p⟩) col = M j (X ^ (col.1 + p.1)) :=
  sigma_pair_apply (fun jp ↦ M jp.1 (X ^ (col.1 + jp.2.1))) j p

private lemma finSigmaFinEquiv_symm_single (k : Fin r) (m : ℕ) (p : Fin m) :
    (@finSigmaFinEquiv r (Pi.single k m)).symm (finCongr (Fintype.sum_pi_single' k m).symm p) =
      ⟨k, finCongr (by simp : (Pi.single k m : Fin r → ℕ) k = m).symm p⟩ := by
  refine (Equiv.symm_apply_eq finSigmaFinEquiv).mpr ?_; ext; symm
  rw [finSigmaFinEquiv_apply, Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _; exact Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (Fin.ne_of_lt i.2) m

/-- At `Pi.single k m`, reindexing `moprlMomentMatrix` recovers `hankelMatrix (M k) m`. -/
theorem moprlMomentMatrix_single (M : Fin r → (R[X] →ₗ[R] R)) (k : Fin r) (m : ℕ) :
    (moprlMomentMatrix M (Pi.single k m)).submatrix
      (finCongr (Fintype.sum_pi_single' k m).symm)
      (finCongr (Fintype.sum_pi_single' k m).symm) = hankelMatrix (M k) m := by
  ext i j; rw [Matrix.submatrix_apply, moprlMomentMatrix_apply]
  change (fun jp : (a : Fin r) × Fin ((Pi.single k m : Fin r → ℕ) a) ↦
      M jp.1 (X ^ (j.1 + jp.2.1)))
    ((@finSigmaFinEquiv r (Pi.single k m)).symm (finCongr (Fintype.sum_pi_single' k m).symm i)) =
    hankelMatrix (M k) m i j
  rw [finSigmaFinEquiv_symm_single, hankelMatrix_apply]; simp [Nat.add_comm]

/-- Determinant of `moprlMomentMatrix M (Pi.single k m)` equals `(hankelMatrix (M k) m).det`. -/
theorem moprlMomentMatrix_single_det (M : Fin r → (R[X] →ₗ[R] R)) (k : Fin r) (m : ℕ) :
    (moprlMomentMatrix M (Pi.single k m)).det = (hankelMatrix (M k) m).det := by
  rw [← moprlMomentMatrix_single M k m, Matrix.det_submatrix_equiv_self]

/-- At the zero multi-index `0`, `moprlMomentMatrix M 0` is empty and has determinant `1`. -/
@[grind =] theorem moprlMomentMatrix_zero_det (M : Fin r → (R[X] →ₗ[R] R)) :
    (moprlMomentMatrix M 0).det = 1 := by
  simp

/-- A multi-index `n : Fin r → ℕ` is *normal* for `M` if `(moprlMomentMatrix M n).det ≠ 0`. -/
def IsMoprlNormal (M : Fin r → (R[X] →ₗ[R] R)) (n : Fin r → ℕ) : Prop :=
  (moprlMomentMatrix M n).det ≠ 0

theorem isMoprlNormal_def (M : Fin r → (R[X] →ₗ[R] R)) (n : Fin r → ℕ) :
    IsMoprlNormal M n = ((moprlMomentMatrix M n).det ≠ 0) := rfl

@[simp, grind =] theorem isMoprlNormal_iff {M : Fin r → (R[X] →ₗ[R] R)} {n : Fin r → ℕ} :
    IsMoprlNormal M n ↔ (moprlMomentMatrix M n).det ≠ 0 := Iff.rfl

/-- Over any nontrivial commutative ring, the zero multi-index `0` is normal. -/
theorem isMoprlNormal_zero [Nontrivial R] (M : Fin r → (R[X] →ₗ[R] R)) : IsMoprlNormal M 0 := by
  simp

/-- Normality at `Pi.single k m` reduces to nonvanishing of `(hankelMatrix (M k) m).det`. -/
theorem isMoprlNormal_single_iff (M : Fin r → (R[X] →ₗ[R] R)) (k : Fin r) (m : ℕ) :
    IsMoprlNormal M (Pi.single k m) ↔ (hankelMatrix (M k) m).det ≠ 0 := by
  rw [isMoprlNormal_iff, moprlMomentMatrix_single_det]

/-- A system `M : Fin r → (R[X] →ₗ[R] R)` is *perfect* if every multi-index is normal. -/
def IsMoprlPerfect (M : Fin r → (R[X] →ₗ[R] R)) : Prop := ∀ n : Fin r → ℕ, IsMoprlNormal M n

theorem isMoprlPerfect_def (M : Fin r → (R[X] →ₗ[R] R)) :
    IsMoprlPerfect M = ∀ n : Fin r → ℕ, IsMoprlNormal M n := rfl

@[simp, grind =] theorem isMoprlPerfect_iff {M : Fin r → (R[X] →ₗ[R] R)} :
    IsMoprlPerfect M ↔ ∀ n : Fin r → ℕ, IsMoprlNormal M n := Iff.rfl

/-- Every marginal functional `M k` of a perfect system is quasi-definite. -/
theorem IsMoprlPerfect.isQuasiDefinite {M : Fin r → (R[X] →ₗ[R] R)} (hM : IsMoprlPerfect M)
    (k : Fin r) : IsQuasiDefinite (M k) :=
  isQuasiDefinite_iff.mpr fun m ↦ (isMoprlNormal_single_iff M k m).mp (hM (Pi.single k m))

/-- For `r = 1`, `IsMoprlPerfect M` is equivalent to `IsQuasiDefinite (M 0)`. -/
theorem isMoprlPerfect_fin_one_iff (M : Fin 1 → (R[X] →ₗ[R] R)) :
    IsMoprlPerfect M ↔ IsQuasiDefinite (M 0) :=
  ⟨fun hM ↦ hM.isQuasiDefinite 0, fun hQ n ↦ by
    rw [show n = Pi.single 0 (n 0) by ext i; rw [Subsingleton.elim i 0]; simp,
      isMoprlNormal_single_iff]
    exact hQ.det_ne_zero (n 0)⟩

/-- A functional `L : R[X] →ₗ[R] R` is quasi-definite iff `fun _ : Fin 1 ↦ L` is perfect. -/
theorem isQuasiDefinite_iff_isMoprlPerfect (L : R[X] →ₗ[R] R) :
    IsQuasiDefinite L ↔ IsMoprlPerfect (fun _ : Fin 1 ↦ L) :=
  (isMoprlPerfect_fin_one_iff (fun _ : Fin 1 ↦ L)).symm

/-- Negative benchmark: identical functionals `fun _ : Fin 2 ↦ L` fail `IsMoprlNormal` at `(1, 1)`.
-/
theorem not_isMoprlNormal_const_pair (L : R[X] →ₗ[R] R) :
    ¬ IsMoprlNormal (fun _ : Fin 2 ↦ L) (fun _ : Fin 2 ↦ 1) := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  rw [isMoprlNormal_iff, not_not]
  refine Matrix.det_zero_of_row_eq
    (i := (finSigmaFinEquiv ⟨0, ⟨0, Nat.zero_lt_one⟩⟩ : Fin (∑ j : Fin 2, n j)))
    (j := finSigmaFinEquiv ⟨1, ⟨0, Nat.zero_lt_one⟩⟩)
    (fun h ↦ absurd (congrArg Sigma.fst (finSigmaFinEquiv.injective h)) (by decide)) ?_
  ext col; rw [moprlMomentMatrix_apply_sigma, moprlMomentMatrix_apply_sigma]

/-- Negative benchmark: identical functionals `fun _ : Fin 2 ↦ L` are never `IsMoprlPerfect`. -/
theorem not_isMoprlPerfect_const_pair (L : R[X] →ₗ[R] R) : ¬ IsMoprlPerfect (fun _ : Fin 2 ↦ L) :=
  fun h ↦ not_isMoprlNormal_const_pair L (h (fun _ ↦ 1))

end CommRing

/-! ### 2. Type II MOPRL, Canonical Monic Polynomials, Step Normality, and Perfection Criterion -/

section Field
variable {K : Type*} [Field K] {r : ℕ}

private lemma sum_add_single (n : Fin r → ℕ) (j : Fin r) :
    ∑ i : Fin r, (n + (Pi.single j 1 : Fin r → ℕ)) i = ∑ i : Fin r, n i + 1 := by
  simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, Fintype.sum_pi_single' j 1]

private lemma sub_add_single_cancel {n : Fin r → ℕ} {j : Fin r} (hj : 1 ≤ n j) :
    n - (Pi.single j 1 : Fin r → ℕ) + (Pi.single j 1 : Fin r → ℕ) = n := by
  ext i; by_cases hij : i = j
  · subst hij; simp [Nat.sub_add_cancel hj]
  · simp [hij]

private lemma sum_sub_single {n : Fin r → ℕ} {j : Fin r} (hj : 1 ≤ n j) :
    ∑ i : Fin r, (n - (Pi.single j 1 : Fin r → ℕ)) i = ∑ i : Fin r, n i - 1 := by
  have hs := sum_add_single (n - (Pi.single j 1 : Fin r → ℕ)) j
  rw [sub_add_single_cancel hj] at hs; omega

private lemma apply_C_mul_mul (L : K[X] →ₗ[K] K) (c : K) (p q : K[X]) :
    L (C c * p * q) = c * L (p * q) := by
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma degree_lt_succ_iff {p : K[X]} {N : ℕ} :
    p.degree < ((N + 1 : ℕ) : WithBot ℕ) ↔ p.degree ≤ (N : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero, degree_le_iff_coeff_zero]
  exact ⟨fun h m hm ↦ h m (by have := Nat.cast_lt.mp hm; omega),
    fun h m hm ↦ h m (Nat.cast_lt.mpr (by omega))⟩

private lemma degree_sub_C_mul_X_pow_lt {p : K[X]} {d : ℕ} (hp : p.degree ≤ (d : WithBot ℕ)) :
    (p - C (p.coeff d) * X ^ d).degree < (d : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]; intro m hm
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · rw [coeff_eq_zero_of_degree_lt (hp.trans_lt (Nat.cast_lt.mpr hgt)),
      ite_eq_right (by omega), sub_zero]

private lemma eq_sum_fin_of_degree_lt {p : K[X]} {N : ℕ} (hp : p.degree < (N : WithBot ℕ)) :
    p = ∑ col : Fin N, C (p.coeff col.1) * X ^ col.1 := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (p.coeff i) * X ^ i) N]
    exact as_sum_range_C_mul_X_pow' p ((natDegree_lt_iff_degree_lt hp0).mpr hp)

private lemma coeff_sum_fin_lt {N : ℕ} (v : Fin N → K) (col : Fin N) :
    (∑ i : Fin N, C (v i) * X ^ i.1).coeff col.1 = v col := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single col (fun i _ hne ↦ ite_eq_right fun h ↦ hne (Fin.ext h.symm))
    (fun h ↦ absurd (mem_univ col) h), ite_eq_left rfl]

private lemma poly_sum_fin_ne_zero {N : ℕ} {v : Fin N → K} (hv : v ≠ 0) :
    (∑ col : Fin N, C (v col) * X ^ col.1) ≠ 0 := by
  intro h0; apply hv; ext col
  have hc := congrArg (fun p : K[X] ↦ p.coeff col.1) h0
  rw [coeff_sum_fin_lt, coeff_zero] at hc; exact hc

private lemma moprlMomentMatrix_mulVec_apply (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ)
    (v : Fin (∑ j : Fin r, n j) → K) (j : Fin r) (p : Fin (n j)) :
    (moprlMomentMatrix M n *ᵥ v) (finSigmaFinEquiv ⟨j, p⟩) =
      M j ((∑ col : Fin (∑ i : Fin r, n i), C (v col) * X ^ col.1) * X ^ p.1) := by
  rw [Finset.sum_mul, map_sum]; simp only [Matrix.mulVec, dotProduct, moprlMomentMatrix_apply_sigma]
  exact Finset.sum_congr rfl fun col _ ↦ by rw [apply_C_mul_mul, ← pow_add, mul_comm]

/-- Type II multiple orthogonality predicate: `P.degree ≤ ∑ j, n j` and `M j (P * X ^ k) = 0` for
all `j : Fin r` and `k < n j`. -/
def IsMoprlTypeII (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (P : K[X]) : Prop :=
  P.degree ≤ (∑ j : Fin r, n j : ℕ) ∧ ∀ (j : Fin r) (k : ℕ), k < n j → M j (P * X ^ k) = 0

theorem isMoprlTypeII_def (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (P : K[X]) :
    IsMoprlTypeII M n P = (P.degree ≤ (∑ j : Fin r, n j : ℕ) ∧
      ∀ (j : Fin r) (k : ℕ), k < n j → M j (P * X ^ k) = 0) := rfl

@[simp, grind =] theorem isMoprlTypeII_iff {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    {P : K[X]} :
    IsMoprlTypeII M n P ↔ P.degree ≤ (∑ j : Fin r, n j : ℕ) ∧
      ∀ (j : Fin r) (k : ℕ), k < n j → M j (P * X ^ k) = 0 := Iff.rfl

/-- Any Type II polynomial at `n` is `M j`-orthogonal to all polynomials of degree `< n j`. -/
theorem IsMoprlTypeII.orthog_of_degree_lt {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    {P : K[X]} (hP : IsMoprlTypeII M n P) (j : Fin r) {q : K[X]} (hq : q.degree < (n j : ℕ)) :
    M j (P * q) = 0 :=
  apply_mul_eq_zero_of_forall_lt_X_pow (fun _ hk ↦ by rw [mul_comm]; exact hP.2 j _ hk) hq

/-- For every `M` and multi-index `n`, there exists a nonzero Type II polynomial. -/
theorem exists_ne_zero_isMoprlTypeII (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    ∃ P : K[X], P ≠ 0 ∧ IsMoprlTypeII M n P := by
  let N := ∑ j : Fin r, n j
  let A : Matrix (Fin N) (Fin (N + 1)) K := Matrix.of fun row col ↦
    let jp := finSigmaFinEquiv.symm row; M jp.1 (X ^ (col.1 + jp.2.1))
  have hlt : Module.finrank K (Fin N → K) < Module.finrank K (Fin (N + 1) → K) := by simp
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hlt (f := A.mulVecLin))
  refine ⟨∑ col : Fin (N + 1), C (v col) * X ^ col.1, poly_sum_fin_ne_zero hv_ne,
    degree_lt_succ_iff.mp (degree_sum_fin_lt v), fun j k hk ↦ ?_⟩
  have hrow := congrFun (LinearMap.mem_ker.mp hv_mem) (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩)
  change (A *ᵥ v) (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) = 0 at hrow
  dsimp [A] at hrow; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
  rw [sigma_pair_apply (fun jp : (a : Fin r) × Fin (n a) ↦
    ∑ x : Fin (N + 1), M jp.1 (X ^ (x.1 + jp.2.1)) * v x) j ⟨k, hk⟩] at hrow
  rw [Finset.sum_mul, map_sum, ← hrow]
  exact Finset.sum_congr rfl fun col _ ↦ by rw [apply_C_mul_mul, ← pow_add, mul_comm]

/-- A multi-index `n` is normal iff the only polynomial of degree `< ∑ j, n j` satisfying all
`n`-orthogonality conditions is `0`. -/
theorem isMoprlNormal_iff_eq_zero_of_degree_lt (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    IsMoprlNormal M n ↔
      ∀ P : K[X], P.degree < (∑ j : Fin r, n j : ℕ) →
        (∀ j : Fin r, ∀ k < n j, M j (P * X ^ k) = 0) → P = 0 := by
  constructor
  · intro hn P hdeg horth
    let v : Fin (∑ j : Fin r, n j) → K := fun col ↦ P.coeff col.1
    have hP : P = ∑ col : Fin (∑ j : Fin r, n j), C (v col) * X ^ col.1 :=
      eq_sum_fin_of_degree_lt hdeg
    have hmul : moprlMomentMatrix M n *ᵥ v = 0 := by
      ext row; rcases hjp : finSigmaFinEquiv.symm row with ⟨j, p⟩
      rw [(Equiv.symm_apply_eq finSigmaFinEquiv).mp hjp, moprlMomentMatrix_mulVec_apply, ← hP,
        horth j p.1 p.2, Pi.zero_apply]
    rw [hP]; simp [Matrix.eq_zero_of_mulVec_eq_zero hn hmul]
  · intro hzero; by_contra hnot
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (not_not.mp hnot)
    refine poly_sum_fin_ne_zero hv_ne (hzero _ (degree_sum_fin_lt v) fun j k hk ↦ ?_)
    have hrow := congrFun hv_ker (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩)
    rwa [moprlMomentMatrix_mulVec_apply] at hrow

/-- Constructive canonical monic Type II polynomial of degree `∑ j, n j`, defined via
`(moprlMomentMatrix M n)⁻¹` (and equal to `1` at `n = 0`). -/
def moprlPoly (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) : K[X] :=
  X ^ (∑ j : Fin r, n j) - ∑ col : Fin (∑ j : Fin r, n j),
    C (((moprlMomentMatrix M n)⁻¹ *ᵥ fun row ↦
      let jp := finSigmaFinEquiv.symm row
      M jp.1 (X ^ (∑ i : Fin r, n i + jp.2.1))) col) * X ^ col.1

theorem moprlPoly_def (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    moprlPoly M n = X ^ (∑ j : Fin r, n j) - ∑ col : Fin (∑ j : Fin r, n j),
      C (((moprlMomentMatrix M n)⁻¹ *ᵥ fun row ↦
        let jp := finSigmaFinEquiv.symm row
        M jp.1 (X ^ (∑ i : Fin r, n i + jp.2.1))) col) * X ^ col.1 := rfl

@[simp, grind =] theorem moprlPoly_zero (M : Fin r → (K[X] →ₗ[K] K)) : moprlPoly M 0 = 1 := by
  simp [moprlPoly_def]

/-- Every `moprlPoly M n` is monic. -/
theorem moprlPoly_monic (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) : (moprlPoly M n).Monic := by
  rw [moprlPoly_def]
  exact (monic_X_pow _).sub_of_left (by rw [degree_X_pow]; exact degree_sum_fin_lt _)

@[simp, grind =] theorem moprlPoly_degree (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    (moprlPoly M n).degree = (∑ j : Fin r, n j : ℕ) := by
  rw [moprlPoly_def, degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt _

@[simp, grind =] theorem moprlPoly_natDegree (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    (moprlPoly M n).natDegree = ∑ j : Fin r, n j :=
  natDegree_eq_of_degree_eq_some (moprlPoly_degree M n)

private lemma degree_moprlPoly_sub_X_pow_lt (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    (moprlPoly M n - X ^ (∑ j : Fin r, n j)).degree < ((∑ j : Fin r, n j : ℕ) : WithBot ℕ) := by
  rw [moprlPoly_def, sub_sub_cancel_left, degree_neg]; exact degree_sum_fin_lt _

/-- Under `IsMoprlNormal M n`, `moprlPoly M n` is `M j`-orthogonal to `X ^ k` for `k < n j`. -/
theorem moprlPoly_orthog {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) (j : Fin r) {k : ℕ} (hk : k < n j) :
    M j (moprlPoly M n * X ^ k) = 0 := by
  let N := ∑ i : Fin r, n i
  let b : Fin N → K := fun row ↦ let jp := finSigmaFinEquiv.symm row; M jp.1 (X ^ (N + jp.2.1))
  have hsolve : (moprlMomentMatrix M n *ᵥ ((moprlMomentMatrix M n)⁻¹ *ᵥ b))
      (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) = b (finSigmaFinEquiv ⟨j, ⟨k, hk⟩⟩) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hn), Matrix.one_mulVec]
  rw [moprlPoly_def, sub_mul, map_sub, ← pow_add,
    ← moprlMomentMatrix_mulVec_apply M n ((moprlMomentMatrix M n)⁻¹ *ᵥ b) j ⟨k, hk⟩, hsolve]
  dsimp [b]; rw [sigma_pair_apply (fun jp ↦ M jp.1 (X ^ (N + jp.2.1))) j ⟨k, hk⟩, sub_self]

/-- Under `IsMoprlNormal M n`, `moprlPoly M n` satisfies `IsMoprlTypeII M n`. -/
theorem isMoprlTypeII_moprlPoly {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) : IsMoprlTypeII M n (moprlPoly M n) :=
  ⟨(moprlPoly_degree M n).le, fun j _ hk ↦ moprlPoly_orthog hn j hk⟩

/-- Under `IsMoprlNormal M n`, every Type II polynomial `Q` equals
`Q.coeff (∑ j, n j) • moprlPoly M n`. -/
theorem eq_coeff_smul_moprlPoly {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) {Q : K[X]} (hQ : IsMoprlTypeII M n Q) :
    Q = Q.coeff (∑ j : Fin r, n j) • moprlPoly M n := by
  let N := ∑ j : Fin r, n j
  have hdeg : (Q - Q.coeff N • moprlPoly M n).degree < (N : WithBot ℕ) := by
    rw [show Q - Q.coeff N • moprlPoly M n =
      (Q - C (Q.coeff N) * X ^ N) - Q.coeff N • (moprlPoly M n - X ^ N) by
        simp only [smul_eq_C_mul]; ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (degree_sub_C_mul_X_pow_lt hQ.1)
      ((degree_smul_le _ _).trans_lt (degree_moprlPoly_sub_X_pow_lt M n)))
  refine sub_eq_zero.mp ((isMoprlNormal_iff_eq_zero_of_degree_lt M n).mp hn _ hdeg fun j k hk ↦ ?_)
  rw [sub_mul, map_sub, smul_mul_assoc, map_smul, hQ.2 j k hk, moprlPoly_orthog hn j hk,
    smul_zero, sub_zero]

/-- Uniqueness of the monic Type II polynomial under `IsMoprlNormal M n`. -/
theorem moprlPoly_unique {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) {P : K[X]} (hPm : P.Monic) (hP : IsMoprlTypeII M n P) :
    P = moprlPoly M n := by
  have hsmul := eq_coeff_smul_moprlPoly hn hP
  have hlc : P.leadingCoeff = P.coeff (∑ j : Fin r, n j) := by
    conv_lhs => rw [hsmul]
    rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, (moprlPoly_monic M n).leadingCoeff,
      mul_one]
  rw [hsmul, ← hlc, hPm.leadingCoeff, one_smul]

/-- A multi-index `n` is normal iff there exists a unique monic Type II polynomial of degree
`∑ j, n j`. -/
theorem isMoprlNormal_iff_existsUnique_monic (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    IsMoprlNormal M n ↔
      ∃! P : K[X], P.Monic ∧ P.natDegree = ∑ j : Fin r, n j ∧ IsMoprlTypeII M n P := by
  refine ⟨fun hn ↦ ⟨moprlPoly M n,
    ⟨moprlPoly_monic M n, moprlPoly_natDegree M n, isMoprlTypeII_moprlPoly hn⟩,
    fun P ⟨hPm, _, hP⟩ ↦ moprlPoly_unique hn hPm hP⟩, ?_⟩
  rintro ⟨P, ⟨hPm, hPnd, hPII⟩, huniq⟩
  rw [isMoprlNormal_iff_eq_zero_of_degree_lt]; intro Q hQdeg hQorth
  have hPdeg : P.degree = (∑ j : Fin r, n j : ℕ) :=
    (degree_eq_natDegree hPm.ne_zero).trans (congrArg Nat.cast hPnd)
  have hlt : Q.degree < P.degree := hQdeg.trans_eq hPdeg.symm
  have hPQd : (P + Q).degree = (∑ j : Fin r, n j : ℕ) :=
    (degree_add_eq_left_of_degree_lt hlt).trans hPdeg
  exact add_eq_left.mp (huniq (P + Q) ⟨hPm.add_of_left hlt, natDegree_eq_of_degree_eq_some hPQd,
    hPQd.le, fun j k hk ↦ by rw [add_mul, map_add, hPII.2 j k hk, hQorth j k hk, add_zero]⟩)

/-- Step-normality criterion: when `n` is normal, `n + Pi.single j 1` is normal iff
`M j (moprlPoly M n * X ^ (n j)) ≠ 0`. -/
theorem isMoprlNormal_add_single_iff {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) (j : Fin r) :
    IsMoprlNormal M (n + Pi.single j 1) ↔ M j (moprlPoly M n * X ^ (n j)) ≠ 0 := by
  rw [isMoprlNormal_iff_eq_zero_of_degree_lt M (n + (Pi.single j 1 : Fin r → ℕ)), sum_add_single]
  constructor
  · intro hzero hvanish
    refine (moprlPoly_monic M n).ne_zero (hzero (moprlPoly M n) ?_ fun i k hk ↦ ?_)
    · rw [moprlPoly_degree]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    · by_cases hij : i = j
      · subst hij; rw [Pi.add_apply, Pi.single_eq_same] at hk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · exact moprlPoly_orthog hn i hlt
        · exact hvanish
      · rw [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hk
        exact moprlPoly_orthog hn i hk
  · intro hne P hPdeg hPorth
    have hPII : IsMoprlTypeII M n P := ⟨degree_lt_succ_iff.mp hPdeg, fun i k hk ↦ hPorth i k (by
      by_cases hij : i = j
      · subst hij; simp [Nat.lt_succ_of_lt hk]
      · simp [hij, hk])⟩
    have hPj : M j (P * X ^ (n j)) = 0 := hPorth j (n j) (by simp)
    have hsmul := eq_coeff_smul_moprlPoly hn hPII
    rw [hsmul, smul_mul_assoc, map_smul, smul_eq_mul] at hPj
    rcases mul_eq_zero.mp hPj with hc0 | hfalse
    · rw [hsmul, hc0, zero_smul]
    · exact absurd hfalse hne

/-- Under `IsMoprlNormal M n`, any Type II polynomial `Q` with `M j (Q * X ^ (n j)) ≠ 0` has
`Q.coeff (∑ i, n i) ≠ 0`. -/
theorem coeff_sum_ne_zero_of_isMoprlTypeII {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) {Q : K[X]} (hQ : IsMoprlTypeII M n Q) {j : Fin r}
    (hj : M j (Q * X ^ (n j)) ≠ 0) : Q.coeff (∑ i : Fin r, n i) ≠ 0 := by
  intro hc0; rw [eq_coeff_smul_moprlPoly hn hQ, hc0, zero_smul, zero_mul, map_zero] at hj
  exact hj rfl

/-- Under `IsMoprlNormal M n`, any Type II polynomial `Q` with `M j (Q * X ^ (n j)) ≠ 0` recovers
`moprlPoly M n = (Q.coeff (∑ i, n i))⁻¹ • Q`. -/
theorem moprlPoly_eq_inv_coeff_smul {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) {Q : K[X]} (hQ : IsMoprlTypeII M n Q) {j : Fin r}
    (hj : M j (Q * X ^ (n j)) ≠ 0) : moprlPoly M n = (Q.coeff (∑ i : Fin r, n i))⁻¹ • Q :=
  (eq_inv_smul_iff₀ (coeff_sum_ne_zero_of_isMoprlTypeII hn hQ hj)).mpr
    (eq_coeff_smul_moprlPoly hn hQ).symm

/-- **Beckermann–Coussement–Van Assche / Kozhan–Vaktnäs Perfection Criterion**: if for every `m`
there exists a Type II polynomial `Q` with `∀ j, M j (Q * X ^ (m j)) ≠ 0`, then `M` is perfect. -/
theorem isMoprlPerfect_of_exists_isMoprlTypeII {M : Fin r → (K[X] →ₗ[K] K)}
    (h : ∀ m : Fin r → ℕ, ∃ Q : K[X], IsMoprlTypeII M m Q ∧ ∀ j : Fin r, M j (Q * X ^ (m j)) ≠ 0) :
    IsMoprlPerfect M := by
  suffices ∀ N : ℕ, ∀ n : Fin r → ℕ, ∑ i : Fin r, n i = N → IsMoprlNormal M n from
    fun n ↦ this _ n rfl
  intro N; induction N with
  | zero =>
    intro n hn0
    rw [show n = 0 by ext i; exact Finset.sum_eq_zero_iff.mp hn0 i (mem_univ i)]
    exact isMoprlNormal_zero M
  | succ N ih =>
    intro n hn
    obtain ⟨j, _, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn.trans_ne (Nat.succ_ne_zero N))
    have hj : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hj0
    let m : Fin r → ℕ := n - (Pi.single j 1 : Fin r → ℕ)
    have hm_norm : IsMoprlNormal M m := ih m (by rw [sum_sub_single hj, hn]; rfl)
    obtain ⟨Q, hQII, hQne⟩ := h m
    have hPne : M j (moprlPoly M m * X ^ (m j)) ≠ 0 := fun h0 ↦ hQne j (by
      rw [eq_coeff_smul_moprlPoly hm_norm hQII, smul_mul_assoc, map_smul, h0, smul_zero])
    rw [← sub_add_single_cancel hj]
    exact (isMoprlNormal_add_single_iff hm_norm j).mpr hPne

/-! ### 3. Type I MOPRL and Biorthogonality -/

private lemma moprlMomentMatrix_transpose_mulVec_apply (M : Fin r → (K[X] →ₗ[K] K))
    (n : Fin r → ℕ) (v : Fin (∑ j : Fin r, n j) → K) (col : Fin (∑ j : Fin r, n j)) :
    ((moprlMomentMatrix M n)ᵀ *ᵥ v) col =
      ∑ j : Fin r,
        M j ((∑ q : Fin (n j), C (v (finSigmaFinEquiv ⟨j, q⟩)) * X ^ q.1) * X ^ col.1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, moprlMomentMatrix_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [sigma_pair_apply (fun jp ↦ M jp.1 (X ^ (col.1 + jp.2.1))) j q, apply_C_mul_mul, ← pow_add,
    Nat.add_comm q.1 col.1, mul_comm]

private lemma eq_zero_of_degree_lt_of_sum_apply_eq_zero {M : Fin r → (K[X] →ₗ[K] K)}
    {n : Fin r → ℕ} (hn : IsMoprlNormal M n) {A : Fin r → K[X]}
    (hdeg : ∀ j : Fin r, (A j).degree < (n j : WithBot ℕ))
    (horth : ∀ k : ℕ, k < ∑ j : Fin r, n j → ∑ j : Fin r, M j (A j * X ^ k) = 0) : A = 0 := by
  let v : Fin (∑ j : Fin r, n j) → K := fun row ↦
    let jp := finSigmaFinEquiv.symm row; (A jp.1).coeff jp.2.1
  have hAsum (j : Fin r) : A j = ∑ q : Fin (n j), C (v (finSigmaFinEquiv ⟨j, q⟩)) * X ^ q.1 := by
    conv_lhs => rw [eq_sum_fin_of_degree_lt (hdeg j)]
    exact Finset.sum_congr rfl fun q _ ↦ by
      dsimp [v]; rw [sigma_pair_apply (fun jp ↦ (A jp.1).coeff jp.2.1) j q]
  have hmul : (moprlMomentMatrix M n)ᵀ *ᵥ v = 0 := by
    ext col; rw [moprlMomentMatrix_transpose_mulVec_apply]; simp_rw [← hAsum]
    exact horth col.1 col.2
  have hdetT : (moprlMomentMatrix M n)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  ext j; rw [hAsum j]; simp [Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul]

/-- Type I multiple orthogonality predicate: `(A j).degree < n j` for all `j : Fin r`, and
`∑ j, M j (A j * X ^ k) = 0` whenever `k + 2 ≤ ∑ j, n j`. -/
def IsMoprlTypeI (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (A : Fin r → K[X]) : Prop :=
  (∀ j : Fin r, (A j).degree < (n j : WithBot ℕ)) ∧
    ∀ k : ℕ, k + 2 ≤ ∑ j : Fin r, n j → ∑ j : Fin r, M j (A j * X ^ k) = 0

theorem isMoprlTypeI_def (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (A : Fin r → K[X]) :
    IsMoprlTypeI M n A = ((∀ j : Fin r, (A j).degree < (n j : WithBot ℕ)) ∧
      ∀ k : ℕ, k + 2 ≤ ∑ j : Fin r, n j → ∑ j : Fin r, M j (A j * X ^ k) = 0) := rfl

@[simp, grind =] theorem isMoprlTypeI_iff {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    {A : Fin r → K[X]} :
    IsMoprlTypeI M n A ↔ (∀ j : Fin r, (A j).degree < (n j : WithBot ℕ)) ∧
      ∀ k : ℕ, k + 2 ≤ ∑ j : Fin r, n j → ∑ j : Fin r, M j (A j * X ^ k) = 0 := Iff.rfl

private lemma IsMoprlTypeI.sum_orthog_of_degree_lt {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    {A : Fin r → K[X]} (hA : IsMoprlTypeI M n A) {q : K[X]}
    (hq : q.degree < ((∑ j : Fin r, n j - 1 : ℕ) : WithBot ℕ)) :
    ∑ j : Fin r, M j (A j * q) = 0 := by
  rw [eq_sum_fin_of_degree_lt hq]; simp_rw [Finset.mul_sum, map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hterm (j : Fin r) : M j (A j * (C (q.coeff p.1) * X ^ p.1)) =
      q.coeff p.1 * M j (A j * X ^ p.1) := by
    rw [mul_comm (A j), apply_C_mul_mul, mul_comm (X ^ p.1)]
  simp_rw [hterm]; rw [← Finset.mul_sum, hA.2 p.1 (by have := p.2; omega), mul_zero]

/-- Constructive canonical Type I polynomial tuple, equal to `0` at `n = 0` and defined via
`((moprlMomentMatrix M n)ᵀ)⁻¹` when `1 ≤ ∑ j, n j`. -/
def moprlTypeI (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) : Fin r → K[X] :=
  let N := ∑ j : Fin r, n j
  let eTop : Fin N → K := fun col ↦ if col.1 + 1 = N then 1 else 0
  let c : Fin N → K := ((moprlMomentMatrix M n)ᵀ)⁻¹ *ᵥ eTop
  fun j ↦ ∑ q : Fin (n j), C (c (finSigmaFinEquiv ⟨j, q⟩)) * X ^ q.1

theorem moprlTypeI_def (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) :
    moprlTypeI M n = fun j ↦ ∑ q : Fin (n j),
      C ((((moprlMomentMatrix M n)ᵀ)⁻¹ *ᵥ
        fun col : Fin (∑ i : Fin r, n i) ↦ if col.1 + 1 = ∑ i : Fin r, n i then 1 else 0)
          (finSigmaFinEquiv ⟨j, q⟩)) * X ^ q.1 := rfl

@[simp, grind =] theorem moprlTypeI_zero (M : Fin r → (K[X] →ₗ[K] K)) : moprlTypeI M 0 = 0 := by
  ext j; simp [moprlTypeI_def]

private lemma moprlTypeI_apply_eq_zero_of_eq_zero (M : Fin r → (K[X] →ₗ[K] K)) {n : Fin r → ℕ}
    {j : Fin r} (hj : n j = 0) : moprlTypeI M n j = 0 := by
  have : IsEmpty (Fin (n j)) := by rw [hj]; infer_instance
  rw [moprlTypeI_def]; exact Finset.sum_of_isEmpty _

private lemma moprlTypeI_degree_lt (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (j : Fin r) :
    (moprlTypeI M n j).degree < (n j : WithBot ℕ) := degree_sum_fin_lt _

private lemma moprlTypeI_sum_X_pow_col {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) (col : Fin (∑ i : Fin r, n i)) :
    ∑ j : Fin r, M j (moprlTypeI M n j * X ^ col.1) =
      if col.1 + 1 = ∑ i : Fin r, n i then 1 else 0 := by
  have hunit : IsUnit (moprlMomentMatrix M n)ᵀ.det := by
    rw [Matrix.det_transpose]; exact IsUnit.mk0 _ hn
  let eTop : Fin (∑ i : Fin r, n i) → K := fun c ↦ if c.1 + 1 = ∑ i : Fin r, n i then 1 else 0
  have h : ((moprlMomentMatrix M n)ᵀ *ᵥ (((moprlMomentMatrix M n)ᵀ)⁻¹ *ᵥ eTop)) col = eTop col := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rwa [moprlMomentMatrix_transpose_mulVec_apply] at h

/-- Under `IsMoprlNormal M n`, `moprlTypeI M n` satisfies `IsMoprlTypeI M n`. -/
theorem isMoprlTypeI_moprlTypeI {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) : IsMoprlTypeI M n (moprlTypeI M n) :=
  ⟨moprlTypeI_degree_lt M n, fun k hk ↦ by
    simpa [show k + 1 ≠ ∑ i : Fin r, n i by omega] using moprlTypeI_sum_X_pow_col hn ⟨k, by omega⟩⟩

/-- Normalization of `moprlTypeI M n` at degree `∑ i, n i - 1` when `1 ≤ ∑ i, n i` and `n` is
normal. -/
theorem moprlTypeI_norm {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) (hN : 1 ≤ ∑ i : Fin r, n i) :
    ∑ j : Fin r, M j (moprlTypeI M n j * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
  simpa [show ∑ i : Fin r, n i - 1 + 1 = ∑ i : Fin r, n i by omega] using
    moprlTypeI_sum_X_pow_col hn ⟨∑ i : Fin r, n i - 1, by omega⟩

/-- Uniqueness of the normalized Type I polynomial vector when `1 ≤ ∑ i, n i` and `n` is normal. -/
theorem moprlTypeI_unique {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ}
    (hn : IsMoprlNormal M n) (hN : 1 ≤ ∑ i : Fin r, n i) {A : Fin r → K[X]}
    (hA : IsMoprlTypeI M n A)
    (hAnorm : ∑ j : Fin r, M j (A j * X ^ (∑ i : Fin r, n i - 1)) = 1) :
    A = moprlTypeI M n := by
  refine sub_eq_zero.mp (eq_zero_of_degree_lt_of_sum_apply_eq_zero hn
    (fun j ↦ (degree_sub_le _ _).trans_lt (max_lt (hA.1 j) (moprlTypeI_degree_lt M n j)))
    fun k hk ↦ ?_)
  simp_rw [Pi.sub_apply, sub_mul, map_sub, sum_sub_distrib]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
  · rw [hA.2 k (by omega), (isMoprlTypeI_moprlTypeI hn).2 k (by omega), sub_zero]
  · rw [hAnorm, moprlTypeI_norm hn hN, sub_self]

/-- For `1 ≤ ∑ j, n j`, `n` is normal iff there exists a unique Type I polynomial vector normalized
by `∑ j, M j (A j * X ^ (∑ i, n i - 1)) = 1`. -/
theorem isMoprlNormal_iff_existsUnique_typeI (M : Fin r → (K[X] →ₗ[K] K))
    {n : Fin r → ℕ} (hN : 1 ≤ ∑ j : Fin r, n j) :
    IsMoprlNormal M n ↔
      ∃! A : Fin r → K[X],
        IsMoprlTypeI M n A ∧ ∑ j : Fin r, M j (A j * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
  refine ⟨fun hn ↦ ⟨moprlTypeI M n, ⟨isMoprlTypeI_moprlTypeI hn, moprlTypeI_norm hn hN⟩,
    fun A ⟨hA, hAnorm⟩ ↦ moprlTypeI_unique hn hN hA hAnorm⟩, ?_⟩
  rintro ⟨A, ⟨hA, hAnorm⟩, huniq⟩; by_contra hnot
  have hdet0 : (moprlMomentMatrix M n)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact not_not.mp hnot
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let B : Fin r → K[X] := fun j ↦ ∑ q : Fin (n j), C (v (finSigmaFinEquiv ⟨j, q⟩)) * X ^ q.1
  have hBall (col : Fin (∑ j : Fin r, n j)) : ∑ j : Fin r, M j (B j * X ^ col.1) = 0 := by
    have hcol := congrFun hv_ker col; rwa [moprlMomentMatrix_transpose_mulVec_apply] at hcol
  have hAB : IsMoprlTypeI M n (A + B) :=
    ⟨fun j ↦ (degree_add_le _ _).trans_lt (max_lt (hA.1 j) (degree_sum_fin_lt _)),
      fun k hk ↦ by simp_rw [Pi.add_apply, add_mul, map_add, sum_add_distrib]
                    rw [hA.2 k hk, hBall ⟨k, by omega⟩, add_zero]⟩
  have hABnorm : ∑ j : Fin r, M j ((A + B) j * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
    simp_rw [Pi.add_apply, add_mul, map_add, sum_add_distrib]
    rw [hAnorm, hBall ⟨∑ i : Fin r, n i - 1, by omega⟩, add_zero]
  have hB0 : B = 0 := add_eq_left.mp (huniq (A + B) ⟨hAB, hABnorm⟩)
  apply hv_ne; ext row
  rcases hjp : finSigmaFinEquiv.symm row with ⟨j, q⟩
  have hc := congrArg (fun f : Fin r → K[X] ↦ (f j).coeff q.1) hB0
  dsimp [B] at hc; rw [coeff_sum_fin_lt] at hc
  rw [(Equiv.symm_apply_eq finSigmaFinEquiv).mp hjp]; exact hc

private lemma coeff_moprlTypeI_add_single_mul {M : Fin r → (K[X] →ₗ[K] K)} {m : Fin r → ℕ}
    (hm : IsMoprlNormal M m) {i : Fin r} (hmi : IsMoprlNormal M (m + Pi.single i 1)) :
    (moprlTypeI M (m + Pi.single i 1) i).coeff (m i) * M i (moprlPoly M m * X ^ (m i)) = 1 := by
  let m' : Fin r → ℕ := m + Pi.single i 1
  let N := ∑ s : Fin r, m s
  have hsum : ∑ s : Fin r, m' s = N + 1 := sum_add_single m i
  have hsum_sub : ∑ s : Fin r, m' s - 1 = N := by omega
  have hpair1 : ∑ s : Fin r, M s (moprlTypeI M m' s * moprlPoly M m) = 1 := by
    let Q := moprlPoly M m - X ^ N
    have hQdeg : Q.degree < ((∑ s : Fin r, m' s - 1 : ℕ) : WithBot ℕ) := by
      rw [hsum_sub]; exact degree_moprlPoly_sub_X_pow_lt M m
    simp_rw [show moprlPoly M m = X ^ N + Q by dsimp [Q]; ring, mul_add, map_add]
    rw [sum_add_distrib, show ∑ s : Fin r, M s (moprlTypeI M m' s * X ^ N) = 1 by
      have hnorm := moprlTypeI_norm hmi (by rw [hsum]; omega); rwa [hsum_sub] at hnorm,
      (isMoprlTypeI_moprlTypeI hmi).sum_orthog_of_degree_lt hQdeg, add_zero]
  have hpair2 : ∑ s : Fin r, M s (moprlTypeI M m' s * moprlPoly M m) =
      (moprlTypeI M m' i).coeff (m i) * M i (moprlPoly M m * X ^ (m i)) := by
    rw [Finset.sum_eq_single i]
    · let c := (moprlTypeI M m' i).coeff (m i)
      let R := moprlTypeI M m' i - C c * X ^ (m i)
      have hdeg_le : (moprlTypeI M m' i).degree ≤ (m i : WithBot ℕ) :=
        degree_lt_succ_iff.mp (by simpa [m'] using moprlTypeI_degree_lt M m' i)
      conv_lhs => rw [show moprlTypeI M m' i = C c * X ^ (m i) + R by dsimp [R]; ring]
      rw [add_mul, map_add, mul_comm R (moprlPoly M m),
        (isMoprlTypeII_moprlPoly hm).orthog_of_degree_lt i (degree_sub_C_mul_X_pow_lt hdeg_le),
        add_zero, apply_C_mul_mul, mul_comm (X ^ (m i))]
    · intro s _ hsi; rw [mul_comm]
      exact (isMoprlTypeII_moprlPoly hm).orthog_of_degree_lt s
        (by simpa [m', hsi] using moprlTypeI_degree_lt M m' s)
    · exact fun hi ↦ absurd (mem_univ i) hi
  exact hpair2.symm.trans hpair1

private lemma sum_moprlTypeI_mul_X_pow_sum {M : Fin r → (K[X] →ₗ[K] K)} {m : Fin r → ℕ}
    (hm : IsMoprlNormal M m) :
    ∑ i : Fin r, M i (moprlTypeI M m i * X ^ (∑ s : Fin r, m s)) =
      -(if 1 ≤ ∑ s : Fin r, m s then (moprlPoly M m).coeff (∑ s : Fin r, m s - 1) else 0) := by
  let N := ∑ s : Fin r, m s
  by_cases hN : 1 ≤ N
  · have hzero : ∑ i : Fin r, M i (moprlTypeI M m i * moprlPoly M m) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [mul_comm]
        exact (isMoprlTypeII_moprlPoly hm).orthog_of_degree_lt i (moprlTypeI_degree_lt M m i)
    let Q := moprlPoly M m - X ^ N
    have hQle : Q.degree ≤ ((N - 1 : ℕ) : WithBot ℕ) := degree_lt_succ_iff.mp
      ((degree_moprlPoly_sub_X_pow_lt M m).trans_eq (congrArg Nat.cast (by omega : N = N - 1 + 1)))
    have hQc : Q.coeff (N - 1) = (moprlPoly M m).coeff (N - 1) := by
      simp [Q, coeff_X_pow, show N - 1 ≠ N by omega]
    let R := Q - C (Q.coeff (N - 1)) * X ^ (N - 1)
    simp_rw [show moprlPoly M m = X ^ N + C (Q.coeff (N - 1)) * X ^ (N - 1) + R by
      dsimp [Q, R]; ring, mul_add, map_add] at hzero
    rw [sum_add_distrib, sum_add_distrib] at hzero
    have hmid : ∑ i : Fin r, M i (moprlTypeI M m i * (C (Q.coeff (N - 1)) * X ^ (N - 1))) =
        (moprlPoly M m).coeff (N - 1) := by
      have hterm (i : Fin r) :
          M i (moprlTypeI M m i * (C (Q.coeff (N - 1)) * X ^ (N - 1))) =
            Q.coeff (N - 1) * M i (moprlTypeI M m i * X ^ (N - 1)) := by
        rw [mul_comm (moprlTypeI M m i), apply_C_mul_mul, mul_comm (X ^ (N - 1))]
      simp_rw [hterm]; rw [← Finset.mul_sum, moprlTypeI_norm hm hN, mul_one, hQc]
    rw [hmid, (isMoprlTypeI_moprlTypeI hm).sum_orthog_of_degree_lt
      (degree_sub_C_mul_X_pow_lt hQle), add_zero] at hzero
    rw [ite_eq_left hN]; exact eq_neg_of_add_eq_zero_left hzero
  · have hm0 : m = 0 := by
      ext i; exact Finset.sum_eq_zero_iff.mp (by omega : ∑ s : Fin r, m s = 0) i (mem_univ i)
    rw [ite_eq_right hN, neg_zero, hm0, moprlTypeI_zero]; simp

/-! ### 4. Van Assche Nearest-Neighbour Recurrence Relations -/

/-- Off-diagonal nearest-neighbour recurrence coefficient `a_{n, j}`, equal to `0` when `n j = 0`
and `M j (moprlPoly M n * X ^ (n j)) / M j (moprlPoly M (n - Pi.single j 1) * X ^ (n j - 1))`
when `1 ≤ n j`. -/
def moprlRecurrenceA (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (j : Fin r) : K :=
  if n j = 0 then 0
  else M j (moprlPoly M n * X ^ (n j)) / M j (moprlPoly M (n - Pi.single j 1) * X ^ (n j - 1))

theorem moprlRecurrenceA_def (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (j : Fin r) :
    moprlRecurrenceA M n j = if n j = 0 then 0
      else M j (moprlPoly M n * X ^ (n j)) /
        M j (moprlPoly M (n - Pi.single j 1) * X ^ (n j - 1)) := rfl

/-- Vanishing of `moprlRecurrenceA M n j` when `n j = 0`. -/
theorem moprlRecurrenceA_of_eq_zero (M : Fin r → (K[X] →ₗ[K] K)) {n : Fin r → ℕ}
    {j : Fin r} (hj : n j = 0) : moprlRecurrenceA M n j = 0 := by
  rw [moprlRecurrenceA_def, ite_eq_left hj]

/-- Moment-ratio expression for `moprlRecurrenceA M n j` when `1 ≤ n j`. -/
theorem moprlRecurrenceA_of_one_le (M : Fin r → (K[X] →ₗ[K] K)) {n : Fin r → ℕ}
    {j : Fin r} (hj : 1 ≤ n j) :
    moprlRecurrenceA M n j =
      M j (moprlPoly M n * X ^ (n j)) / M j (moprlPoly M (n - Pi.single j 1) * X ^ (n j - 1)) := by
  rw [moprlRecurrenceA_def, ite_eq_right (by omega)]

/-- Diagonal nearest-neighbour recurrence coefficient `b_{n, j}` defined from the subleading
coefficients of `moprlPoly M n` and `moprlPoly M (n + Pi.single j 1)`. -/
def moprlRecurrenceB (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (j : Fin r) : K :=
  (if 1 ≤ ∑ i : Fin r, n i then (moprlPoly M n).coeff (∑ i : Fin r, n i - 1) else 0) -
    (moprlPoly M (n + Pi.single j 1)).coeff (∑ i : Fin r, n i)

theorem moprlRecurrenceB_def (M : Fin r → (K[X] →ₗ[K] K)) (n : Fin r → ℕ) (j : Fin r) :
    moprlRecurrenceB M n j =
      (if 1 ≤ ∑ i : Fin r, n i then (moprlPoly M n).coeff (∑ i : Fin r, n i - 1) else 0) -
        (moprlPoly M (n + Pi.single j 1)).coeff (∑ i : Fin r, n i) := rfl

private lemma coeff_X_mul_eq_ite (p : K[X]) (m : ℕ) :
    (X * p).coeff m = if 1 ≤ m then p.coeff (m - 1) else 0 := by
  cases m with | zero => simp | succ d => simp [coeff_X_mul]

/-- **Van Assche Type II Nearest-Neighbour Recurrence**: assuming normality of `n`,
`n + Pi.single k 1`, and `n - Pi.single j 1` whenever `1 ≤ n j`,
`X * moprlPoly M n = moprlPoly M (n + Pi.single k 1) + C (moprlRecurrenceB M n k) * moprlPoly M n +
  ∑ j, C (moprlRecurrenceA M n j) * (if n j = 0 then 0 else moprlPoly M (n - Pi.single j 1))`. -/
theorem X_mul_moprlPoly {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ} {k : Fin r}
    (hn : IsMoprlNormal M n) (hnk : IsMoprlNormal M (n + Pi.single k 1))
    (hnsub : ∀ j : Fin r, 1 ≤ n j → IsMoprlNormal M (n - Pi.single j 1)) :
    X * moprlPoly M n =
      moprlPoly M (n + Pi.single k 1) +
        C (moprlRecurrenceB M n k) * moprlPoly M n +
        ∑ j : Fin r, C (moprlRecurrenceA M n j) *
          (if n j = 0 then 0 else moprlPoly M (n - Pi.single j 1)) := by
  let N := ∑ i : Fin r, n i
  let D := X * moprlPoly M n - moprlPoly M (n + Pi.single k 1) -
    C (moprlRecurrenceB M n k) * moprlPoly M n
  let S := ∑ j : Fin r, C (moprlRecurrenceA M n j) *
    (if n j = 0 then 0 else moprlPoly M (n - Pi.single j 1))
  suffices hDS : D - S = 0 by
    have heq : D = S := sub_eq_zero.mp hDS; dsimp [D, S] at heq; linear_combination heq
  have hlead (m : Fin r → ℕ) : (moprlPoly M m).coeff (∑ i : Fin r, m i) = 1 := by
    rw [← moprlPoly_natDegree M m, coeff_natDegree]; exact (moprlPoly_monic M m).leadingCoeff
  have hgt (m : Fin r → ℕ) {d : ℕ} (hd : ∑ i : Fin r, m i < d) : (moprlPoly M m).coeff d = 0 :=
    coeff_eq_zero_of_degree_lt ((moprlPoly_degree M m).le.trans_lt (WithBot.coe_lt_coe.mpr hd))
  have hDdeg : D.degree < (N : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro m hm; dsimp [D]
    rw [coeff_X_mul_eq_ite, coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hlt1
    · rw [hlead n, moprlRecurrenceB_def]; ring
    · rcases eq_or_lt_of_le (show N + 1 ≤ m by omega) with rfl | hlt2
      · rw [ite_eq_left (by omega : 1 ≤ N + 1), Nat.add_sub_cancel, hlead n,
          show N + 1 = ∑ i : Fin r, (n + (Pi.single k 1 : Fin r → ℕ)) i from
            (sum_add_single n k).symm,
          hlead (n + Pi.single k 1), sum_add_single, hgt n (Nat.lt_succ_self N), mul_zero,
          sub_self, sub_zero]
      · rw [ite_eq_left (by omega : 1 ≤ m), hgt n (by omega),
          hgt (n + Pi.single k 1) (by rw [sum_add_single]; omega), hgt n (by omega),
          mul_zero, sub_zero, sub_zero]
  have hSdeg : S.degree < (N : WithBot ℕ) :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ ↦ by
      by_cases hj0 : n j = 0
      · simp [hj0]
      · have hj : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hj0
        have hNpos : 1 ≤ N :=
          le_trans hj (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
        have hsub_lt : ∑ i : Fin r, (n - (Pi.single j 1 : Fin r → ℕ)) i < N := by
          rw [sum_sub_single hj]; omega
        rw [ite_eq_right hj0, ← smul_eq_C_mul]
        exact (degree_smul_le _ _).trans_lt
          ((moprlPoly_degree M _).le.trans_lt (WithBot.coe_lt_coe.mpr hsub_lt)))
  refine (isMoprlNormal_iff_eq_zero_of_degree_lt M n).mp hn (D - S)
    ((degree_sub_le D S).trans_lt (max_lt hDdeg hSdeg)) fun i p hp ↦ ?_
  have hi : 1 ≤ n i := by omega
  have hpk : p < (n + (Pi.single k 1 : Fin r → ℕ)) i := by
    by_cases hik : i = k
    · subst hik; simp [Nat.lt_succ_of_lt hp]
    · simp [hik, hp]
  have hDi : M i (D * X ^ p) = M i (moprlPoly M n * X ^ (p + 1)) := by
    dsimp [D]
    rw [sub_mul, sub_mul, map_sub, map_sub, moprlPoly_orthog hnk i hpk, sub_zero, apply_C_mul_mul,
      moprlPoly_orthog hn i hp, mul_zero, sub_zero,
      show X * moprlPoly M n * X ^ p = moprlPoly M n * X ^ (p + 1) by rw [pow_succ]; ring]
  have hSi : M i (S * X ^ p) =
      moprlRecurrenceA M n i * M i (moprlPoly M (n - Pi.single i 1) * X ^ p) := by
    dsimp [S]; rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i]
    · rw [ite_eq_right (by omega : n i ≠ 0), apply_C_mul_mul]
    · intro j _ hji; by_cases hj0 : n j = 0
      · simp [hj0]
      · rw [ite_eq_right hj0, apply_C_mul_mul, moprlPoly_orthog
          (hnsub j (Nat.one_le_iff_ne_zero.mpr hj0)) i (by simpa [Ne.symm hji] using hp), mul_zero]
    · exact fun hi' ↦ absurd (mem_univ i) hi'
  rw [sub_mul, map_sub, hDi, hSi]
  rcases lt_or_eq_of_le (show p + 1 ≤ n i by omega) with hlt | hpeq
  · rw [moprlPoly_orthog hn i hlt,
      moprlPoly_orthog (hnsub i hi) i (by simp; omega), mul_zero, sub_zero]
  · have hdenom : M i (moprlPoly M (n - Pi.single i 1) * X ^ (n i - 1)) ≠ 0 := by
      simpa using (isMoprlNormal_add_single_iff (hnsub i hi) i).mp
        (by rwa [sub_add_single_cancel hi])
    rw [hpeq, show p = n i - 1 by omega, moprlRecurrenceA_of_one_le M hi,
      div_mul_cancel₀ _ hdenom, sub_self]

/-- Specialization of `X_mul_moprlPoly` to `IsMoprlPerfect M`. -/
theorem IsMoprlPerfect.X_mul_moprlPoly {M : Fin r → (K[X] →ₗ[K] K)}
    (hM : IsMoprlPerfect M) (n : Fin r → ℕ) (k : Fin r) :
    X * moprlPoly M n =
      moprlPoly M (n + Pi.single k 1) +
        C (moprlRecurrenceB M n k) * moprlPoly M n +
        ∑ j : Fin r, C (moprlRecurrenceA M n j) *
          (if n j = 0 then 0 else moprlPoly M (n - Pi.single j 1)) :=
  Polynomial.X_mul_moprlPoly (hM n) (hM _) (fun _ _ ↦ hM _)

/-- **Van Assche Type I Nearest-Neighbour Recurrence**: for `1 ≤ n k`, assuming normality of `n`
and of `n + Pi.single j 1` and `n - Pi.single j 1` whenever `1 ≤ n j`,
`X * moprlTypeI M n i = moprlTypeI M (n - Pi.single k 1) i +
  C (moprlRecurrenceB M (n - Pi.single k 1) k) * moprlTypeI M n i +
  ∑ j, C (moprlRecurrenceA M n j) * moprlTypeI M (n + Pi.single j 1) i`. -/
theorem X_mul_moprlTypeI {M : Fin r → (K[X] →ₗ[K] K)} {n : Fin r → ℕ} {k : Fin r}
    (hk : 1 ≤ n k) (hn : IsMoprlNormal M n)
    (hnadd : ∀ j : Fin r, 1 ≤ n j → IsMoprlNormal M (n + Pi.single j 1))
    (hnsub : ∀ j : Fin r, 1 ≤ n j → IsMoprlNormal M (n - Pi.single j 1)) (i : Fin r) :
    X * moprlTypeI M n i =
      moprlTypeI M (n - Pi.single k 1) i +
        C (moprlRecurrenceB M (n - Pi.single k 1) k) * moprlTypeI M n i +
        ∑ j : Fin r, C (moprlRecurrenceA M n j) * moprlTypeI M (n + Pi.single j 1) i := by
  let N := ∑ s : Fin r, n s
  have hN : 1 ≤ N := le_trans hk (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k))
  let D : Fin r → K[X] := fun s ↦ X * moprlTypeI M n s -
    (moprlTypeI M (n - Pi.single k 1) s +
      C (moprlRecurrenceB M (n - Pi.single k 1) k) * moprlTypeI M n s +
      ∑ j : Fin r, C (moprlRecurrenceA M n j) * moprlTypeI M (n + Pi.single j 1) s)
  suffices hD0 : D = 0 from sub_eq_zero.mp (congrFun hD0 i)
  refine eq_zero_of_degree_lt_of_sum_apply_eq_zero hn (fun s ↦ ?_) (fun m hm ↦ ?_)
  · let T := X * moprlTypeI M n s -
      C (moprlRecurrenceA M n s) * moprlTypeI M (n + Pi.single s 1) s
    have hTdeg : T.degree < (n s : WithBot ℕ) := by
      by_cases hs0 : n s = 0
      · dsimp [T]
        rw [moprlTypeI_apply_eq_zero_of_eq_zero M hs0, moprlRecurrenceA_of_eq_zero M hs0, hs0]; simp
      · have hs : 1 ≤ n s := Nat.one_le_iff_ne_zero.mpr hs0
        rw [degree_lt_iff_coeff_zero]; intro d hd; dsimp [T]
        rw [coeff_X_mul_eq_ite, ite_eq_left (by omega : 1 ≤ d), coeff_C_mul]
        rcases eq_or_lt_of_le hd with rfl | hgt
        · have h1 := coeff_moprlTypeI_add_single_mul hn (hnadd s hs)
          have h2 := coeff_moprlTypeI_add_single_mul (hnsub s hs)
            (by rwa [sub_add_single_cancel hs] :
              IsMoprlNormal M (n - Pi.single s 1 + Pi.single s 1))
          rw [sub_add_single_cancel hs,
            show (n - (Pi.single s 1 : Fin r → ℕ)) s = n s - 1 by simp] at h2
          rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h2,
            moprlRecurrenceA_of_one_le M hs, div_mul_eq_mul_div,
            mul_inv_cancel₀ (right_ne_zero_of_mul_eq_one h1), one_div, sub_self]
        · rw [coeff_eq_zero_of_degree_lt ((moprlTypeI_degree_lt M n s).trans_le
              (Nat.cast_le.mpr (show n s ≤ d - 1 by omega))),
            coeff_eq_zero_of_degree_lt
              ((moprlTypeI_degree_lt M (n + (Pi.single s 1 : Fin r → ℕ)) s).trans_le
                (by simp only [Pi.add_apply, Pi.single_eq_same]; exact Nat.cast_le.mpr hgt)),
            mul_zero, sub_zero]
    have herase : (∑ j ∈ univ.erase s,
        C (moprlRecurrenceA M n j) * moprlTypeI M (n + Pi.single j 1) s).degree <
        (n s : WithBot ℕ) :=
      (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe (n s))).mpr fun j hj ↦ by
        have hjs : (n + (Pi.single j 1 : Fin r → ℕ)) s = n s := by
          simp [Ne.symm (Finset.ne_of_mem_erase hj)]
        rw [← smul_eq_C_mul]
        exact (degree_smul_le _ _).trans_lt
          ((moprlTypeI_degree_lt M (n + (Pi.single j 1 : Fin r → ℕ)) s).trans_eq
            (congrArg Nat.cast hjs)))
    have hsub1 : (moprlTypeI M (n - Pi.single k 1) s).degree < (n s : WithBot ℕ) :=
      (moprlTypeI_degree_lt M (n - (Pi.single k 1 : Fin r → ℕ)) s).trans_le
        (Nat.cast_le.mpr (Nat.sub_le _ _))
    have hsub2 : (C (moprlRecurrenceB M (n - Pi.single k 1) k) * moprlTypeI M n s).degree <
        (n s : WithBot ℕ) := by
      rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt (moprlTypeI_degree_lt M n s)
    rw [show D s = T - moprlTypeI M (n - Pi.single k 1) s -
        C (moprlRecurrenceB M (n - Pi.single k 1) k) * moprlTypeI M n s -
        ∑ j ∈ univ.erase s, C (moprlRecurrenceA M n j) * moprlTypeI M (n + Pi.single j 1) s by
      dsimp [D, T]; rw [← Finset.add_sum_erase _ _ (mem_univ s)]; ring]
    exact (degree_sub_le _ _).trans_lt (max_lt
      ((degree_sub_le _ _).trans_lt (max_lt
        ((degree_sub_le _ _).trans_lt (max_lt hTdeg hsub1)) hsub2)) herase)
  · have hsum_j_zero : ∑ s : Fin r,
        M s ((∑ j : Fin r, C (moprlRecurrenceA M n j) * moprlTypeI M (n + Pi.single j 1) s) *
          X ^ m) = 0 := by
      simp_rw [Finset.sum_mul, map_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj0 : n j = 0
      · simp [moprlRecurrenceA_of_eq_zero M hj0]
      · simp_rw [apply_C_mul_mul]; rw [← Finset.mul_sum,
          (isMoprlTypeI_moprlTypeI (hnadd j (Nat.one_le_iff_ne_zero.mpr hj0))).2 m
            (by rw [sum_add_single]; omega), mul_zero]
    have hXshift (s : Fin r) : X * moprlTypeI M n s * X ^ m = moprlTypeI M n s * X ^ (m + 1) := by
      rw [pow_succ]; ring
    dsimp [D]; simp_rw [sub_mul, add_mul, map_sub, map_add, hXshift, apply_C_mul_mul]
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, hsum_j_zero, add_zero, ← Finset.mul_sum]
    have hsum_sub_k := sum_sub_single hk
    rcases lt_or_eq_of_le (show m + 1 ≤ N by omega) with hlt1 | hm_top
    · rcases lt_or_eq_of_le (show m + 2 ≤ N by omega) with hlt2 | hm_sub
      · rw [(isMoprlTypeI_moprlTypeI hn).2 (m + 1) (by omega),
          (isMoprlTypeI_moprlTypeI (hnsub k hk)).2 m (by rw [hsum_sub_k]; omega),
          (isMoprlTypeI_moprlTypeI hn).2 m (by omega), mul_zero, add_zero, sub_zero]
      · rw [show m + 1 = N - 1 by omega, moprlTypeI_norm hn hN,
          show m = ∑ x : Fin r, (n - (Pi.single k 1 : Fin r → ℕ)) x - 1 by rw [hsum_sub_k]; omega,
          moprlTypeI_norm (hnsub k hk) (by rw [hsum_sub_k]; omega),
          (isMoprlTypeI_moprlTypeI hn).2 _ (by rw [hsum_sub_k] at *; omega),
          mul_zero, add_zero, sub_self]
    · rw [hm_top, show m = N - 1 by omega, sum_moprlTypeI_mul_X_pow_sum hn, ite_eq_left hN,
        show N - 1 = ∑ s : Fin r, (n - (Pi.single k 1 : Fin r → ℕ)) s from hsum_sub_k.symm,
        sum_moprlTypeI_mul_X_pow_sum (hnsub k hk), hsum_sub_k, moprlTypeI_norm hn hN, mul_one,
        moprlRecurrenceB_def, sub_add_single_cancel hk, hsum_sub_k]
      ring

/-- Specialization of `X_mul_moprlTypeI` to `IsMoprlPerfect M`. -/
theorem IsMoprlPerfect.X_mul_moprlTypeI {M : Fin r → (K[X] →ₗ[K] K)}
    (hM : IsMoprlPerfect M) {n : Fin r → ℕ} {k : Fin r} (hk : 1 ≤ n k) (i : Fin r) :
    X * moprlTypeI M n i =
      moprlTypeI M (n - Pi.single k 1) i +
        C (moprlRecurrenceB M (n - Pi.single k 1) k) * moprlTypeI M n i +
        ∑ j : Fin r, C (moprlRecurrenceA M n j) * moprlTypeI M (n + Pi.single j 1) i :=
  Polynomial.X_mul_moprlTypeI hk (hM n) (fun _ _ ↦ hM _) (fun _ _ ↦ hM _) i

end Field

end Polynomial

/-! ### 5. Real-Measure Moment Functional, Angelesco Perfection, and Concrete Benchmarks -/

namespace MeasureTheory

/-- The `ℂ`-linear moment functional on `ℂ[X]` attached to a Borel measure `γ : Measure ℝ`,
sending `X ^ k` to `∫ x : ℝ, (x : ℂ) ^ k ∂γ`. -/
def realMomentFunctional (γ : Measure ℝ) : ℂ[X] →ₗ[ℂ] ℂ :=
  PaperLib.Polynomial.momentFunctional (fun k ↦ ∫ x : ℝ, (x : ℂ) ^ k ∂γ)

theorem realMomentFunctional_def (γ : Measure ℝ) :
    realMomentFunctional γ = momentFunctional (fun k ↦ ∫ x : ℝ, (x : ℂ) ^ k ∂γ) := rfl

@[simp, grind =] theorem realMomentFunctional_X_pow (γ : Measure ℝ) (k : ℕ) :
    realMomentFunctional γ (Polynomial.X ^ k) = ∫ x : ℝ, (x : ℂ) ^ k ∂γ :=
  PaperLib.Polynomial.momentFunctional_X_pow _ k

@[simp, grind =] theorem realMomentFunctional_C (γ : Measure ℝ) (c : ℂ) :
    realMomentFunctional γ (Polynomial.C c) = c * (γ.real Set.univ : ℂ) := by
  rw [realMomentFunctional_def, PaperLib.Polynomial.momentFunctional_C]; simp

@[simp, grind =] theorem realMomentFunctional_one (γ : Measure ℝ) :
    realMomentFunctional γ 1 = (γ.real Set.univ : ℂ) := by
  rw [← Polynomial.C_1, realMomentFunctional_C, one_mul]

private lemma integrable_of_continuous_of_compl_Icc_eq_zero {E : Type*} [NormedAddCommGroup E]
    (γ : Measure ℝ) [IsFiniteMeasure γ] {a b : ℝ} (hsupp : γ (Set.Icc a b)ᶜ = 0) {f : ℝ → E}
    (hf : Continuous f) : Integrable f γ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C ((ae_iff.mpr hsupp).mono fun x hx ↦ hC x hx)

/-- For a finite Borel measure `γ` supported in `Set.Icc a b`, `realMomentFunctional γ p` agrees
with `∫ x : ℝ, p.eval (x : ℂ) ∂γ`. -/
theorem realMomentFunctional_eq_integral (γ : Measure ℝ) [IsFiniteMeasure γ] {a b : ℝ}
    (hsupp : γ (Set.Icc a b)ᶜ = 0) (p : ℂ[X]) :
    realMomentFunctional γ p = ∫ x : ℝ, p.eval (x : ℂ) ∂γ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hc (r : ℂ[X]) : Continuous (fun x : ℝ ↦ r.eval (x : ℂ)) :=
      r.continuous.comp (Complex.continuous_ofReal : Continuous fun x : ℝ ↦ (x : ℂ))
    rw [map_add, hp, hq, ← integral_add
      (integrable_of_continuous_of_compl_Icc_eq_zero γ hsupp (hc p))
      (integrable_of_continuous_of_compl_Icc_eq_zero γ hsupp (hc q))]
    congr 1; ext x; simp
  | monomial k c =>
    rw [realMomentFunctional_def, momentFunctional_monomial, ← integral_const_mul]
    congr 1; ext x; simp

end MeasureTheory

namespace Polynomial

/-- **Odd-Multiplicity Root Sign-Change Lemma**: for every nonzero `Q : ℝ[X]` and `a < b`, there
exist `ε ∈ {1, -1}` and a finite set `S ⊆ Set.Ioo a b` of roots of `Q` such that
`0 ≤ ε * Q.eval x * ∏ r ∈ S, (x - r)` for all `x ∈ Set.Icc a b`. -/
theorem exists_sign_and_roots_nonneg_on_Icc {Q : ℝ[X]} (hQ : Q ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ ε ∈ ({1, -1} : Set ℝ), ∃ S : Finset ℝ,
      (∀ r ∈ S, r ∈ Set.Ioo a b ∧ Q.IsRoot r) ∧
      ∀ x ∈ Set.Icc a b, 0 ≤ ε * Q.eval x * ∏ r ∈ S, (x - r) := by
  classical
  let S := Q.roots.toFinset.filter (fun r ↦ r ∈ Set.Ioo a b ∧ Odd (Q.rootMultiplicity r))
  have hS_roots : ∀ r ∈ S, r ∈ Set.Ioo a b ∧ Q.IsRoot r := fun r hr ↦
    ⟨(Finset.mem_filter.mp hr).2.1,
      (mem_roots hQ).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)⟩
  obtain ⟨q, hqp, _, hqroots⟩ := Q.exists_prod_multiset_X_sub_C_mul
  have hQfac : Q = (∏ r ∈ Q.roots.toFinset, (X - C r) ^ Q.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hQ (by rw [hQfac, hq0, mul_zero])
  let A := Q.roots.toFinset.filter (· ∈ Set.Ioo a b)
  let B := Q.roots.toFinset.filter (· ∉ Set.Ioo a b)
  have hSA : S ⊆ A := fun r hr ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
  let R : ℝ[X] := (∏ r ∈ B, (X - C r) ^ Q.rootMultiplicity r) * q
  have hRno : ∀ x ∈ Set.Ioo a b, R.eval x ≠ 0 := fun x hx hRx ↦ by
    rw [eval_mul, eval_prod] at hRx; rcases mul_eq_zero.mp hRx with hB0 | hq0
    · rcases Finset.prod_eq_zero_iff.mp hB0 with ⟨r, hrB, hr0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      exact (Finset.mem_filter.mp hrB).2 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0) ▸ hx)
    · exact Multiset.notMem_zero x (hqroots ▸ (mem_roots hqne).mpr hq0)
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let ε : ℝ := if 0 < R.eval mid then 1 else -1
  have hε_mem : ε ∈ ({1, -1} : Set ℝ) := by dsimp [ε]; split_ifs <;> simp
  have hε_ne : ε ≠ 0 := by rcases hε_mem with h1 | h1 <;> rw [h1] <;> norm_num
  have hε_mid : 0 < ε * R.eval mid := by
    dsimp [ε]; split_ifs with hp
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hp) (hRno mid hmid)]
  have hε_pos : ∀ x ∈ Set.Ioo a b, 0 < ε * R.eval x := fun x hx ↦ by
    by_contra hle; push Not at hle
    obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value hx hmid
      (continuous_const.mul R.continuous).continuousOn ⟨hle, hε_mid.le⟩
    exact mul_ne_zero hε_ne (hRno c hc) hce
  have heven : ∀ r ∈ A, Even (Q.rootMultiplicity r + if r ∈ S then 1 else 0) := fun r hr ↦ by
    by_cases hodd : Odd (Q.rootMultiplicity r)
    · rw [ite_eq_left (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hodd⟩)]
      exact hodd.add_odd odd_one
    · rw [ite_eq_right (fun hs ↦ hodd (Finset.mem_filter.mp hs).2.2), add_zero]
      exact Nat.not_odd_iff_even.mp hodd
  let Ppos : ℝ[X] := C ε * Q * ∏ r ∈ S, (X - C r)
  have hPpos_eval (x : ℝ) : Ppos.eval x = ε * Q.eval x * ∏ r ∈ S, (x - r) := by
    simp [Ppos, eval_prod]
  have hIoo_nonneg : Set.Ioo a b ⊆ {x : ℝ | 0 ≤ Ppos.eval x} := fun x hx ↦ by
    have hQev : Q.eval x = (∏ r ∈ A, (x - r) ^ Q.rootMultiplicity r) * R.eval x := by
      conv_lhs => rw [hQfac, ← Finset.filter_union_filter_not_eq (· ∈ Set.Ioo a b) Q.roots.toFinset,
        Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _), mul_assoc]
      simp only [A, B, R, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hSev : (∏ r ∈ S, (x - r)) = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    change 0 ≤ Ppos.eval x
    rw [hPpos_eval, hQev, hSev, show ε * ((∏ r ∈ A, (x - r) ^ Q.rootMultiplicity r) * R.eval x) *
        (∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0)) =
        ((∏ r ∈ A, (x - r) ^ Q.rootMultiplicity r) *
          ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0)) * (ε * R.eval x) by ring,
      ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun r _ ↦ (pow_add (x - r) _ _).symm]
    exact mul_nonneg (Finset.prod_nonneg fun r hr ↦ (heven r hr).pow_nonneg (x - r))
      (hε_pos x hx).le
  have hIcc : Set.Icc a b ⊆ {x : ℝ | 0 ≤ Ppos.eval x} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal hIoo_nonneg (isClosed_le continuous_const Ppos.continuous)
  exact ⟨ε, hε_mem, S, hS_roots, fun x hx ↦ hPpos_eval x ▸ hIcc hx⟩

/-- **Real Disjoint-Interval Vanishing Theorem**: if `γ : Fin r → Measure ℝ` are finite Borel
measures supported on pairwise disjoint intervals `Set.Icc (a j) (b j)` (`a j < b j`) with
`Set.Ioo (a j) (b j) ⊆ (γ j).support`, then any `Q : ℝ[X]` of degree `< ∑ j, n j` orthogonal to
`x ^ k` (`k < n j`) with respect to every `γ j` vanishes identically. -/
theorem eq_zero_of_orthog_on_disjoint_Icc {r : ℕ} {a b : Fin r → ℝ}
    (hab : ∀ j : Fin r, a j < b j)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    {γ : Fin r → Measure ℝ} [∀ j : Fin r, IsFiniteMeasure (γ j)]
    (hcompl : ∀ j : Fin r, (γ j) (Set.Icc (a j) (b j))ᶜ = 0)
    (hsupp : ∀ j : Fin r, Set.Ioo (a j) (b j) ⊆ (γ j).support)
    {n : Fin r → ℕ} {Q : ℝ[X]} (hdeg : Q.degree < (∑ j : Fin r, n j : ℕ))
    (horth : ∀ j : Fin r, ∀ k < n j, ∫ x : ℝ, Q.eval x * x ^ k ∂(γ j) = 0) : Q = 0 := by
  classical
  by_contra hQ
  have hex : ∀ j : Fin r, ∃ S : Finset ℝ,
      (∀ s ∈ S, s ∈ Set.Ioo (a j) (b j) ∧ Q.IsRoot s) ∧ n j ≤ S.card := fun j ↦ by
    obtain ⟨ε, hε_mem, S, hS_roots, hS_nonneg⟩ := exists_sign_and_roots_nonneg_on_Icc hQ (hab j)
    refine ⟨S, hS_roots, ?_⟩; by_contra hlt; push Not at hlt
    have hε_ne : ε ≠ 0 := by rcases hε_mem with h1 | h1 <;> rw [h1] <;> norm_num
    let W : ℝ[X] := C ε * ∏ s ∈ S, (X - C s)
    have hprod_monic : (∏ s ∈ S, (X - C s)).Monic :=
      monic_prod_of_monic _ _ fun s _ ↦ monic_X_sub_C s
    have hW_ne : W ≠ 0 := mul_ne_zero (C_ne_zero.mpr hε_ne) hprod_monic.ne_zero
    have hW_deg : W.degree < (n j : WithBot ℕ) := by
      rw [show W = ε • ∏ s ∈ S, (X - C s) from (smul_eq_C_mul ε).symm]
      refine (degree_smul_le _ _).trans_lt ?_
      rw [degree_eq_natDegree hprod_monic.ne_zero,
        natDegree_prod_of_monic _ _ fun s _ ↦ monic_X_sub_C s]
      simpa using hlt
    have hint_zero : ∫ x : ℝ, Q.eval x * W.eval x ∂(γ j) = 0 := by
      have hfun : (fun x : ℝ ↦ Q.eval x * W.eval x) =
          fun x : ℝ ↦ ∑ p : Fin (n j), W.coeff p.1 * (Q.eval x * x ^ p.1) := by
        ext x; conv_lhs => rw [eq_sum_fin_of_degree_lt hW_deg]
        simp [eval_finsetSum, Finset.mul_sum, mul_left_comm (Q.eval x)]
      rw [hfun, integral_finsetSum Finset.univ
        (f := fun (p : Fin (n j)) (x : ℝ) ↦ W.coeff p.1 * (Q.eval x * x ^ p.1))
        fun p _ ↦ MeasureTheory.integrable_of_continuous_of_compl_Icc_eq_zero (γ j) (hcompl j)
          (continuous_const.mul (Q.continuous.mul (continuous_pow p.1)))]
      exact Finset.sum_eq_zero fun p _ ↦ by rw [integral_const_mul, horth j p.1 p.2, mul_zero]
    let f : ℝ → ℝ := fun x ↦ Q.eval x * W.eval x
    have hf_eq (x : ℝ) : f x = ε * Q.eval x * ∏ s ∈ S, (x - s) := by
      simp only [f, W, eval_mul, eval_C, eval_prod, eval_sub, eval_X]; ring
    have hf_cont : Continuous f := Q.continuous.mul W.continuous
    have hf_int : Integrable f (γ j) :=
      MeasureTheory.integrable_of_continuous_of_compl_Icc_eq_zero (γ j) (hcompl j) hf_cont
    have hf_ae : 0 ≤ᵐ[γ j] f :=
      (ae_iff.mpr (hcompl j)).mono fun x hx ↦ by rw [hf_eq x]; exact hS_nonneg x hx
    obtain ⟨c, hcIoo, hcnot⟩ :=
      ((Set.Ioo_infinite (hab j)).sdiff (Q * W).roots.toFinset.finite_toSet).nonempty
    have hfc_pos : 0 < f c := lt_of_le_of_ne
      (by rw [hf_eq c]; exact hS_nonneg c (Set.Ioo_subset_Icc_self hcIoo))
      (fun hfc0 ↦ hcnot (by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (mul_ne_zero hQ hW_ne),
          IsRoot.def, eval_mul]
        exact hfc0.symm))
    have hU_pos : 0 < (γ j) (Set.Ioo (a j) (b j) ∩ {x | 0 < f x}) :=
      (Measure.mem_support_iff_forall c).mp (hsupp j hcIoo) _
        ((isOpen_Ioo.inter (isOpen_lt continuous_const hf_cont)).mem_nhds ⟨hcIoo, hfc_pos⟩)
    exact ((MeasureTheory.integral_pos_iff_support_of_nonneg_ae hf_ae hf_int).mpr
      (hU_pos.trans_le (measure_mono fun x hx ↦ Function.mem_support.mpr hx.2.ne'))).ne' hint_zero
  choose S hS_roots hS_card using hex
  have hS_disj :
      Set.Pairwise (↑(Finset.univ : Finset (Fin r))) (fun i j ↦ Disjoint (S i) (S j)) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ Set.disjoint_left.mp (hdisj hij)
      (Set.Ioo_subset_Icc_self (hS_roots i x hxi).1)
      (Set.Ioo_subset_Icc_self (hS_roots j x hxj).1)
  have hSall_sub : Finset.univ.biUnion S ⊆ Q.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (hS_roots j x hxj).2)
  have hle : ∑ j : Fin r, n j ≤ Q.natDegree :=
    ((Finset.sum_le_sum fun j _ ↦ hS_card j).trans_eq (Finset.card_biUnion hS_disj).symm).trans
      ((Finset.card_le_card hSall_sub).trans
        ((Multiset.toFinset_card_le Q.roots).trans (card_roots' Q)))
  exact absurd ((natDegree_lt_iff_degree_lt hQ).mpr hdeg) (not_lt.mpr hle)

end Polynomial

namespace MeasureTheory

private def mapRealCLM (L : ℂ →L[ℝ] ℝ) (P : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ P.support, Polynomial.monomial i (L (P.coeff i))

private lemma coeff_mapRealCLM (L : ℂ →L[ℝ] ℝ) (P : ℂ[X]) (m : ℕ) :
    (mapRealCLM L P).coeff m = L (P.coeff m) := by
  dsimp [mapRealCLM]; rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun i _ hi ↦ ite_eq_right hi) (fun h ↦ absurd hm h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun (h : i = m) ↦ hm (h ▸ hi),
      Polynomial.notMem_support_iff.mp hm, map_zero]

private lemma eval_mapRealCLM (L : ℂ →L[ℝ] ℝ) (P : ℂ[X]) (x : ℝ) :
    (mapRealCLM L P).eval x = L (P.eval (x : ℂ)) := by
  have hdegL : (mapRealCLM L P).natDegree < P.natDegree + 1 :=
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [coeff_mapRealCLM, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]).trans_lt
      (Nat.lt_succ_self _)
  rw [Polynomial.eval_eq_sum_range' hdegL,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_mapRealCLM, ← Complex.ofReal_pow, mul_comm (P.coeff i), ← Complex.real_smul,
    L.map_smul, smul_eq_mul, mul_comm]

/-- **Angelesco Perfection Theorem**: if `γ : Fin r → Measure ℝ` are finite Borel measures
concentrated on pairwise disjoint compact intervals `Set.Icc (a j) (b j)` (`a j < b j`) with
`Set.Ioo (a j) (b j) ⊆ (γ j).support`, then `fun j ↦ realMomentFunctional (γ j)` is perfect. -/
theorem isMoprlPerfect_realMomentFunctional_of_disjoint_Icc {r : ℕ} {a b : Fin r → ℝ}
    (hab : ∀ j : Fin r, a j < b j)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)))
    {γ : Fin r → Measure ℝ} [∀ j : Fin r, IsFiniteMeasure (γ j)]
    (hcompl : ∀ j : Fin r, (γ j) (Set.Icc (a j) (b j))ᶜ = 0)
    (hsupp : ∀ j : Fin r, Set.Ioo (a j) (b j) ⊆ (γ j).support) :
    Polynomial.IsMoprlPerfect (fun j ↦ realMomentFunctional (γ j)) := by
  intro n; rw [Polynomial.isMoprlNormal_iff_eq_zero_of_degree_lt]; intro P hdeg horth
  have hL0 (L : ℂ →L[ℝ] ℝ) : mapRealCLM L P = 0 := by
    have hdegL : (mapRealCLM L P).degree < (∑ j : Fin r, n j : ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
      rw [coeff_mapRealCLM, Polynomial.coeff_eq_zero_of_degree_lt
        (hdeg.trans_le (WithBot.coe_le_coe.mpr hm)), map_zero]
    refine Polynomial.eq_zero_of_orthog_on_disjoint_Icc hab hdisj hcompl hsupp hdegL fun j k hk ↦ ?_
    have hint : Integrable (fun x : ℝ ↦ (P * Polynomial.X ^ k).eval (x : ℂ)) (γ j) :=
      integrable_of_continuous_of_compl_Icc_eq_zero (γ j) (hcompl j)
        ((P * Polynomial.X ^ k).continuous.comp
          (Complex.continuous_ofReal : Continuous fun x : ℝ ↦ (x : ℂ)))
    have h0 := congrArg L ((realMomentFunctional_eq_integral (γ j) (hcompl j) _).symm.trans
      (horth j k hk))
    rw [map_zero, ← L.integral_comp_comm hint] at h0; rw [← h0]; congr 1; ext x
    change (mapRealCLM L P).eval x * x ^ k = L ((P * Polynomial.X ^ k).eval (x : ℂ))
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.ofReal_pow, mul_comm (P.eval (x : ℂ)), ← Complex.real_smul, L.map_smul,
      smul_eq_mul, eval_mapRealCLM, mul_comm]
  ext m; apply Complex.ext
  · simpa [Complex.reCLM_apply] using
      (coeff_mapRealCLM Complex.reCLM P m).symm.trans (by simp [hL0 Complex.reCLM])
  · simpa [Complex.imCLM_apply] using
      (coeff_mapRealCLM Complex.imCLM P m).symm.trans (by simp [hL0 Complex.imCLM])

/-- Restricting Lebesgue measure `volume` to pairwise disjoint compact intervals
`Set.Icc (a j) (b j)` (`a j < b j`) produces a perfect MOPRL moment system. -/
theorem isMoprlPerfect_volume_restrict_Icc {r : ℕ} {a b : Fin r → ℝ}
    (hab : ∀ j : Fin r, a j < b j)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) :
    Polynomial.IsMoprlPerfect
      (fun j ↦ realMomentFunctional (volume.restrict (Set.Icc (a j) (b j)))) := by
  let γ : Fin r → Measure ℝ := fun j ↦ volume.restrict (Set.Icc (a j) (b j))
  have : ∀ j : Fin r, IsFiniteMeasure (γ j) := fun _ ↦
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  refine isMoprlPerfect_realMomentFunctional_of_disjoint_Icc hab hdisj (γ := γ)
    (fun j ↦ by rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self,
      measure_empty])
    (fun j x hx ↦ (Measure.mem_support_iff_forall x).mpr fun U hU ↦ ?_)
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  exact ((hVo.inter isOpen_Ioo).measure_pos volume ⟨x, hxV, hx⟩).trans_le
    (by dsimp [γ]; rw [Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono (Set.inter_subset_inter hVU Set.Ioo_subset_Icc_self))

/-- Positive benchmark: the `r = 2` restricted Lebesgue moment system on `[-2, -1]` and `[1, 2]` is
`IsMoprlPerfect`. -/
theorem isMoprlPerfect_lebesgue_disjoint_pair :
    Polynomial.IsMoprlPerfect
      ![realMomentFunctional (volume.restrict (Set.Icc (-2 : ℝ) (-1))),
        realMomentFunctional (volume.restrict (Set.Icc (1 : ℝ) 2))] := by
  let a : Fin 2 → ℝ := ![-2, 1]
  let b : Fin 2 → ℝ := ![-1, 2]
  have hab : ∀ j : Fin 2, a j < b j :=
    Fin.forall_fin_two.mpr ⟨by norm_num [a, b], by norm_num [a, b]⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j)) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]; intro x hx1 hx2; dsimp [a, b] at hx1 hx2; linarith [hx1.2, hx2.1]
    · rw [Set.disjoint_left]; intro x hx1 hx2; dsimp [a, b] at hx1 hx2; linarith [hx1.1, hx2.2]
    · exact absurd rfl hij
  have heq : (![realMomentFunctional (volume.restrict (Set.Icc (-2 : ℝ) (-1))),
      realMomentFunctional (volume.restrict (Set.Icc (1 : ℝ) 2))] : Fin 2 → (ℂ[X] →ₗ[ℂ] ℂ)) =
      fun j ↦ realMomentFunctional (volume.restrict (Set.Icc (a j) (b j))) := by
    ext j : 1; fin_cases j <;> rfl
  rw [heq]; exact isMoprlPerfect_volume_restrict_Icc hab hdisj

end MeasureTheory

end
