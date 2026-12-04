module

public import PaperLib.LinearAlgebra.End.Cyclic
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Frobenius Companion Matrices, Invariant Factors, and Rational Canonical Form

Field-independent Frobenius rational canonical form over arbitrary fields `K`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Companion matrices**: `companionMatrix`, cyclic vector `Pi.single 0 1`, characteristic and
   minimal polynomial equality `companionMatrix_charpoly_eq_minpoly`, and `K[X]`-module model
   `companionMatrixAEvalQuotientEquiv`.
2. **Invariant factors and rational canonical form**: `IsInvariantFactorChain`,
   `frobeniusCompanionMatrix`, `exists_isSimilar_frobeniusCompanionMatrix`, uniqueness via
   `matrixInvariantFactors`, similarity classification `frobeniusRationalCanonical_similarity_iff`,
   and generalized eigenspace kernel dimensions `finrank_ker_sub_pow_eq_sum_min_rootMultiplicity`.
-/

public section

open Polynomial
open scoped Matrix

namespace LinearAlgebra.CohnWeyrRegularization

/-! ### 1. Frobenius Companion Matrices and Cyclic Vector Polynomials -/

section CompanionMatrix

/-- The `n × n` Frobenius companion matrix of a polynomial `p ∈ R[X]`: `1` on the subdiagonal
(`i = j + 1`) and `-p.coeff i` in the final column (`j + 1 = n`). -/
def companionMatrix {R : Type*} [Ring R] (n : ℕ) (p : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1

/-- Definitional expansion of `companionMatrix`. -/
theorem companionMatrix_def {R : Type*} [Ring R] (n : ℕ) (p : R[X]) :
    companionMatrix n p = Matrix.of fun i j ↦
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1 := by
  unfold companionMatrix; rfl

/-- Entrywise evaluation of `companionMatrix`. -/
@[simp, grind =]
theorem companionMatrix_apply {R : Type*} [Ring R] (n : ℕ) (p : R[X]) (i j : Fin n) :
    companionMatrix n p i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1 := by
  unfold companionMatrix; rfl

/-- Entries in a non-final column `j.castSucc` of `companionMatrix (d + 1) p`. -/
theorem companionMatrix_castSucc_apply {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    (i : Fin (d + 1)) (j : Fin d) :
    companionMatrix (d + 1) p i j.castSucc = if i = j.succ then 1 else 0 := by
  rw [companionMatrix_apply, Fin.val_castSucc,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.add_lt_add_right j.2 1) h)]
  simp only [Fin.ext_iff, Fin.val_succ]

/-- Entries in the final column `Fin.last d` of `companionMatrix (d + 1) p`. -/
theorem companionMatrix_last_apply {R : Type*} [Ring R] (d : ℕ) (p : R[X]) (i : Fin (d + 1)) :
    companionMatrix (d + 1) p i (Fin.last d) = -p.coeff i.1 := by
  rw [companionMatrix_apply, Fin.val_last,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl (d + 1)))]

/-- `companionMatrix` commutes with applying any ring homomorphism `φ : R →+* S`. -/
theorem companionMatrix_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (n : ℕ) (p : R[X]) :
    (companionMatrix n p).map φ = companionMatrix n (p.map φ) := by
  ext i j; rw [Matrix.map_apply, companionMatrix_apply, companionMatrix_apply]
  split_ifs with hj hi
  · exact map_one φ
  · exact map_zero φ
  · rw [map_neg, Polynomial.coeff_map]

private lemma companionMatrix_mulVec_single_castSucc {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    (j : Fin d) :
    companionMatrix (d + 1) p *ᵥ Pi.single j.castSucc 1 = Pi.single j.succ 1 := by
  ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j.castSucc
      fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    companionMatrix_castSucc_apply, Pi.single_eq_same, mul_one, Pi.single_apply]

private lemma companionMatrix_mulVec_single_last {R : Type*} [Ring R] (d : ℕ) (p : R[X]) :
    companionMatrix (d + 1) p *ᵥ Pi.single (Fin.last d) 1 = fun i ↦ -p.coeff i.1 := by
  ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (Fin.last d)
      fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    companionMatrix_last_apply, Pi.single_eq_same, mul_one]

/-- For `k < d + 1`, the `k`-th power of `companionMatrix (d + 1) p` maps `Pi.single 0 1` to
`Pi.single ⟨k, hk⟩ 1`. -/
theorem companionMatrix_pow_mulVec_single_zero {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    {k : ℕ} (hk : k < d + 1) :
    (companionMatrix (d + 1) p ^ k) *ᵥ Pi.single 0 1 = Pi.single ⟨k, hk⟩ 1 := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ k ih =>
    have hk' : k < d := Nat.lt_of_succ_lt_succ hk
    have hcast : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (d + 1)) = (⟨k, hk'⟩ : Fin d).castSucc := rfl
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk), hcast,
      companionMatrix_mulVec_single_castSucc]; rfl

private lemma coeff_sum_fin_C_mul_X_pow {R : Type*} [CommRing R] {n : ℕ} (r : Fin n → R)
    (i : ℕ) : (∑ j : Fin n, C (r j) * X ^ j.1).coeff i = if h : i < n then r ⟨i, h⟩ else 0 := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · simp only [↓reduceIte]
    · intro k _ hkj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hkj
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma aeval_companionMatrix_sum_fin_mulVec_single_zero {R : Type*} [CommRing R]
    (d : ℕ) (p : R[X]) (c : Fin (d + 1) → R) :
    Polynomial.aeval (companionMatrix (d + 1) p) (∑ k : Fin (d + 1), C (c k) * X ^ k.1) *ᵥ
        Pi.single 0 1 = c := by
  have hmat : Polynomial.aeval (companionMatrix (d + 1) p)
      (∑ k : Fin (d + 1), C (c k) * X ^ k.1) =
      ∑ k : Fin (d + 1), c k • companionMatrix (d + 1) p ^ k.1 := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hmat, Matrix.sum_mulVec]; ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      companionMatrix_pow_mulVec_single_zero d p i.2, Pi.single_eq_same, mul_one]
  · intro k _ hki
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      companionMatrix_pow_mulVec_single_zero d p k.2, Pi.single_eq_of_ne hki.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluating a polynomial `q` of degree `< d + 1` at `companionMatrix (d + 1) p` applied to
`Pi.single 0 1` recovers the coefficient vector `fun i ↦ q.coeff i.1`. -/
theorem aeval_companionMatrix_mulVec_single_zero_of_degree_lt {R : Type*} [CommRing R]
    {d : ℕ} (p : R[X]) {q : R[X]} (hq : q.degree < (d + 1 : ℕ)) :
    Polynomial.aeval (companionMatrix (d + 1) p) q *ᵥ Pi.single 0 1 = fun i ↦ q.coeff i.1 := by
  have hq_eq : q = ∑ k : Fin (d + 1), C (q.coeff k.1) * X ^ k.1 := by
    ext m; rw [coeff_sum_fin_C_mul_X_pow]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hq (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))
  conv_lhs => rw [hq_eq]
  exact aeval_companionMatrix_sum_fin_mulVec_single_zero d p fun k ↦ q.coeff k.1

/-- For a monic polynomial `p` of `natDegree = d + 1`, `p(companionMatrix (d + 1) p) e₀ = 0`. -/
theorem aeval_companionMatrix_self_mulVec_single_zero {R : Type*} [CommRing R]
    {d : ℕ} {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = d + 1) :
    Polynomial.aeval (companionMatrix (d + 1) p) p *ᵥ Pi.single 0 1 = 0 := by
  have hp_eq : p = X ^ (d + 1) + ∑ k : Fin (d + 1), C (p.coeff k.1) * X ^ k.1 := by
    ext m; rw [coeff_add, coeff_X_pow, coeff_sum_fin_C_mul_X_pow]
    rcases lt_trichotomy m (d + 1) with hm | rfl | hm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne), zero_add, dite_eq_left hm]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        dite_eq_right (Nat.lt_irrefl (d + 1)), add_zero, ← hdeg, coeff_natDegree, hp.leadingCoeff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne'), zero_add,
        dite_eq_right (Nat.not_lt.mpr hm.le)]
      exact coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hm)
  have hpow : (companionMatrix (d + 1) p ^ (d + 1)) *ᵥ Pi.single 0 1 = fun i ↦ -p.coeff i.1 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec,
      companionMatrix_pow_mulVec_single_zero d p (Nat.lt_succ_self d)]
    exact companionMatrix_mulVec_single_last d p
  calc Polynomial.aeval (companionMatrix (d + 1) p) p *ᵥ Pi.single 0 1
      = Polynomial.aeval (companionMatrix (d + 1) p)
          (X ^ (d + 1) + ∑ k : Fin (d + 1), C (p.coeff k.1) * X ^ k.1) *ᵥ Pi.single 0 1 := by
          conv_lhs => arg 1; arg 2; rw [hp_eq]
    _ = (companionMatrix (d + 1) p ^ (d + 1)) *ᵥ Pi.single 0 1 +
          Polynomial.aeval (companionMatrix (d + 1) p)
            (∑ k : Fin (d + 1), C (p.coeff k.1) * X ^ k.1) *ᵥ Pi.single 0 1 := by
          rw [map_add, map_pow, aeval_X, Matrix.add_mulVec]
    _ = 0 := by
          rw [hpow, aeval_companionMatrix_sum_fin_mulVec_single_zero]; ext i; simp

private lemma aeval_toLin'_eq_mulVecLin {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (q : R[X]) :
    Polynomial.aeval (Matrix.toLin' M) q = Matrix.toLin' (Polynomial.aeval M q) := by
  change Polynomial.aeval (Matrix.toLinAlgEquiv' M) q = Matrix.toLinAlgEquiv' (Polynomial.aeval M q)
  exact Polynomial.aeval_algHom_apply
    (Matrix.toLinAlgEquiv' (R := R) (n := Fin n)).toAlgHom M q

/-- `Pi.single 0 1` is a cyclic vector for `Matrix.toLin' (companionMatrix (d + 1) p)`. -/
theorem isCyclicVector_toLin'_companionMatrix {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    Module.End.IsCyclicVector (Matrix.toLin' (companionMatrix (d + 1) p)) (Pi.single 0 1) := by
  rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]; intro v _
  have hv_sum : v = ∑ k : Fin (d + 1), v k • Pi.single k 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv_sum]; refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  have hpow : ((Matrix.toLin' (companionMatrix (d + 1) p) ^ k.1) (Pi.single 0 1)) =
      Pi.single k 1 := by
    have hm : Matrix.toLin' (companionMatrix (d + 1) p) ^ k.1 =
        Matrix.toLin' (companionMatrix (d + 1) p ^ k.1) := by
      change (Matrix.toLinAlgEquiv' (companionMatrix (d + 1) p)) ^ k.1 =
        Matrix.toLinAlgEquiv' (companionMatrix (d + 1) p ^ k.1)
      exact (map_pow (Matrix.toLinAlgEquiv' (R := R) (n := Fin (d + 1))) _ k.1).symm
    rw [hm]; exact companionMatrix_pow_mulVec_single_zero d p k.2
  rw [← hpow]; exact Submodule.subset_span ⟨k.1, rfl⟩

/-- `Matrix.toLin' (companionMatrix n p)` is a cyclic endomorphism for every `n : ℕ`. -/
theorem companionMatrix_isCyclicEnd {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) :
    Module.End.IsCyclicEnd (Matrix.toLin' (companionMatrix n p)) := by
  rcases n with _ | d
  · rw [Module.End.isCyclicEnd_iff]; refine ⟨0, ?_⟩
    rw [Module.End.isCyclicVector_iff_span_eq_top]; exact Subsingleton.elim _ ⊤
  · exact (isCyclicVector_toLin'_companionMatrix d p).isCyclicEnd

private lemma companionMatrix_minpoly_succ {K : Type*} [Field K] {d : ℕ} {p : K[X]}
    (hp : p.Monic) (hdeg : p.natDegree = d + 1) :
    minpoly K (companionMatrix (d + 1) p) = p := by
  set C := companionMatrix (d + 1) p
  let u : Module.End K (Fin (d + 1) → K) := Matrix.toLin' C
  let e₀ : Fin (d + 1) → K := Pi.single 0 1
  have hv : Module.End.IsCyclicVector u e₀ := isCyclicVector_toLin'_companionMatrix d p
  have hp_mem : p ∈ u.krylovAnnihilator e₀ := by
    rw [Module.End.mem_krylovAnnihilator_iff, aeval_toLin'_eq_mulVecLin]
    exact aeval_companionMatrix_self_mulVec_single_zero hp hdeg
  have hmin_dvd : minpoly K u ∣ p :=
    Ideal.mem_span_singleton.mp (hv.krylovAnnihilator_eq_span_minpoly ▸ hp_mem)
  have hmin_ne : minpoly K u ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral u)
  have hdeg_ge : d + 1 ≤ (minpoly K u).natDegree := by
    by_contra! hlt
    have hdeg_lt : (minpoly K u).degree < (d + 1 : ℕ) :=
      (degree_eq_natDegree hmin_ne).symm ▸ WithBot.coe_lt_coe.mpr hlt
    have hev : Polynomial.aeval C (minpoly K u) *ᵥ e₀ = 0 := by
      rw [← Matrix.toLin'_apply, ← aeval_toLin'_eq_mulVecLin, minpoly.aeval K u,
        LinearMap.zero_apply]
    rw [aeval_companionMatrix_mulVec_single_zero_of_degree_lt p hdeg_lt] at hev
    apply hmin_ne; ext m; rw [coeff_zero]
    by_cases hm : m < d + 1
    · exact congrFun hev ⟨m, hm⟩
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (Nat.not_lt.mp hm))
  have hdeg_le : p.natDegree ≤ (minpoly K u).natDegree := hdeg.symm ▸ hdeg_ge
  have heq_u : minpoly K u = p := eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral u))
    hp (associated_of_dvd_of_natDegree_le hmin_dvd hp.ne_zero hdeg_le)
  rwa [Matrix.minpoly_toLin'] at heq_u

/-- Minimal polynomial of `companionMatrix n p` when `p.natDegree = n` and `1 ≤ n`. -/
theorem companionMatrix_minpoly_of_eq {K : Type*} [Field K] {n : ℕ} {p : K[X]}
    (hp : p.Monic) (hn : p.natDegree = n) (hpos : 1 ≤ n) :
    minpoly K (companionMatrix n p) = p := by
  cases n with
  | zero => omega
  | succ d => exact companionMatrix_minpoly_succ hp hn

/-- For a monic polynomial `p` of positive degree `1 ≤ p.natDegree`, the minimal polynomial of
`companionMatrix p.natDegree p` equals `p`. -/
theorem companionMatrix_minpoly {K : Type*} [Field K] {p : K[X]}
    (hp : p.Monic) (hpos : 1 ≤ p.natDegree) :
    minpoly K (companionMatrix p.natDegree p) = p :=
  companionMatrix_minpoly_of_eq hp rfl hpos

/-- Characteristic polynomial of `companionMatrix n p` when `p.Monic` and `p.natDegree = n`. -/
theorem companionMatrix_charpoly_of_eq {K : Type*} [Field K] {n : ℕ} {p : K[X]}
    (hp : p.Monic) (hn : p.natDegree = n) :
    (companionMatrix n p).charpoly = p := by
  cases n with
  | zero =>
    rw [eq_one_of_monic_natDegree_zero hp hn]; exact Matrix.charpoly_isEmpty.trans (by simp)
  | succ d =>
    have hmin := companionMatrix_minpoly_succ hp hn
    have hch := (isCyclicVector_toLin'_companionMatrix d p).minpoly_eq_charpoly
    rw [Matrix.minpoly_toLin', Matrix.charpoly_toLin', hmin] at hch
    exact hch.symm

/-- For any monic polynomial `p` over a field `K` (including `p = 1`), the characteristic polynomial
of `companionMatrix p.natDegree p` equals `p`. -/
theorem companionMatrix_charpoly {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) :
    (companionMatrix p.natDegree p).charpoly = p :=
  companionMatrix_charpoly_of_eq hp rfl

/-- Characteristic and minimal polynomials of `companionMatrix n p` agree with `p` when
`p.Monic`, `p.natDegree = n`, and `1 ≤ n`. -/
theorem companionMatrix_charpoly_eq_minpoly_of_eq {K : Type*} [Field K] {n : ℕ} {p : K[X]}
    (hp : p.Monic) (hn : p.natDegree = n) (hpos : 1 ≤ n) :
    (companionMatrix n p).charpoly = minpoly K (companionMatrix n p) ∧
      minpoly K (companionMatrix n p) = p := by
  have hmin := companionMatrix_minpoly_of_eq hp hn hpos
  exact ⟨(companionMatrix_charpoly_of_eq hp hn).trans hmin.symm, hmin⟩

/-- Over a field `K`, for any monic polynomial `p : K[X]` with `1 ≤ p.natDegree`, the
characteristic and minimal polynomials of `companionMatrix p.natDegree p` coincide with `p`. -/
theorem companionMatrix_charpoly_eq_minpoly {K : Type*} [Field K] {p : K[X]}
    (hp : p.Monic) (hpos : 1 ≤ p.natDegree) :
    (companionMatrix p.natDegree p).charpoly = minpoly K (companionMatrix p.natDegree p) ∧
      minpoly K (companionMatrix p.natDegree p) = p :=
  companionMatrix_charpoly_eq_minpoly_of_eq hp rfl hpos

/-- Degree-zero boundary companion identity: for `p = 1` (`natDegree = 0`), both `charpoly` and
`minpoly` of `companionMatrix 0 1` equal `1`. -/
theorem companionMatrix_zero_charpoly_eq_minpoly {K : Type*} [Field K] :
    (companionMatrix 0 (1 : K[X])).charpoly = minpoly K (companionMatrix 0 (1 : K[X])) ∧
      minpoly K (companionMatrix 0 (1 : K[X])) = 1 := by
  have hch : (companionMatrix 0 (1 : K[X])).charpoly = 1 :=
    companionMatrix_charpoly_of_eq (monic_one (R := K)) natDegree_one
  have hmin : minpoly K (companionMatrix 0 (1 : K[X])) = 1 := minpoly.subsingleton K _
  exact ⟨hch.trans hmin.symm, hmin⟩

/-- For a monic polynomial `p : K[X]` of positive degree, `q(companionMatrix p.natDegree p) = 0`
if and only if `p ∣ q`. -/
theorem aeval_companionMatrix_eq_zero_iff_dvd {K : Type*} [Field K] {p : K[X]}
    (hp : p.Monic) (hpos : 1 ≤ p.natDegree) (q : K[X]) :
    Polynomial.aeval (companionMatrix p.natDegree p) q = 0 ↔ p ∣ q := by
  have hmin := companionMatrix_minpoly hp hpos
  refine ⟨fun hq ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hd := minpoly.dvd K (companionMatrix p.natDegree p) hq; rwa [hmin] at hd
  · conv_lhs => arg 2; rw [hr, ← hmin]
    rw [map_mul, minpoly.aeval, zero_mul]

/-- Canonical `K[X]`-linear isomorphism `(K[X] ⧸ Ideal.span {p}) ≃ₗ[K[X]]
Module.AEval' (companionMatrix n p).mulVecLin` when `p.Monic`, `p.natDegree = n`, `1 ≤ n`. -/
noncomputable def companionMatrixAEvalQuotientEquivOfEq {K : Type*} [Field K] {n : ℕ}
    {p : K[X]} (hp : p.Monic) (hn : p.natDegree = n) (hpos : 1 ≤ n) :
    (K[X] ⧸ Ideal.span {p}) ≃ₗ[K[X]] Module.AEval' (companionMatrix n p).mulVecLin := by
  cases n with
  | zero => omega
  | succ d =>
    have hmin : minpoly K (Matrix.toLin' (companionMatrix (d + 1) p)) = p := by
      rw [Matrix.minpoly_toLin']; exact companionMatrix_minpoly_succ hp hn
    have hv := isCyclicVector_toLin'_companionMatrix (R := K) d p
    exact (Submodule.quotEquivOfEq (Ideal.span {p})
        (Ideal.span {minpoly K (Matrix.toLin' (companionMatrix (d + 1) p))})
        (by rw [hmin])).trans hv.aevalQuotientEquiv

/-- Canonical `K[X]`-linear isomorphism between `K[X] ⧸ Ideal.span {p}` and the `K[X]`-module
`Module.AEval' (companionMatrix p.natDegree p).mulVecLin` for monic `p` of positive degree. -/
noncomputable def companionMatrixAEvalQuotientEquiv {K : Type*} [Field K] {p : K[X]}
    (hp : p.Monic) (hpos : 1 ≤ p.natDegree) :
    (K[X] ⧸ Ideal.span {p}) ≃ₗ[K[X]]
      Module.AEval' (companionMatrix p.natDegree p).mulVecLin :=
  companionMatrixAEvalQuotientEquivOfEq hp rfl hpos

end CompanionMatrix

/-! ### 2. Frobenius Invariant-Factor Rational Canonical Form and Uniqueness -/

section InvariantFactorsAndRCF

/-- A list `d : List K[X]` is an invariant-factor chain if every polynomial in `d` is monic of
degree at least `1` and adjacent entries satisfy `dᵢ ∣ dᵢ₊₁`. -/
def IsInvariantFactorChain {K : Type*} [Field K] (d : List K[X]) : Prop :=
  (∀ p ∈ d, p.Monic ∧ 1 ≤ p.natDegree) ∧ d.IsChain (· ∣ ·)

/-- Definitional expansion of `IsInvariantFactorChain`. -/
theorem isInvariantFactorChain_def {K : Type*} [Field K] (d : List K[X]) :
    IsInvariantFactorChain d = ((∀ p ∈ d, p.Monic ∧ 1 ≤ p.natDegree) ∧ d.IsChain (· ∣ ·)) := by
  unfold IsInvariantFactorChain; rfl

/-- Equivalent characterization of `IsInvariantFactorChain`. -/
@[grind =]
theorem isInvariantFactorChain_iff {K : Type*} [Field K] {d : List K[X]} :
    IsInvariantFactorChain d ↔ (∀ p ∈ d, p.Monic ∧ 1 ≤ p.natDegree) ∧ d.IsChain (· ∣ ·) := by
  unfold IsInvariantFactorChain; rfl

/-- The empty list is an invariant-factor chain. -/
@[simp] theorem isInvariantFactorChain_nil {K : Type*} [Field K] :
    IsInvariantFactorChain ([] : List K[X]) := by
  rw [isInvariantFactorChain_iff]; exact ⟨by simp, .nil⟩

/-- A singleton `[p]` is an invariant-factor chain iff `p` is monic and `1 ≤ p.natDegree`. -/
@[simp] theorem isInvariantFactorChain_singleton_iff {K : Type*} [Field K] {p : K[X]} :
    IsInvariantFactorChain [p] ↔ p.Monic ∧ 1 ≤ p.natDegree := by
  rw [isInvariantFactorChain_iff]; simp

/-- Cons-cons characterization of `IsInvariantFactorChain`. -/
theorem isInvariantFactorChain_cons_cons_iff {K : Type*} [Field K] {p q : K[X]}
    {l : List K[X]} :
    IsInvariantFactorChain (p :: q :: l) ↔
      p.Monic ∧ 1 ≤ p.natDegree ∧ p ∣ q ∧ IsInvariantFactorChain (q :: l) := by
  simp only [isInvariantFactorChain_iff, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  tauto

/-- Every polynomial in an invariant-factor chain is monic. -/
theorem IsInvariantFactorChain.monic {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) {p : K[X]} (hp : p ∈ d) : p.Monic :=
  ((isInvariantFactorChain_iff.mp hd).1 p hp).1

/-- Every polynomial in an invariant-factor chain has `natDegree ≥ 1`. -/
theorem IsInvariantFactorChain.one_le_natDegree {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) {p : K[X]} (hp : p ∈ d) : 1 ≤ p.natDegree :=
  ((isInvariantFactorChain_iff.mp hd).1 p hp).2

/-- Divisibility is pairwise along an invariant-factor chain. -/
theorem IsInvariantFactorChain.pairwise_dvd {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) : d.Pairwise (· ∣ ·) := by
  have : IsTrans K[X] (· ∣ ·) := ⟨fun _ _ _ ↦ dvd_trans⟩
  exact List.isChain_iff_pairwise.mp (isInvariantFactorChain_iff.mp hd).2

/-- In an invariant-factor chain `d`, `i ≤ j` implies `d[i] ∣ d[j]`. -/
theorem IsInvariantFactorChain.dvd_of_le {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) {i j : Fin d.length} (hij : i ≤ j) : d[i] ∣ d[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_rfl
  · exact List.pairwise_iff_getElem.mp hd.pairwise_dvd i.1 j.1 i.2 j.2 hlt

/-- Every entry of a nonempty invariant-factor chain divides its last entry. -/
theorem IsInvariantFactorChain.dvd_getLast {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) (hne : d ≠ []) {p : K[X]} (hp : p ∈ d) :
    p ∣ d.getLast hne := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getLast_eq_getElem hne]
  exact hd.dvd_of_le (i := ⟨i, hi⟩)
    (j := ⟨d.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩)
    (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))

/-- The product of an invariant-factor chain is monic. -/
theorem IsInvariantFactorChain.prod_monic {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) : d.prod.Monic := by
  induction d with
  | nil => exact monic_one
  | cons p l ih =>
    rw [List.prod_cons]
    have hl : IsInvariantFactorChain l := isInvariantFactorChain_iff.mpr
      ⟨fun q hq ↦ (isInvariantFactorChain_iff.mp hd).1 q (List.mem_cons_of_mem p hq),
        List.IsChain.tail (isInvariantFactorChain_iff.mp hd).2⟩
    exact (hd.monic List.mem_cons_self).mul (ih hl)

/-- The sum of the degrees in an invariant-factor chain equals the degree of its product. -/
theorem IsInvariantFactorChain.sum_natDegree_eq_natDegree_prod {K : Type*} [Field K]
    {d : List K[X]} (hd : IsInvariantFactorChain d) :
    (d.map Polynomial.natDegree).sum = d.prod.natDegree := by
  induction d with
  | nil => simp
  | cons p l ih =>
    have hl : IsInvariantFactorChain l := isInvariantFactorChain_iff.mpr
      ⟨fun q hq ↦ (isInvariantFactorChain_iff.mp hd).1 q (List.mem_cons_of_mem p hq),
        List.IsChain.tail (isInvariantFactorChain_iff.mp hd).2⟩
    rw [List.map_cons, List.sum_cons, List.prod_cons, ih hl,
      natDegree_mul (hd.monic List.mem_cons_self).ne_zero hl.prod_monic.ne_zero]

/-- Sum of `d[i].natDegree` over `Fin d.length` equals `(d.map Polynomial.natDegree).sum`. -/
theorem sum_fin_natDegree_eq_sum_map {R : Type*} [Semiring R] (d : List R[X]) :
    ∑ i : Fin d.length, d[i].natDegree = (d.map Polynomial.natDegree).sum := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- The Frobenius companion block-diagonal matrix attached to a list of polynomials `d : List R[X]`,
formed from the companion blocks `companionMatrix d[i].natDegree d[i]`. -/
def frobeniusCompanionMatrix {R : Type*} [Ring R] (d : List R[X]) :
    Matrix (Fin (d.map Polynomial.natDegree).sum) (Fin (d.map Polynomial.natDegree).sum) R :=
  Matrix.sigmaBlockDiag (fun i : Fin d.length ↦ d[i].natDegree)
    (sum_fin_natDegree_eq_sum_map d)
    (fun i : Fin d.length ↦ companionMatrix d[i].natDegree d[i])

/-- Definitional expansion of `frobeniusCompanionMatrix`. -/
theorem frobeniusCompanionMatrix_def {R : Type*} [Ring R] (d : List R[X]) :
    frobeniusCompanionMatrix d =
      Matrix.sigmaBlockDiag (fun i : Fin d.length ↦ d[i].natDegree)
        (sum_fin_natDegree_eq_sum_map d)
        (fun i : Fin d.length ↦ companionMatrix d[i].natDegree d[i]) := by
  unfold frobeniusCompanionMatrix; rfl

private lemma sigmaBlockDiag_eq_zero_iff {R : Type*} [Zero R] {p n : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    Matrix.sigmaBlockDiag r hsum B = 0 ↔ ∀ i, B i = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext r₁ r₂
    have h1 := congrFun (congrFun h (Fin.cast hsum (finSigmaFinEquiv ⟨i, r₁⟩)))
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, r₂⟩))
    rw [Matrix.sigmaBlockDiag_apply_same] at h1; exact h1
  · ext a b
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective b
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, j₂⟩)) = 0
    by_cases hi : i₁ = i₂
    · subst hi; rw [Matrix.sigmaBlockDiag_apply_same, h i₁, Matrix.zero_apply]
    · rw [Matrix.sigmaBlockDiag_apply_ne r hsum B hi]

/-- The characteristic polynomial of `frobeniusCompanionMatrix d` equals `d.prod` when every
entry of `d` is monic. -/
theorem frobeniusCompanionMatrix_charpoly {K : Type*} [Field K] {d : List K[X]}
    (hd : ∀ p ∈ d, p.Monic) : (frobeniusCompanionMatrix d).charpoly = d.prod := by
  rw [frobeniusCompanionMatrix_def, Matrix.sigmaBlockDiag_def, Matrix.charpoly_reindex,
    Matrix.charpoly_blockDiagonal']
  have hprod : (∏ i : Fin d.length, (companionMatrix d[i].natDegree d[i]).charpoly) =
      ∏ i : Fin d.length, d[i] :=
    Finset.prod_congr rfl fun i _ ↦ companionMatrix_charpoly (hd d[i] (List.getElem_mem i.2))
  rw [hprod]; simp_rw [Fin.getElem_fin]; exact Fin.prod_univ_getElem d

/-- For a nonempty invariant-factor chain `d`, the minimal polynomial of
`frobeniusCompanionMatrix d` equals its last entry `d.getLast hne`. -/
theorem frobeniusCompanionMatrix_minpoly {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) (hne : d ≠ []) :
    minpoly K (frobeniusCompanionMatrix d) = d.getLast hne := by
  have haev : ∀ q : K[X], Polynomial.aeval (frobeniusCompanionMatrix d) q = 0 ↔
      d.getLast hne ∣ q := fun q ↦ by
    rw [frobeniusCompanionMatrix_def, Matrix.aeval_sigmaBlockDiag, sigmaBlockDiag_eq_zero_iff]
    constructor
    · intro h
      have hidx : d.length - 1 < d.length := Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one
      have heq := (aeval_companionMatrix_eq_zero_iff_dvd (hd.monic (List.getElem_mem hidx))
        (hd.one_le_natDegree (List.getElem_mem hidx)) q).mp (h ⟨d.length - 1, hidx⟩)
      rwa [List.getLast_eq_getElem hne]
    · intro hlast i
      refine (aeval_companionMatrix_eq_zero_iff_dvd
        (hd.monic (List.getElem_mem i.2)) (hd.one_le_natDegree (List.getElem_mem i.2)) q).mpr ?_
      exact (hd.dvd_getLast hne (List.getElem_mem i.2)).trans hlast
  have hmin_dvd : minpoly K (frobeniusCompanionMatrix d) ∣ d.getLast hne :=
    minpoly.dvd K _ ((haev _).mpr dvd_rfl)
  have hdvd_min : d.getLast hne ∣ minpoly K (frobeniusCompanionMatrix d) :=
    (haev _).mp (minpoly.aeval K _)
  exact eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral _))
    (hd.monic (List.getLast_mem hne)) (associated_of_dvd_dvd hmin_dvd hdvd_min)

/-- Unconditionally (including `d = []`), `d.getLastD 1 = minpoly K (frobeniusCompanionMatrix d)`.
-/
theorem frobeniusCompanionMatrix_getLastD_eq_minpoly {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) :
    d.getLastD 1 = minpoly K (frobeniusCompanionMatrix d) := by
  by_cases hne : d = []
  · subst hne; rw [List.getLastD_nil]
    have : Subsingleton (Matrix (Fin (([] : List K[X]).map Polynomial.natDegree).sum)
        (Fin (([] : List K[X]).map Polynomial.natDegree).sum) K) := by
      simp only [List.map_nil, List.sum_nil]; infer_instance
    exact (minpoly.subsingleton K (frobeniusCompanionMatrix ([] : List K[X]))).symm
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact (frobeniusCompanionMatrix_minpoly hd hne).symm

private noncomputable def sigmaBlockDiagFunEquiv {R : Type*} [CommRing R] {p n : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) :
    (Fin n → R) ≃ₗ[R] ∀ i : Fin p, Fin (r i) → R where
  toFun v i j := v (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
  invFun w a := let ij := (finSigmaFinEquiv.trans (finCongr hsum)).symm a; w ij.1 ij.2
  left_inv v := funext fun a ↦ by
    change v ((finSigmaFinEquiv.trans (finCongr hsum))
      ((finSigmaFinEquiv.trans (finCongr hsum)).symm a)) = v a
    rw [Equiv.apply_symm_apply]
  right_inv w := funext fun i ↦ funext fun j ↦ by
    change w ((finSigmaFinEquiv.trans (finCongr hsum)).symm
      ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, j⟩)).1
      ((finSigmaFinEquiv.trans (finCongr hsum)).symm
        ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, j⟩)).2 = w i j
    rw [Equiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma conj_sigmaBlockDiagFunEquiv {R : Type*} [CommRing R] {p n : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) R) :
    (sigmaBlockDiagFunEquiv (R := R) r hsum).conj (Matrix.sigmaBlockDiag r hsum B).mulVecLin =
      LinearMap.piMap fun i ↦ (B i).mulVecLin := by
  let Φ := sigmaBlockDiagFunEquiv (R := R) r hsum
  suffices h : Φ.toLinearMap ∘ₗ (Matrix.sigmaBlockDiag r hsum B).mulVecLin =
      (LinearMap.piMap fun i ↦ (B i).mulVecLin) ∘ₗ Φ.toLinearMap by
    refine LinearMap.ext fun w ↦ ?_
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearEquiv.conj_apply] using LinearMap.congr_fun h (Φ.symm w)
  refine LinearMap.ext fun u ↦ funext fun i ↦ funext fun j ↦ ?_
  dsimp only [Φ, sigmaBlockDiagFunEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_piMap, Pi.map_apply,
    Matrix.mulVecLin_apply]
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    ← (finSigmaFinEquiv.trans (finCongr hsum)).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j' _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)) * _ = _
    rw [Matrix.sigmaBlockDiag_apply_same]; rfl
  · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i', j'⟩)) * _ = 0
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum B hi'.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Canonical `K[X]`-module decomposition of a block-diagonal matrix endomorphism into the product
of the `K[X]`-modules of its diagonal blocks. -/
noncomputable def sigmaBlockDiagAEvalEquiv {K : Type*} [Field K] {p n : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) K) :
    Module.AEval' (Matrix.sigmaBlockDiag r hsum B).mulVecLin ≃ₗ[K[X]]
      ∀ i : Fin p, Module.AEval' (B i).mulVecLin := by
  let Φ := sigmaBlockDiagFunEquiv (R := K) r hsum
  let e := Φ.trans (LinearEquiv.piCongrRight fun i ↦ Module.AEval'.of (B i).mulVecLin)
  refine LinearEquiv.ofAEval (Matrix.sigmaBlockDiag r hsum B).mulVecLin e fun v ↦ ?_
  ext i
  change Module.AEval'.of (B i).mulVecLin (Φ ((Matrix.sigmaBlockDiag r hsum B).mulVecLin v) i) =
    (X : K[X]) • Module.AEval'.of (B i).mulVecLin (Φ v i)
  have hconj := LinearMap.congr_fun (conj_sigmaBlockDiagFunEquiv r hsum B) (Φ v)
  rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply] at hconj
  have hcoord := congrFun hconj i
  rw [LinearMap.coe_piMap, Pi.map_apply] at hcoord
  change Module.AEval'.of (B i).mulVecLin (Φ ((Matrix.sigmaBlockDiag r hsum B).mulVecLin v) i) = _
  rw [hcoord, ← Module.AEval'.X_smul_of]

/-- Canonical `K[X]`-linear isomorphism identifying
`Module.AEval' (frobeniusCompanionMatrix d).mulVecLin` with the finite product of cyclic quotient
modules `∀ i, K[X] ⧸ Ideal.span {d[i]}`. -/
noncomputable def frobeniusCompanionMatrixAEvalEquiv {K : Type*} [Field K]
    {d : List K[X]} (hd : ∀ p ∈ d, p.Monic ∧ 1 ≤ p.natDegree) :
    Module.AEval' (frobeniusCompanionMatrix d).mulVecLin ≃ₗ[K[X]]
      ∀ i : Fin d.length, K[X] ⧸ Ideal.span {d[i]} :=
  (sigmaBlockDiagAEvalEquiv (fun i : Fin d.length ↦ d[i].natDegree)
      (sum_fin_natDegree_eq_sum_map d)
      (fun i : Fin d.length ↦ companionMatrix d[i].natDegree d[i])).trans
    (LinearEquiv.piCongrRight fun i ↦
      (companionMatrixAEvalQuotientEquiv (hd d[i] (List.getElem_mem i.2)).1
        (hd d[i] (List.getElem_mem i.2)).2).symm)

/-- Reindexing a square matrix by `finCongr h` induces a canonical `K[X]`-linear isomorphism on
the associated `Module.AEval'` modules. -/
noncomputable def aevalReindexEquiv {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (h : m = n) :
    Module.AEval' (M.reindex (finCongr h) (finCongr h)).mulVecLin ≃ₗ[K[X]]
      Module.AEval' M.mulVecLin :=
  LinearEquiv.ofAEval _ ((LinearEquiv.funCongrLeft K K (finCongr h)).trans
      (Module.AEval'.of M.mulVecLin)) fun v ↦ by
    have hmv : ∀ a : Fin m, (M.reindex (finCongr h) (finCongr h)).mulVecLin v (finCongr h a) =
        M.mulVecLin (fun j ↦ v (finCongr h j)) a := fun a ↦ by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mulVec,
        dotProduct, ← (finCongr h).sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]; rfl
    change Module.AEval'.of M.mulVecLin
        (fun a ↦ (M.reindex (finCongr h) (finCongr h)).mulVecLin v (finCongr h a)) =
      (X : K[X]) • Module.AEval'.of M.mulVecLin (fun j ↦ v (finCongr h j))
    simp_rw [hmv]; exact (Module.AEval'.X_smul_of M.mulVecLin _).symm

/-- Similarity of matrices induces an isomorphism of their associated `K[X]`-modules. -/
theorem aevalEquiv_of_isSimilar {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (h : A.IsSimilar B) :
    Nonempty (Module.AEval' A.mulVecLin ≃ₗ[K[X]] Module.AEval' B.mulVecLin) := by
  obtain ⟨e, he⟩ := Matrix.IsSimilar.linearEquiv_conj.mp h
  refine ⟨LinearEquiv.ofAEval A.mulVecLin (e.trans (Module.AEval'.of B.mulVecLin)) fun v ↦ ?_⟩
  change Module.AEval'.of B.mulVecLin (e (A.mulVecLin v)) =
    (X : K[X]) • Module.AEval'.of B.mulVecLin (e v)
  have h1 := LinearMap.congr_fun he (e v)
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply] at h1
  rw [h1, Module.AEval'.X_smul_of]

/-- A `K[X]`-linear isomorphism `Module.AEval' A.mulVecLin ≃ₗ[K[X]] Module.AEval' B.mulVecLin`
with matching size `m = n` witnesses matrix similarity `A.IsSimilar (B.reindex ...)`. -/
theorem isSimilar_of_aevalEquiv {K : Type*} [Field K] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin m) (Fin m) K} (hnm : m = n)
    (Φ : Module.AEval' A.mulVecLin ≃ₗ[K[X]] Module.AEval' B.mulVecLin) :
    A.IsSimilar (B.reindex (finCongr hnm) (finCongr hnm)) := by
  let eB : (Fin m → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.funCongrLeft K K (finCongr hnm.symm)
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := (Module.AEval'.of A.mulVecLin).trans
    ((Φ.restrictScalars K).trans ((Module.AEval'.of B.mulVecLin).symm.trans eB))
  refine Matrix.IsSimilar.linearEquiv_conj.mpr ⟨e, LinearMap.ext fun u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective u
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  have hX : Module.AEval'.of A.mulVecLin (A.mulVecLin v) =
      (X : K[X]) • Module.AEval'.of A.mulVecLin v :=
    (Module.AEval'.X_smul_of A.mulVecLin v).symm
  have hΦ : (Module.AEval'.of B.mulVecLin).symm (Φ (Module.AEval'.of A.mulVecLin (A.mulVecLin v))) =
      B.mulVecLin ((Module.AEval'.of B.mulVecLin).symm (Φ (Module.AEval'.of A.mulVecLin v))) := by
    rw [hX, map_smul, Module.AEval'.of_symm_X_smul]
  change eB ((Module.AEval'.of B.mulVecLin).symm
      (Φ (Module.AEval'.of A.mulVecLin (A.mulVecLin v)))) =
    (B.reindex (finCongr hnm) (finCongr hnm)).mulVecLin
      (eB ((Module.AEval'.of B.mulVecLin).symm (Φ (Module.AEval'.of A.mulVecLin v))))
  rw [hΦ]; ext i
  change (B *ᵥ ((Module.AEval'.of B.mulVecLin).symm (Φ (Module.AEval'.of A.mulVecLin v))))
      (finCongr hnm.symm i) =
    (B.reindex (finCongr hnm) (finCongr hnm) *ᵥ fun j ↦
      ((Module.AEval'.of B.mulVecLin).symm (Φ (Module.AEval'.of A.mulVecLin v)))
        (finCongr hnm.symm j)) i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← (finCongr hnm.symm).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]; rfl

/-- Two `n × n` matrices over a field `K` are similar if and only if their associated
`K[X]`-modules `Module.AEval' A.mulVecLin` and `Module.AEval' B.mulVecLin` are isomorphic. -/
theorem isSimilar_iff_nonempty_aevalEquiv {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    A.IsSimilar B ↔ Nonempty (Module.AEval' A.mulVecLin ≃ₗ[K[X]] Module.AEval' B.mulVecLin) :=
  ⟨aevalEquiv_of_isSimilar, fun ⟨Φ⟩ ↦ by simpa using isSimilar_of_aevalEquiv rfl Φ⟩

private lemma isCoprime_span_singleton {S : Type*} [CommRing S] {a b : S} (h : IsCoprime a b) :
    IsCoprime (Ideal.span ({a} : Set S)) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, mul_comm u a⟩,
     v * b, Ideal.mem_span_singleton.mpr ⟨v, mul_comm v b⟩, huv⟩

private lemma prod_dvd_iff_forall_dvd {S ι : Type*} [CommRing S] (s : Finset ι) (P : ι → S)
    (h : Set.Pairwise (s : Set ι) (Function.onFun IsCoprime P)) (x : S) :
    (∏ i ∈ s, P i) ∣ x ↔ ∀ i ∈ s, P i ∣ x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hcop : IsCoprime (P a) (∏ i ∈ t, P i) := IsCoprime.prod_right fun i hi ↦
      h (Finset.mem_cons_self a t) (Finset.mem_cons_of_mem hi) (fun hai ↦ hat (hai ▸ hi))
    rw [Finset.prod_cons]
    simp only [Finset.mem_cons, forall_eq_or_imp, ← ih (h.mono (Finset.subset_cons hat))]
    exact ⟨fun hab ↦ ⟨(dvd_mul_right _ _).trans hab, (dvd_mul_left _ _).trans hab⟩,
      fun ⟨ha, ht⟩ ↦ hcop.mul_dvd ha ht⟩

private noncomputable def quotientSpanProdEquivPi {R ι : Type*} [CommRing R] [Fintype ι]
    {P : ι → R} (h : Pairwise (Function.onFun IsCoprime P)) :
    (R ⧸ Ideal.span {∏ i, P i}) ≃ₗ[R] ∀ i : ι, R ⧸ Ideal.span {P i} :=
  have hEq : Ideal.span ({∏ i, P i} : Set R) = ⨅ i, Ideal.span {P i} := by
    ext x; simp only [Ideal.mem_iInf, Ideal.mem_span_singleton]
    simpa using prod_dvd_iff_forall_dvd Finset.univ P (fun _ _ _ _ hij ↦ h hij) x
  have hId : Pairwise (Function.onFun IsCoprime fun i ↦ Ideal.span ({P i} : Set R)) :=
    fun _ _ hij ↦ isCoprime_span_singleton (h hij)
  let eRing := (Ideal.quotEquivOfEq hEq).trans (Ideal.quotientInfRingEquivPiQuotient _ hId)
  { eRing with map_smul' := fun _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl }

private noncomputable def piDropSubsingletonEquiv {R α : Type*} [Semiring R] (p : α → Prop)
    [DecidablePred p] {M : α → Type*} [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
    (h0 : ∀ a, ¬ p a → Subsingleton (M a)) :
    (∀ a : α, M a) ≃ₗ[R] ∀ a : {a // p a}, M a.1 where
  toFun f a := f a.1
  invFun g a := if ha : p a then g ⟨a, ha⟩ else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun a ↦ if ha : p a then dite_eq_left ha else
    (dite_eq_right ha).trans ((h0 a ha).elim 0 (f a))
  right_inv _ := funext fun ⟨_, ha⟩ ↦ dite_eq_left ha

/-- Transport a dependent product of cyclic quotient modules along an equivalence `α ≃ β`. -/
noncomputable def quotSpanPiCongr {R α β : Type*} [CommRing R] (e : α ≃ β)
    {f : α → R} {g : β → R} (hfg : ∀ a, f a = g (e a)) :
    (∀ a : α, R ⧸ Ideal.span {f a}) ≃ₗ[R] ∀ b : β, R ⧸ Ideal.span {g b} :=
  (LinearEquiv.piCongrRight fun a ↦ Submodule.quotEquivOfEq _ _ (by rw [hfg a])).trans
    (LinearEquiv.piCongrLeft R (fun b ↦ R ⧸ Ideal.span {g b}) e)

private lemma exists_invariantFactorChain_aevalEquiv {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (φ : Module.End K V) :
    ∃ d : List K[X], IsInvariantFactorChain d ∧
      Nonempty (Module.AEval' φ ≃ₗ[K[X]] ∀ i : Fin d.length, K[X] ⧸ Ideal.span {d[i]}) := by
  classical
  have htor : Module.IsTorsion K[X] (Module.AEval' φ) := fun m ↦ by
    refine ⟨⟨LinearMap.charpoly φ, (LinearMap.charpoly_monic φ).mem_nonZeroDivisors⟩, ?_⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of φ).surjective m
    change (LinearMap.charpoly φ : K[X]) • Module.AEval'.of φ v = 0
    rw [← Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly φ, zero_smul, map_zero]
  obtain ⟨ι, fι, p₀, hp₀, e₀, ⟨iso⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := K[X]) (M := Module.AEval' φ) htor
  let _ : Fintype ι := fι
  let dsEqv := DirectSum.linearEquivFunOnFintype K[X] ι (fun i ↦ K[X] ⧸ (K[X] ∙ p₀ i ^ e₀ i))
  have hspan₀ : ∀ i : ι, (K[X] ∙ p₀ i ^ e₀ i) = Ideal.span ({p₀ i ^ e₀ i} : Set K[X]) :=
    fun _ ↦ rfl
  let e_ds := iso.trans (dsEqv.trans (LinearEquiv.piCongrRight fun i ↦
    Submodule.quotEquivOfEq _ _ (hspan₀ i)))
  let J := {i : ι // 1 ≤ e₀ i}; let s : ℕ := Fintype.card J; let es : J ≃ Fin s :=
    Fintype.equivFin J
  have hsub_zero : ∀ i : ι, ¬ (1 ≤ e₀ i) → Subsingleton (K[X] ⧸ Ideal.span {p₀ i ^ e₀ i}) :=
    fun i hi ↦ by
      have htop : Ideal.span ({p₀ i ^ e₀ i} : Set K[X]) = ⊤ := by
        rw [Nat.eq_zero_of_not_pos hi, pow_zero, Ideal.span_singleton_one]
      exact ⟨fun x y ↦ by
        obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm⟩
  let P : Fin s → K[X] := fun j ↦ normalize (p₀ (es.symm j).1)
  let e : Fin s → ℕ := fun j ↦ e₀ (es.symm j).1
  have hP_monic : ∀ j : Fin s, (P j).Monic :=
    fun j ↦ Polynomial.monic_normalize (hp₀ (es.symm j).1).ne_zero
  have hP_irr : ∀ j : Fin s, Irreducible (P j) :=
    fun j ↦ (associated_normalize (p₀ (es.symm j).1)).irreducible_iff.mp (hp₀ (es.symm j).1)
  have he_pos : ∀ j : Fin s, 1 ≤ e j := fun j ↦ (es.symm j).2
  have hquot_norm : ∀ j : J, Ideal.span ({p₀ j.1 ^ e₀ j.1} : Set K[X]) =
      Ideal.span ({P (es j) ^ e (es j)} : Set K[X]) := fun j ↦ by
    obtain ⟨u, hu⟩ := associated_normalize (p₀ j.1)
    have h1 : (es.symm (es j)).1 = j.1 := congrArg Subtype.val (es.symm_apply_apply j)
    refine Ideal.span_singleton_eq_span_singleton.mpr ⟨u ^ e₀ j.1, ?_⟩
    change p₀ j.1 ^ e₀ j.1 * (u ^ e₀ j.1 : K[X]) =
      normalize (p₀ (es.symm (es j)).1) ^ e₀ (es.symm (es j)).1
    rw [h1, ← mul_pow, hu]
  let e_filt : (∀ i : ι, K[X] ⧸ Ideal.span {p₀ i ^ e₀ i}) ≃ₗ[K[X]]
      ∀ j : Fin s, K[X] ⧸ Ideal.span {P j ^ e j} :=
    (piDropSubsingletonEquiv (fun i ↦ 1 ≤ e₀ i) hsub_zero).trans
      ((LinearEquiv.piCongrRight fun j ↦ Submodule.quotEquivOfEq _ _ (hquot_norm j)).trans
        (LinearEquiv.piCongrLeft K[X] (fun k : Fin s ↦ K[X] ⧸ Ideal.span {P k ^ e k}) es))
  let e_prim : Module.AEval' φ ≃ₗ[K[X]] ∀ j : Fin s, K[X] ⧸ Ideal.span {P j ^ e j} :=
    e_ds.trans e_filt
  let S : Finset K[X] := Finset.univ.image P
  let fib (Q : S) : Type _ := {j : Fin s // P j = Q.1}
  let k (Q : S) : ℕ := Fintype.card (fib Q)
  let e0 (Q : S) : Fin (k Q) ≃ fib Q := (Fintype.equivFin (fib Q)).symm
  let σ (Q : S) : Fin (k Q) ≃ fib Q :=
    (Tuple.sort fun a : Fin (k Q) ↦ e (e0 Q a).1).trans (e0 Q)
  have hmono : ∀ (Q : S) ⦃a b : Fin (k Q)⦄, a ≤ b → e (σ Q a).1 ≤ e (σ Q b).1 :=
    fun Q ↦ Tuple.monotone_sort (fun a : Fin (k Q) ↦ e (e0 Q a).1)
  let r : ℕ := Finset.univ.sup k
  have hk_le : ∀ Q : S, k Q ≤ r := fun Q ↦ Finset.le_sup (Finset.mem_univ Q)
  let E (i : Fin r) (Q : S) : ℕ :=
    if hi : r - k Q ≤ i.1 then e (σ Q ⟨i.1 - (r - k Q), by have := i.2; omega⟩).1 else 0
  have hS_monic : ∀ Q : S, Q.1.Monic :=
    fun Q ↦ by obtain ⟨j, -, hj⟩ := Finset.mem_image.mp Q.2; exact hj ▸ hP_monic j
  have hS_irr : ∀ Q : S, Irreducible Q.1 :=
    fun Q ↦ by obtain ⟨j, -, hj⟩ := Finset.mem_image.mp Q.2; exact hj ▸ hP_irr j
  let F (i : Fin r) : K[X] := ∏ Q : S, Q.1 ^ E i Q
  have hF_monic : ∀ i : Fin r, (F i).Monic :=
    fun i ↦ monic_prod_of_monic _ _ fun Q _ ↦ (hS_monic Q).pow (E i Q)
  have hF_pos : ∀ i : Fin r, 1 ≤ (F i).natDegree := fun i ↦ by
    have hr_pos : 0 < r := Nat.zero_lt_of_lt i.2
    have hne : (Finset.univ : Finset S).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : r = 0 := by simp [r, hempty]
      omega
    obtain ⟨Q₀, -, hQ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne k
    have hE₀ : 0 < E i Q₀ := by
      dsimp only [E]; rw [dite_eq_left (by omega : r - k Q₀ ≤ i.1)]; exact he_pos _
    have hle := natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ Q₀))
      (hF_monic i).ne_zero
    rw [natDegree_pow] at hle; exact (Nat.mul_pos hE₀ (hS_irr Q₀).natDegree_pos).trans_le hle
  have hE_le : ∀ {i i' : Fin r}, i ≤ i' → ∀ Q : S, E i Q ≤ E i' Q := fun {i i'} hii' Q ↦ by
    dsimp only [E]; by_cases hi : r - k Q ≤ i.1
    · rw [dite_eq_left hi, dite_eq_left (le_trans hi hii')]
      exact hmono Q (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hii' _))
    · rw [dite_eq_right hi]; exact Nat.zero_le _
  let d : List K[X] := List.ofFn F
  have hd_chain : IsInvariantFactorChain d := by
    rw [isInvariantFactorChain_iff]; refine ⟨fun p hp ↦ ?_,
      List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact ⟨hF_monic i, hF_pos i⟩
    · simp only [d, List.getElem_ofFn]; exact Finset.prod_dvd_prod_of_dvd _ _ fun Q _ ↦
        pow_dvd_pow Q.1 (hE_le (Fin.mk_le_mk.mpr (Nat.le_succ i)) Q)
  have hcop : ∀ i : Fin r, Pairwise (Function.onFun IsCoprime fun Q : S ↦ Q.1 ^ E i Q) :=
    fun i Q₁ Q₂ hne ↦ by
      have hndvd : ¬ Q₁.1 ∣ Q₂.1 := fun hdvd ↦ Subtype.coe_ne_coe.mpr hne <|
        eq_of_monic_of_associated (hS_monic Q₁) (hS_monic Q₂)
          (associated_of_dvd_dvd hdvd ((hS_irr Q₁).dvd_symm (hS_irr Q₂) hdvd))
      exact (((hS_irr Q₁).coprime_iff_not_dvd).mpr hndvd).pow_left.pow_right
  let piProdCurry : (∀ a : Fin r, ∀ b : S, K[X] ⧸ Ideal.span {b.1 ^ E a b}) ≃ₗ[K[X]]
      ∀ p : Fin r × S, K[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2} :=
    { toFun := fun f p ↦ f p.1 p.2, invFun := fun g a b ↦ g (a, b)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eCRT : (∀ i : Fin r, K[X] ⧸ Ideal.span {F i}) ≃ₗ[K[X]]
      ∀ p : Fin r × S, K[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2} :=
    (LinearEquiv.piCongrRight fun i ↦ quotientSpanProdEquivPi (hcop i)).trans piProdCurry
  let Active := {p : Fin r × S // r - k p.2 ≤ p.1.1}
  have hsub0 : ∀ p : Fin r × S, ¬ (r - k p.2 ≤ p.1.1) →
      Subsingleton (K[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2}) := fun p hp ↦ by
    have htop : Ideal.span ({p.2.1 ^ E p.1 p.2} : Set K[X]) = ⊤ := by
      dsimp only [E]; rw [dite_eq_right hp, pow_zero, Ideal.span_singleton_one]
    exact ⟨fun x y ↦ by
      obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm⟩
  let τ : Active ≃ Fin s :=
    { toFun := fun ⟨p, _⟩ ↦ (σ p.2 ⟨p.1.1 - (r - k p.2), by omega⟩).1
      invFun := fun j ↦
        let Q : S := ⟨P j, Finset.mem_image_of_mem P (Finset.mem_univ j)⟩
        have hQ : k Q ≤ r := hk_le Q
        have hlt : ((σ Q).symm ⟨j, rfl⟩).1 < k Q := ((σ Q).symm ⟨j, rfl⟩).2
        ⟨(⟨(r - k Q) + ((σ Q).symm ⟨j, rfl⟩).1, by omega⟩, Q), Nat.le_add_right _ _⟩
      left_inv := fun ⟨⟨i, Q⟩, hp⟩ ↦ by
        dsimp only at hp
        have hjQ : (⟨P (σ Q ⟨i.1 - (r - k Q), by omega⟩).1,
            Finset.mem_image_of_mem P (Finset.mem_univ _)⟩ : S) = Q :=
          Subtype.ext (σ Q ⟨i.1 - (r - k Q), by omega⟩).2
        refine Subtype.ext (Prod.ext (Fin.ext ?_) hjQ)
        have hstep : ∀ (Q' : S) (_ : Q' = Q)
            (hj : P (σ Q ⟨i.1 - (r - k Q), by omega⟩).1 = Q'.1),
            (r - k Q') + ((σ Q').symm ⟨(σ Q ⟨i.1 - (r - k Q), by omega⟩).1, hj⟩).1 = i.1 := by
          intro Q' hQQ' hj; subst Q'
          change (r - k Q) + ((σ Q).symm (σ Q ⟨i.1 - (r - k Q), _⟩)).1 = i.1
          rw [(σ Q).symm_apply_apply, Nat.add_sub_of_le hp]
        exact hstep _ hjQ rfl
      right_inv := fun j ↦ by
        let Q : S := ⟨P j, Finset.mem_image_of_mem P (Finset.mem_univ j)⟩
        let a : Fin (k Q) := (σ Q).symm ⟨j, rfl⟩
        change (σ Q ⟨(r - k Q) + a.1 - (r - k Q), _⟩).1 = j
        have ha : (⟨(r - k Q) + a.1 - (r - k Q), by have := hk_le Q; omega⟩ : Fin (k Q)) = a :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [ha]; exact congrArg Subtype.val ((σ Q).apply_symm_apply ⟨j, rfl⟩) }
  have hτ_eq : ∀ u : Active, u.1.2.1 ^ E u.1.1 u.1.2 = P (τ u) ^ e (τ u) := fun ⟨p, hp⟩ ↦
    congrArg₂ (· ^ ·) (σ p.2 ⟨p.1.1 - (r - k p.2), by omega⟩).2.symm (dite_eq_left hp)
  let ePack := (piDropSubsingletonEquiv (fun p : Fin r × S ↦ r - k p.2 ≤ p.1.1) hsub0).trans
    (quotSpanPiCongr τ (g := fun j ↦ P j ^ e j) hτ_eq)
  let eFinList := quotSpanPiCongr (R := K[X])
    (finCongr List.length_ofFn : Fin d.length ≃ Fin r) (f := fun i : Fin d.length ↦ d[i])
    (g := F) (fun i ↦ by simp only [d, Fin.getElem_fin, List.getElem_ofFn]; rfl)
  exact ⟨d, hd_chain, ⟨e_prim.trans (ePack.symm.trans (eCRT.symm.trans eFinList.symm))⟩⟩

/-- **Existence of Frobenius Rational Canonical Form**: every `n × n` matrix `A` over an
arbitrary field `K` is similar to `(frobeniusCompanionMatrix d).reindex (finCongr hsum)
(finCongr hsum)` for an invariant-factor chain `d : List K[X]` whose degrees sum to `n`. -/
theorem exists_isSimilar_frobeniusCompanionMatrix {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (d : List K[X]) (hsum : (d.map Polynomial.natDegree).sum = n),
      IsInvariantFactorChain d ∧
      A.IsSimilar ((frobeniusCompanionMatrix d).reindex (finCongr hsum) (finCongr hsum)) := by
  obtain ⟨d, hd, ⟨Φ⟩⟩ := exists_invariantFactorChain_aevalEquiv A.mulVecLin
  have hdim : (d.map Polynomial.natDegree).sum = n := by
    have : ∀ i : Fin d.length, FiniteDimensional K (K[X] ⧸ Ideal.span {d[i]}) := fun i ↦
      ((isInvariantFactorChain_iff.mp hd).1 d[i] (List.getElem_mem i.2)).1.finite_quotient
    have hfin := (Φ.restrictScalars K).finrank_eq
    rw [(Module.AEval'.of A.mulVecLin).symm.finrank_eq, Module.finrank_fin_fun,
      Module.finrank_pi_fintype] at hfin
    simp_rw [finrank_quotient_span_eq_natDegree] at hfin; rw [← sum_fin_natDegree_eq_sum_map,
      ← hfin]
  have hEqv := Φ.trans
    (frobeniusCompanionMatrixAEvalEquiv (isInvariantFactorChain_iff.mp hd).1).symm
  exact ⟨d, hdim, hd, isSimilar_of_aevalEquiv hdim hEqv⟩

private lemma normalizedFactors_pow_monic_irr {K : Type*} [Field K] [DecidableEq K]
    {p : K[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p) (t : ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (p ^ t) = Multiset.replicate t p := by
  have hnorm : normalize p = p := eq_of_monic_of_associated
    (Polynomial.monic_normalize hp_mon.ne_zero) hp_mon (associated_normalize p).symm
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hp_irr, hnorm, Multiset.nsmul_singleton]

private lemma exists_pow_normalizedFactors_coprime {K : Type*} [Field K] [DecidableEq K]
    {p q : K[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p) (hq_mon : q.Monic) :
    ∃ u : K[X], q = p ^ ((UniqueFactorizationMonoid.normalizedFactors q).count p) * u ∧
      u ≠ 0 ∧ ¬ p ∣ u := by
  let v := (UniqueFactorizationMonoid.normalizedFactors q).count p
  have hp_ne : p ≠ 0 := hp_mon.ne_zero; have hq_ne : q ≠ 0 := hq_mon.ne_zero
  have hv_dvd : p ^ v ∣ q := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero v hp_ne) hq_ne, normalizedFactors_pow_monic_irr hp_mon hp_irr v]
    refine Multiset.le_iff_count.mpr fun a ↦ ?_
    by_cases ha : a = p
    · subst ha; simp [v]
    · simp [Multiset.count_replicate, Ne.symm ha]
  obtain ⟨u, hu⟩ := hv_dvd
  have hu_ne : u ≠ 0 := fun h0 ↦ hq_ne (by rw [hu, h0, mul_zero])
  have hu_ndvd : ¬ p ∣ u := by
    rintro ⟨w, hw⟩; have hv1 : p ^ (v + 1) ∣ q := ⟨w, by rw [hu, hw, pow_succ']; ring⟩
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero (v + 1) hp_ne) hq_ne, normalizedFactors_pow_monic_irr hp_mon hp_irr (v + 1)]
      at hv1
    have hle := Multiset.count_le_of_le p hv1; rw [Multiset.count_replicate_self] at hle; omega
  exact ⟨u, hu, hu_ne, hu_ndvd⟩

private noncomputable def quotientPowKerMap {K : Type*} [Field K]
    (p q u : K[X]) (k v : ℕ) (hq : q = p ^ v * u) :
    (K[X] ⧸ Ideal.span {p ^ min k v}) →ₗ[K]
      LinearMap.ker (Algebra.lsmul K K (K[X] ⧸ Ideal.span {q}) (p ^ k)) :=
  let g : K[X] →ₗ[K[X]] (K[X] ⧸ Ideal.span {q}) :=
    (Ideal.span {q}).mkQ ∘ₗ Algebra.lsmul K[X] K[X] K[X] (p ^ (v - min k v) * u)
  let φ : (K[X] ⧸ Ideal.span {p ^ min k v}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q}) :=
    (Ideal.span {p ^ min k v}).liftQ g (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      change Submodule.Quotient.mk (p ^ (v - min k v) * u * p ^ min k v) =
        (0 : K[X] ⧸ Ideal.span {q})
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, hq]
      exact ⟨1, by calc p ^ (v - min k v) * u * p ^ min k v
          = (p ^ (v - min k v) * p ^ min k v) * u * 1 := by ring
        _ = p ^ v * u * 1 := by rw [← pow_add, Nat.sub_add_cancel (Nat.min_le_right k v)]⟩)
  (φ.restrictScalars K).codRestrict _ fun x ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, Algebra.lsmul_apply]
    change p ^ k • Submodule.Quotient.mk (p ^ (v - min k v) * u * z) = (0 : K[X] ⧸ Ideal.span {q})
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, hq]
    obtain ⟨r, hr⟩ := pow_dvd_pow p (show v ≤ k + (v - min k v) by omega)
    exact ⟨r * z, by calc p ^ k * (p ^ (v - min k v) * u * z)
        = p ^ (k + (v - min k v)) * u * z := by rw [pow_add]; ring
      _ = p ^ v * u * (r * z) := by rw [hr]; ring⟩

private lemma bijective_quotientPowKerMap {K : Type*} [Field K]
    {p q u : K[X]} (hp_ne : p ≠ 0) (hp_irr : Irreducible p) (hu_ne : u ≠ 0)
    (hu_ndvd : ¬ p ∣ u) (k v : ℕ) (hq : q = p ^ v * u) :
    Function.Bijective (quotientPowKerMap p q u k v hq) := by
  let m := min k v; have hcop : IsCoprime (p ^ k) u :=
    (hp_irr.coprime_iff_not_dvd.mpr hu_ndvd).pow_left
  refine ⟨fun x y hxy ↦ ?_, fun ⟨ybar, hy⟩ ↦ ?_⟩
  · obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have heq := congrArg Subtype.val hxy
    change Submodule.Quotient.mk (p ^ (v - m) * u * z₁) =
      (Submodule.Quotient.mk (p ^ (v - m) * u * z₂) : K[X] ⧸ Ideal.span {q}) at heq
    rw [Submodule.Quotient.eq, Ideal.mem_span_singleton, hq, ← mul_sub] at heq
    have hq' : p ^ v * u = (p ^ (v - m) * u) * p ^ m := by
      calc p ^ v * u = (p ^ (v - m) * p ^ m) * u := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.min_le_right k v)]
        _ = (p ^ (v - m) * u) * p ^ m := by ring
    rw [hq'] at heq
    rw [Submodule.Quotient.eq, Ideal.mem_span_singleton]
    exact (mul_dvd_mul_iff_left (mul_ne_zero (pow_ne_zero _ hp_ne) hu_ne)).mp heq
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
    rw [LinearMap.mem_ker, Algebra.lsmul_apply] at hy
    change p ^ k • (Submodule.Quotient.mk y : K[X] ⧸ Ideal.span {q}) = 0 at hy
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, hq] at hy
    obtain ⟨y', rfl⟩ := hcop.symm.dvd_of_dvd_mul_left ((dvd_mul_left u (p ^ v)).trans hy)
    have hpv_dvd : p ^ v ∣ p ^ k * y' := (mul_dvd_mul_iff_left hu_ne).mp <| by
      calc u * p ^ v = p ^ v * u := mul_comm _ _
        _ ∣ p ^ k * (u * y') := hy
        _ = u * (p ^ k * y') := by ring
    have hsplit_v : p ^ v = p ^ m * p ^ (v - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.min_le_right k v)]
    have hsplit_k : p ^ k = p ^ m * p ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.min_le_left k v)]
    rw [hsplit_v, hsplit_k, mul_assoc] at hpv_dvd
    have hvm : p ^ (v - m) ∣ p ^ (k - m) * y' :=
      (mul_dvd_mul_iff_left (pow_ne_zero m hp_ne)).mp hpv_dvd
    have hpvm_dvd : p ^ (v - m) ∣ y' := by
      rcases le_total k v with hkv | hvk
      · rwa [show k - m = 0 by omega, pow_zero, one_mul] at hvm
      · rw [show v - m = 0 by omega, pow_zero]; exact one_dvd y'
    obtain ⟨z, rfl⟩ := hpvm_dvd; refine ⟨Submodule.Quotient.mk z, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (p ^ (v - m) * u * z) =
      (Submodule.Quotient.mk (u * (p ^ (v - m) * z)) : K[X] ⧸ Ideal.span {q})
    congr 1; ring

private lemma finrank_ker_lsmul_pow_quotientSpan {K : Type*} [Field K] [DecidableEq K]
    {p q : K[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p) (hq_mon : q.Monic) (k : ℕ) :
    Module.finrank K
        (LinearMap.ker (Algebra.lsmul K K (K[X] ⧸ Ideal.span {q}) (p ^ k))) =
      min k ((UniqueFactorizationMonoid.normalizedFactors q).count p) * p.natDegree := by
  obtain ⟨u, hq, hu_ne, hu_ndvd⟩ := exists_pow_normalizedFactors_coprime hp_mon hp_irr hq_mon
  have heq := (LinearEquiv.ofBijective (quotientPowKerMap p q u k _ hq)
    (bijective_quotientPowKerMap hp_mon.ne_zero hp_irr hu_ne hu_ndvd k _ hq)).symm.finrank_eq
  rwa [finrank_quotient_span_eq_natDegree, hp_mon.natDegree_pow] at heq

private noncomputable def kerLsmulPiEquiv {K : Type*} [Field K] {r : ℕ}
    (M : Fin r → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, Module K[X] (M i)] [∀ i, IsScalarTower K K[X] (M i)] (f : K[X]) :
    LinearMap.ker (Algebra.lsmul K K (∀ i, M i) f) ≃ₗ[K]
      ∀ i : Fin r, LinearMap.ker (Algebra.lsmul K K (M i) f) where
  toFun x i := ⟨x.1 i, by
    have hx := LinearMap.mem_ker.mp x.2; rw [Algebra.lsmul_apply] at hx
    rw [LinearMap.mem_ker, Algebra.lsmul_apply]; exact congrFun hx i⟩
  invFun y := ⟨fun i ↦ (y i).1, by
    rw [LinearMap.mem_ker, Algebra.lsmul_apply]; ext i; exact LinearMap.mem_ker.mp (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sum_min_succ_sub_sum_min {r : ℕ} (f : Fin r → ℕ) (k : ℕ) :
    ∑ i : Fin r, min (k + 1) (f i) =
      ∑ i : Fin r, min k (f i) + (Finset.univ.filter fun i : Fin r ↦ k < f i).card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> omega

private lemma eq_of_monotone_card_filter_gt {r : ℕ} (f g : Fin r → ℕ)
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ k : ℕ,
      (Finset.univ.filter fun i : Fin r ↦ k < f i).card =
        (Finset.univ.filter fun j : Fin r ↦ k < g j).card) : f = g := by
  have hle : ∀ (a b : Fin r → ℕ), Monotone a → Monotone b →
      (∀ k : ℕ, (Finset.univ.filter fun i : Fin r ↦ k < a i).card =
        (Finset.univ.filter fun j : Fin r ↦ k < b j).card) →
      ∀ i : Fin r, a i ≤ b i := by
    intro a b ha hb hfg i; by_contra! hlt
    have hsub_a : Finset.univ.filter (fun x : Fin r ↦ i ≤ x) ⊆
        Finset.univ.filter (fun x : Fin r ↦ b i < a x) := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ x, lt_of_lt_of_le hlt (ha hx.2)⟩
    have hsub_b : Finset.univ.filter (fun x : Fin r ↦ b i < b x) ⊆
        Finset.univ.filter (fun x : Fin r ↦ i < x) := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢; refine ⟨Finset.mem_univ x, ?_⟩
      by_contra hxi; exact absurd hx.2 (not_lt.mpr (hb (not_lt.mp hxi)))
    have hca := Finset.card_le_card hsub_a; have hcb := Finset.card_le_card hsub_b
    rw [hfg (b i)] at hca
    have hlt_card : (Finset.univ.filter (fun x : Fin r ↦ i < x)).card <
        (Finset.univ.filter (fun x : Fin r ↦ i ≤ x)).card :=
      Finset.card_lt_card
        ⟨fun x hx ↦ by rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2.le⟩,
          fun h ↦ by
            have hi := h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
            rw [Finset.mem_filter] at hi; exact (lt_irrefl i) hi.2⟩
    omega
  ext i; exact le_antisymm (hle f g hf hg hcard i) (hle g f hg hf (fun k ↦ (hcard k).symm) i)

private lemma eq_of_isInvariantFactorChain_aevalEquiv {K : Type*} [Field K]
    {d₁ d₂ : List K[X]} (hd₁ : IsInvariantFactorChain d₁) (hd₂ : IsInvariantFactorChain d₂)
    (Φ : (∀ i : Fin d₁.length, K[X] ⧸ Ideal.span {d₁[i]}) ≃ₗ[K[X]]
      (∀ j : Fin d₂.length, K[X] ⧸ Ideal.span {d₂[j]})) : d₁ = d₂ := by
  classical
  have hsum_eq : ∀ (p : K[X]), p.Monic → Irreducible p → ∀ k : ℕ,
      ∑ i : Fin d₁.length, min k ((UniqueFactorizationMonoid.normalizedFactors d₁[i]).count p) =
        ∑ j : Fin d₂.length,
          min k ((UniqueFactorizationMonoid.normalizedFactors d₂[j]).count p) := by
    intro p hp_mon hp_irr k
    let L₁ := LinearMap.ker (Algebra.lsmul K K
      (∀ i : Fin d₁.length, K[X] ⧸ Ideal.span {d₁[i]}) (p ^ k))
    let L₂ := LinearMap.ker (Algebra.lsmul K K
      (∀ j : Fin d₂.length, K[X] ⧸ Ideal.span {d₂[j]}) (p ^ k))
    let eKer : L₁ ≃ₗ[K] L₂ :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Φ x, by
          rw [LinearMap.mem_ker, Algebra.lsmul_apply] at hx ⊢; rw [← Φ.map_smul, hx, map_zero]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨Φ.symm y, by
          rw [LinearMap.mem_ker, Algebra.lsmul_apply] at hy ⊢; rw [← Φ.symm.map_smul, hy, map_zero]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Φ.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Φ.apply_symm_apply _)
        map_add' := fun _ _ ↦ Subtype.ext (Φ.map_add _ _)
        map_smul' := fun c x ↦ Subtype.ext ((Φ.restrictScalars K).map_smul c x.1) }
    have hdim₁ : Module.finrank K L₁ = (∑ i : Fin d₁.length,
        min k ((UniqueFactorizationMonoid.normalizedFactors d₁[i]).count p)) * p.natDegree := by
      have : ∀ i : Fin d₁.length, FiniteDimensional K
          (LinearMap.ker (Algebra.lsmul K K (K[X] ⧸ Ideal.span {d₁[i]}) (p ^ k))) := fun i ↦
        have := (hd₁.monic (List.getElem_mem i.2)).finite_quotient; inferInstance
      rw [(kerLsmulPiEquiv (K := K) (fun i ↦ K[X] ⧸ Ideal.span {d₁[i]}) (p ^ k)).finrank_eq,
        Module.finrank_pi_fintype, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦
        finrank_ker_lsmul_pow_quotientSpan hp_mon hp_irr (hd₁.monic (List.getElem_mem i.2)) k
    have hdim₂ : Module.finrank K L₂ = (∑ j : Fin d₂.length,
        min k ((UniqueFactorizationMonoid.normalizedFactors d₂[j]).count p)) * p.natDegree := by
      have : ∀ j : Fin d₂.length, FiniteDimensional K
          (LinearMap.ker (Algebra.lsmul K K (K[X] ⧸ Ideal.span {d₂[j]}) (p ^ k))) := fun j ↦
        have := (hd₂.monic (List.getElem_mem j.2)).finite_quotient; inferInstance
      rw [(kerLsmulPiEquiv (K := K) (fun j ↦ K[X] ⧸ Ideal.span {d₂[j]}) (p ^ k)).finrank_eq,
        Module.finrank_pi_fintype, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦
        finrank_ker_lsmul_pow_quotientSpan hp_mon hp_irr (hd₂.monic (List.getElem_mem j.2)) k
    have hmul := (eKer.finrank_eq).symm; rw [hdim₁, hdim₂] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp_irr.natDegree_pos hmul.symm
  have hcard : ∀ (p : K[X]), p.Monic → Irreducible p → ∀ k : ℕ,
      (Finset.univ.filter fun i : Fin d₁.length ↦
        k < (UniqueFactorizationMonoid.normalizedFactors d₁[i]).count p).card =
      (Finset.univ.filter fun j : Fin d₂.length ↦
        k < (UniqueFactorizationMonoid.normalizedFactors d₂[j]).count p).card := by
    intro p hp_mon hp_irr k
    have h0 := hsum_eq p hp_mon hp_irr k; have h1 := hsum_eq p hp_mon hp_irr (k + 1)
    rw [sum_min_succ_sub_sum_min, sum_min_succ_sub_sum_min, h0] at h1; exact Nat.add_left_cancel h1
  have hlen_le : ∀ {a b : List K[X]}, IsInvariantFactorChain a → IsInvariantFactorChain b →
      (∀ (p : K[X]), p.Monic → Irreducible p → ∀ k : ℕ,
        (Finset.univ.filter fun i : Fin a.length ↦
          k < (UniqueFactorizationMonoid.normalizedFactors a[i]).count p).card =
        (Finset.univ.filter fun j : Fin b.length ↦
          k < (UniqueFactorizationMonoid.normalizedFactors b[j]).count p).card) →
      a.length ≤ b.length := by
    intro a b ha hb hcb; rcases Nat.eq_zero_or_pos a.length with h0 | hpos
    · omega
    · have ha0_mon := ha.monic (List.getElem_mem hpos)
      obtain ⟨p₀, hp₀⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors ha0_mon.ne_zero
        (not_isUnit_of_natDegree_pos a[0] (ha.one_le_natDegree (List.getElem_mem hpos)))
      have hp₀_mem := (Polynomial.mem_normalizedFactors_iff ha0_mon.ne_zero).mp hp₀
      have hfilt := hcb p₀ hp₀_mem.2.1 hp₀_mem.1 0
      have hall : Finset.univ.filter (fun i : Fin a.length ↦
          0 < (UniqueFactorizationMonoid.normalizedFactors a[i]).count p₀) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hdvd := ha.dvd_of_le (i := ⟨0, hpos⟩) (j := i) (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hle_nf := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          ha0_mon.ne_zero (ha.monic (List.getElem_mem i.2)).ne_zero).mp hdvd
        exact lt_of_lt_of_le (Multiset.count_pos.mpr hp₀) (Multiset.count_le_of_le p₀ hle_nf)
      rw [hall, Finset.card_univ, Fintype.card_fin] at hfilt
      exact hfilt.trans_le ((Finset.card_filter_le _ _).trans (by simp))
  have hlen : d₁.length = d₂.length := le_antisymm
    (hlen_le hd₁ hd₂ hcard) (hlen_le hd₂ hd₁ fun p hpm hpi k ↦ (hcard p hpm hpi k).symm)
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hnf : UniqueFactorizationMonoid.normalizedFactors d₁[i] =
      UniqueFactorizationMonoid.normalizedFactors d₂[i] := by
    ext p; by_cases hp : p.Monic ∧ Irreducible p
    · let f₁ : Fin d₁.length → ℕ :=
        fun a ↦ (UniqueFactorizationMonoid.normalizedFactors d₁[a]).count p
      let f₂ : Fin d₁.length → ℕ :=
        fun a ↦ (UniqueFactorizationMonoid.normalizedFactors d₂[finCongr hlen a]).count p
      have hf₁ : Monotone f₁ := fun a b hab ↦ Multiset.count_le_of_le p <|
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (hd₁.monic (List.getElem_mem a.2)).ne_zero
          (hd₁.monic (List.getElem_mem b.2)).ne_zero).mp (hd₁.dvd_of_le hab)
      have hf₂ : Monotone f₂ := fun a b hab ↦ Multiset.count_le_of_le p <|
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (hd₂.monic (List.getElem_mem (finCongr hlen a).2)).ne_zero
          (hd₂.monic (List.getElem_mem (finCongr hlen b).2)).ne_zero).mp
          (hd₂.dvd_of_le (Fin.mk_le_mk.mpr hab))
      have hfc : ∀ k : ℕ, (Finset.univ.filter fun a ↦ k < f₁ a).card =
          (Finset.univ.filter fun b ↦ k < f₂ b).card := fun k ↦ by
        rw [hcard p hp.1 hp.2 k]
        exact Finset.card_equiv (finCongr hlen).symm fun j ↦ by simp [f₂]
      exact congrFun (eq_of_monotone_card_filter_gt f₁ f₂ hf₁ hf₂ hfc) ⟨i, hi₁⟩
    · have hc₁ : (UniqueFactorizationMonoid.normalizedFactors d₁[i]).count p = 0 := by
        rw [Multiset.count_eq_zero]; intro hmem
        have hpm := (Polynomial.mem_normalizedFactors_iff
          (hd₁.monic (List.getElem_mem hi₁)).ne_zero).mp hmem
        exact hp ⟨hpm.2.1, hpm.1⟩
      have hc₂ : (UniqueFactorizationMonoid.normalizedFactors d₂[i]).count p = 0 := by
        rw [Multiset.count_eq_zero]; intro hmem
        have hpm := (Polynomial.mem_normalizedFactors_iff
          (hd₂.monic (List.getElem_mem hi₂)).ne_zero).mp hmem
        exact hp ⟨hpm.2.1, hpm.1⟩
      rw [hc₁, hc₂]
  have h1 := leadingCoeff_mul_prod_normalizedFactors d₁[i]
  have h2 := leadingCoeff_mul_prod_normalizedFactors d₂[i]
  rw [(hd₁.monic (List.getElem_mem hi₁)).leadingCoeff, map_one, one_mul] at h1
  rw [(hd₂.monic (List.getElem_mem hi₂)).leadingCoeff, map_one, one_mul] at h2
  rw [← h1, ← h2, hnf]

/-- The canonical invariant-factor chain `matrixInvariantFactors A : List K[X]` of a square matrix
`A : Matrix (Fin n) (Fin n) K` over an arbitrary field `K`. -/
noncomputable def matrixInvariantFactors {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : List K[X] :=
  (exists_isSimilar_frobeniusCompanionMatrix A).choose

/-- Definitional unfolding of `matrixInvariantFactors`. -/
theorem matrixInvariantFactors_def {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    matrixInvariantFactors A = (exists_isSimilar_frobeniusCompanionMatrix A).choose := by
  unfold matrixInvariantFactors; rfl

/-- `matrixInvariantFactors A` is an invariant-factor chain. -/
theorem isInvariantFactorChain_matrixInvariantFactors {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    IsInvariantFactorChain (matrixInvariantFactors A) :=
  (exists_isSimilar_frobeniusCompanionMatrix A).choose_spec.choose_spec.1

/-- The degrees of `matrixInvariantFactors A` sum to `n`. -/
@[simp] theorem sum_natDegree_matrixInvariantFactors {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ((matrixInvariantFactors A).map Polynomial.natDegree).sum = n :=
  (exists_isSimilar_frobeniusCompanionMatrix A).choose_spec.choose

/-- Every matrix `A : Matrix (Fin n) (Fin n) K` is similar to the reindexed Frobenius companion
matrix of `matrixInvariantFactors A`. -/
theorem isSimilar_frobeniusCompanionMatrix {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.IsSimilar ((frobeniusCompanionMatrix (matrixInvariantFactors A)).reindex
      (finCongr (sum_natDegree_matrixInvariantFactors A))
      (finCongr (sum_natDegree_matrixInvariantFactors A))) :=
  (exists_isSimilar_frobeniusCompanionMatrix A).choose_spec.choose_spec.2

/-- The product of `matrixInvariantFactors A` equals `A.charpoly`. -/
@[simp] theorem prod_matrixInvariantFactors_eq_charpoly {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (matrixInvariantFactors A).prod = A.charpoly := by
  rw [(isSimilar_frobeniusCompanionMatrix A).charpoly_eq, Matrix.charpoly_reindex]
  exact (frobeniusCompanionMatrix_charpoly fun _ hp ↦
    (isInvariantFactorChain_matrixInvariantFactors A).monic hp).symm

/-- When `matrixInvariantFactors A ≠ []`, its last entry equals `minpoly K A`. -/
theorem getLast_matrixInvariantFactors_eq_minpoly {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hne : matrixInvariantFactors A ≠ []) :
    (matrixInvariantFactors A).getLast hne = minpoly K A := by
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin ((matrixInvariantFactors A).map
      Polynomial.natDegree).sum)
        (Fin ((matrixInvariantFactors A).map Polynomial.natDegree).sum) K :=
    Matrix.reindexAlgEquiv K K (finCongr (sum_natDegree_matrixInvariantFactors A)).symm
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp (isSimilar_frobeniusCompanionMatrix A)
  let eP : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun M ↦ P.val * M * P.inv, invFun := fun M ↦ P.inv * M * P.val
      left_inv := fun M ↦ by simp [Matrix.mul_assoc], right_inv :=
        fun M ↦ by simp [Matrix.mul_assoc]
      map_mul' := fun M₁ M₂ ↦ by simp only [Matrix.mul_assoc]; congr 2; simp [← Matrix.mul_assoc]
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by rw [← Algebra.commutes, Matrix.mul_assoc, P.val_inv, Matrix.mul_one] }
  have hmin_eq : minpoly K A = minpoly K (frobeniusCompanionMatrix (matrixInvariantFactors A)) := by
    rw [← minpoly.algEquiv_eq eP A]; change minpoly K (P.val * A * P.inv) = _
    have hreind : e ((frobeniusCompanionMatrix (matrixInvariantFactors A)).reindex
        (finCongr (sum_natDegree_matrixInvariantFactors A))
        (finCongr (sum_natDegree_matrixInvariantFactors A))) =
        frobeniusCompanionMatrix (matrixInvariantFactors A) := by ext i j; simp [e]
    rw [hP, ← minpoly.algEquiv_eq e, hreind]
  rw [hmin_eq]
  exact (frobeniusCompanionMatrix_minpoly
    (isInvariantFactorChain_matrixInvariantFactors A) hne).symm

/-- Unconditionally (including `n = 0`), `(matrixInvariantFactors A).getLastD 1 = minpoly K A`. -/
theorem getLastD_matrixInvariantFactors_eq_minpoly {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (matrixInvariantFactors A).getLastD 1 = minpoly K A := by
  by_cases hne : matrixInvariantFactors A = []
  · have hsum := sum_natDegree_matrixInvariantFactors A
    rw [hne, List.map_nil, List.sum_nil] at hsum; subst hsum
    rw [hne, List.getLastD_nil]; exact (minpoly.subsingleton K A).symm
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact getLast_matrixInvariantFactors_eq_minpoly hne

/-- Uniqueness characterization: `matrixInvariantFactors A = d` if and only if `d` is an
invariant-factor chain with `(d.map natDegree).sum = n` and `A` is similar to the reindexed
Frobenius companion matrix of `d`. -/
theorem matrixInvariantFactors_eq_iff {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : List K[X]) :
    matrixInvariantFactors A = d ↔
      IsInvariantFactorChain d ∧ ∃ hsum : (d.map Polynomial.natDegree).sum = n,
        A.IsSimilar ((frobeniusCompanionMatrix d).reindex (finCongr hsum) (finCongr hsum)) := by
  refine ⟨fun h ↦ h ▸ ⟨isInvariantFactorChain_matrixInvariantFactors A,
    sum_natDegree_matrixInvariantFactors A, isSimilar_frobeniusCompanionMatrix A⟩,
    fun ⟨hd, hsum, hsim⟩ ↦ ?_⟩
  obtain ⟨ΦA⟩ := aevalEquiv_of_isSimilar (isSimilar_frobeniusCompanionMatrix A)
  obtain ⟨ΦB⟩ := aevalEquiv_of_isSimilar hsim
  have hA := frobeniusCompanionMatrixAEvalEquiv
    (isInvariantFactorChain_iff.mp (isInvariantFactorChain_matrixInvariantFactors A)).1
  have hB := frobeniusCompanionMatrixAEvalEquiv (isInvariantFactorChain_iff.mp hd).1
  exact eq_of_isInvariantFactorChain_aevalEquiv (isInvariantFactorChain_matrixInvariantFactors A) hd
    (hA.symm.trans ((aevalReindexEquiv _ (sum_natDegree_matrixInvariantFactors A)).symm.trans
      (ΦA.symm.trans (ΦB.trans ((aevalReindexEquiv _ hsum).trans hB)))))

/-- The canonical invariant factors of `frobeniusCompanionMatrix d` equal `d` whenever
`IsInvariantFactorChain d`. -/
theorem matrixInvariantFactors_frobeniusCompanionMatrix {K : Type*} [Field K] {d : List K[X]}
    (hd : IsInvariantFactorChain d) :
    matrixInvariantFactors (frobeniusCompanionMatrix d) = d :=
  (matrixInvariantFactors_eq_iff _ d).mpr ⟨hd, rfl, by
    have h : (frobeniusCompanionMatrix d).reindex (finCongr rfl) (finCongr rfl) =
        frobeniusCompanionMatrix d := by ext i j; rfl
    rw [h]⟩

/-- **Frobenius Rational Canonical Form Similarity Criterion**: two `n × n` matrices `A` and `B`
over an arbitrary field `K` are similar if and only if they have the same canonical invariant
factors `matrixInvariantFactors A = matrixInvariantFactors B`. -/
theorem frobeniusRationalCanonical_similarity_iff {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    Matrix.IsSimilar A B ↔ matrixInvariantFactors A = matrixInvariantFactors B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((matrixInvariantFactors_eq_iff B (matrixInvariantFactors A)).mpr
      ⟨isInvariantFactorChain_matrixInvariantFactors A, sum_natDegree_matrixInvariantFactors A,
        h.symm.trans (isSimilar_frobeniusCompanionMatrix A)⟩).symm
  · have hA := isSimilar_frobeniusCompanionMatrix A
    have hB := isSimilar_frobeniusCompanionMatrix B
    have haux : ∀ (d₁ d₂ : List K[X]) (_ : d₁ = d₂)
        (h₁ : (d₁.map Polynomial.natDegree).sum = n)
        (h₂ : (d₂.map Polynomial.natDegree).sum = n),
        ((frobeniusCompanionMatrix d₁).reindex (finCongr h₁) (finCongr h₁)).IsSimilar
          ((frobeniusCompanionMatrix d₂).reindex (finCongr h₂) (finCongr h₂)) := by
      rintro d _ rfl h₁ h₂; exact Matrix.IsSimilar.refl _
    exact hA.trans ((haux _ _ h (sum_natDegree_matrixInvariantFactors A)
      (sum_natDegree_matrixInvariantFactors B)).trans hB.symm)

/-- Kernel dimension formula `dim ker((A - μI)^k) = ∑ i, min k (rootMultiplicity μ dᵢ)` in terms
of the canonical invariant factors `d = matrixInvariantFactors A`. -/
theorem finrank_ker_sub_pow_eq_sum_min_rootMultiplicity {K : Type*} [Field K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ k)) =
      ∑ i : Fin (matrixInvariantFactors A).length,
        min k ((matrixInvariantFactors A)[i].rootMultiplicity μ) := by
  classical
  let d := matrixInvariantFactors A
  have hd := isInvariantFactorChain_matrixInvariantFactors A
  obtain ⟨ΦA⟩ := aevalEquiv_of_isSimilar (isSimilar_frobeniusCompanionMatrix A)
  let Φ : Module.AEval' A.mulVecLin ≃ₗ[K[X]] ∀ i : Fin d.length, K[X] ⧸ Ideal.span {d[i]} :=
    ΦA.trans ((aevalReindexEquiv (frobeniusCompanionMatrix d)
        (sum_natDegree_matrixInvariantFactors A)).trans
      (frobeniusCompanionMatrixAEvalEquiv (isInvariantFactorChain_iff.mp hd).1))
  let Ψ : (Fin n → K) ≃ₗ[K] ∀ i : Fin d.length, K[X] ⧸ Ideal.span {d[i]} :=
    (Module.AEval'.of A.mulVecLin).trans (Φ.restrictScalars K)
  let p : K[X] := X - C μ
  have hp_smul : ∀ v : Fin n → K,
      Ψ (((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ k) v) = (p ^ k : K[X]) • Ψ v :=
    fun v ↦ by
      have hae : Polynomial.aeval A.mulVecLin (p ^ k) =
          (A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ k := by
        rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      change Φ (Module.AEval'.of A.mulVecLin
          (((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ k) v)) =
        (p ^ k : K[X]) • Φ (Module.AEval'.of A.mulVecLin v)
      rw [← hae, ← Φ.map_smul]; rfl
  let eKer : LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ k) ≃ₗ[K]
      LinearMap.ker (Algebra.lsmul K K (∀ i : Fin d.length, K[X] ⧸ Ideal.span {d[i]}) (p ^ k)) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨Ψ v, by
        rw [LinearMap.mem_ker, Algebra.lsmul_apply, ← hp_smul, LinearMap.mem_ker.mp hv, map_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Ψ.symm y, by
        have hy' := LinearMap.mem_ker.mp hy
        rw [Algebra.lsmul_apply] at hy'
        rw [LinearMap.mem_ker]; apply Ψ.injective
        rw [hp_smul, Ψ.apply_symm_apply, hy', map_zero]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Ψ.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Ψ.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (Ψ.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Ψ.map_smul _ _) }
  have hfin : ∀ i : Fin d.length, FiniteDimensional K
      (LinearMap.ker (Algebra.lsmul K K (K[X] ⧸ Ideal.span {d[i]}) (p ^ k))) := fun i ↦
    have := (hd.monic (List.getElem_mem i.2)).finite_quotient; inferInstance
  rw [eKer.finrank_eq,
    (kerLsmulPiEquiv (K := K) (fun i ↦ K[X] ⧸ Ideal.span {d[i]}) (p ^ k)).finrank_eq,
    Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg : p.natDegree = 1 := natDegree_X_sub_C μ
  have hm := finrank_ker_lsmul_pow_quotientSpan (monic_X_sub_C μ) (irreducible_X_sub_C μ)
    (hd.monic (List.getElem_mem i.2)) k
  have hdi : d[i.1] = d[i] := rfl
  rw [hdeg, mul_one, hdi] at hm; dsimp only [p]; rw [hm]; congr 1
  have hq_ne : d[i] ≠ 0 := (hd.monic (List.getElem_mem i.2)).ne_zero
  have hcnt : ∀ m : ℕ, m ≤ (UniqueFactorizationMonoid.normalizedFactors d[i]).count p ↔
      m ≤ d[i].rootMultiplicity μ := fun m ↦ by
    rw [le_rootMultiplicity_iff hq_ne,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero m (monic_X_sub_C μ).ne_zero) hq_ne,
      normalizedFactors_pow_monic_irr (monic_X_sub_C μ) (irreducible_X_sub_C μ) m]
    exact ⟨fun hm_le ↦ Multiset.le_iff_count.mpr fun q ↦ by
        by_cases hqp : q = X - C μ
        · subst hqp; simpa [Multiset.count_replicate_self] using hm_le
        · simp [Multiset.count_replicate, Ne.symm hqp],
      fun hle ↦ by
        have hc := Multiset.count_le_of_le (X - C μ) hle
        rw [Multiset.count_replicate_self] at hc
        exact hc⟩
  exact le_antisymm ((hcnt _).mp le_rfl) ((hcnt _).mpr le_rfl)

end InvariantFactorsAndRCF

end LinearAlgebra.CohnWeyrRegularization
