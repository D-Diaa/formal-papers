module

public import PaperLib.Analysis.OrthogonalPolynomials.SpectralTransform.Christoffel

/-!
# Canonical Uvarov Transformation

This module develops the canonical Uvarov spectral transformation `L^U(p) = L p + M * p.eval a`
for formal orthogonal polynomial families over commutative rings and fields, establishing the
kernel-polynomial representation of the monic Uvarov polynomials, formal orthogonality and
quasi-definiteness criteria, the exact Uvarov three-term recurrence, and positive and negative
non-vacuity sharpness witnesses over `ℚ`.

## Main declarations

* `Polynomial.uvarovFunctional`, `Polynomial.uvarovFunctional_def`,
  `Polynomial.uvarovFunctional_apply`, `Polynomial.uvarovFunctional_one`: canonical Uvarov linear
  functional `p ↦ L p + M * p.eval a`.
* `Polynomial.uvarovCoeff`, `Polynomial.uvarovCoeff_def`, `Polynomial.uvarovCoeff_zero`,
  `Polynomial.uvarovCoeff_succ`, `Polynomial.uvarovCoeff_eq_prod`: Uvarov shift coefficients.
* `Polynomial.uvarovPoly`, `Polynomial.uvarovPoly_def`, `Polynomial.uvarovPoly_zero`,
  `Polynomial.uvarovPoly_succ`, `Polynomial.uvarovPoly_eq_sub_christoffelPoly`,
  `Polynomial.uvarovPoly_monic`, `Polynomial.natDegree_uvarovPoly`: monic Uvarov polynomials and
  their Christoffel-polynomial representation.
* `Polynomial.uvarovFunctional_one_eq_mul_kernel`, `Polynomial.uvarovFunctional_one_ne_zero`,
  `Polynomial.uvarovFunctional_uvarovPoly_mul_of_degree_lt`,
  `Polynomial.uvarovFunctional_uvarovPoly_zero_sq`, `Polynomial.uvarovFunctional_uvarovPoly_sq`,
  `Polynomial.uvarovFunctional_uvarovPoly_mul`, `Polynomial.isOrthogonalFamily_uvarovPoly`,
  `Polynomial.isQuasiDefinite_uvarovFunctional`,
  `Polynomial.not_isQuasiDefinite_uvarovFunctional_of_kernel_eq`,
  `Polynomial.isQuasiDefinite_uvarovFunctional_iff`: orthogonality, squared norms,
  quasi-definiteness, and converse degeneracy criterion.
* `Polynomial.uvarovRecDiag`, `Polynomial.uvarovRecDiag_def`, `Polynomial.uvarovRecSub`,
  `Polynomial.uvarovRecSub_def`, `Polynomial.uvarovRecSub_zero`, `Polynomial.uvarovRecSub_one`,
  `Polynomial.uvarovRecSub_add_two`, `Polynomial.monicRecDiag_uvarovFunctional_eq`,
  `Polynomial.monicRecSub_uvarovFunctional_eq`, `Polynomial.uvarovPoly_three_term`,
  `Polynomial.uvarovPoly_three_term_zero`, `Polynomial.uvarovPoly_three_term_succ`,
  `Polynomial.uvarovPoly_eq_monicThreeTerm`: exact Uvarov three-term recurrence coefficients and
  recurrence relation.
* `Polynomial.isOrthogonalFamily_uvarovPoly_formalFavardFunctional_const_one`,
  `Polynomial.isQuasiDefinite_uvarovFunctional_formalFavardFunctional_const_one`,
  `Polynomial.uvarovPoly_three_term_formalFavardFunctional_const_one_two`,
  `Polynomial.not_isQuasiDefinite_uvarovFunctional_neg_apply_one`,
  `Polynomial.not_isQuasiDefinite_uvarovFunctional_formalFavardFunctional_const_one_neg_one`,
  `Polynomial.not_isQuasiDefinite_uvarovFunctional_formalFavardFunctional_const_one_two`: positive
  and negative non-vacuity sharpness witnesses over `ℚ`.
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open scoped Matrix

namespace Polynomial

/-! ### 1. Canonical Uvarov Linear Functional -/

section CommRingUvarov

variable {R : Type*} [CommRing R]

/-- The canonical Uvarov transformation of a linear functional `L : R[X] →ₗ[R] R` at `a : R`
with mass parameter `M : R`, defined by `p ↦ L p + M * p.eval a`. -/
def uvarovFunctional (L : R[X] →ₗ[R] R) (a M : R) : R[X] →ₗ[R] R where
  toFun p := L p + M * p.eval a
  map_add' p q := by rw [map_add, eval_add]; ring
  map_smul' c p := by
    rw [map_smul, smul_eq_mul, smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply, smul_eq_mul]
    ring

/-- Definitional expansion of `uvarovFunctional`. -/
theorem uvarovFunctional_def (L : R[X] →ₗ[R] R) (a M : R) (p : R[X]) :
    uvarovFunctional L a M p = L p + M * p.eval a :=
  rfl

/-- Application formula for `uvarovFunctional`. -/
@[simp 900, grind =]
theorem uvarovFunctional_apply (L : R[X] →ₗ[R] R) (a M : R) (p : R[X]) :
    uvarovFunctional L a M p = L p + M * p.eval a :=
  rfl

/-- Normalization of `uvarovFunctional` on `1`: `uvarovFunctional L a M 1 = L 1 + M`. -/
@[simp, grind =]
theorem uvarovFunctional_one (L : R[X] →ₗ[R] R) (a M : R) :
    uvarovFunctional L a M 1 = L 1 + M := by
  rw [uvarovFunctional_apply, eval_one, mul_one]

end CommRingUvarov

/-! ### 2. Uvarov Coefficients, Polynomials, Orthogonality, and Recurrence -/

section FieldUvarov

variable {K : Type*} [Field K]

/-- Uvarov shift coefficient `t_n`: `t_0 = 0`, and for `n ≥ 1`,
`t_n = M * P_n(a) * P_{n-1}(a) / (L (P_{n-1} ^ 2) * (1 + M * formalChristoffelKernel L P n a a))`.
-/
def uvarovCoeff (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K :=
  if n = 0 then 0
  else M * (P n).eval a * (P (n - 1)).eval a /
    (L (P (n - 1) ^ 2) * (1 + M * formalChristoffelKernel L P n a a))

/-- Definitional expansion of `uvarovCoeff`. -/
theorem uvarovCoeff_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    uvarovCoeff L P a M n =
      if n = 0 then 0
      else M * (P n).eval a * (P (n - 1)).eval a /
        (L (P (n - 1) ^ 2) * (1 + M * formalChristoffelKernel L P n a a)) :=
  rfl

@[simp, grind =]
theorem uvarovCoeff_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    uvarovCoeff L P a M 0 = 0 :=
  rfl

@[simp, grind =]
theorem uvarovCoeff_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    uvarovCoeff L P a M (n + 1) =
      M * (P (n + 1)).eval a * (P n).eval a /
        (L (P n ^ 2) * (1 + M * formalChristoffelKernel L P (n + 1) a a)) := by
  simp [uvarovCoeff_def]

/-- Product-denominator form of `uvarovCoeff` for `1 ≤ n`, rewriting `L (P (n - 1) ^ 2)` as
`∏ k ∈ Finset.range n, monicRecSub L P k`. -/
theorem uvarovCoeff_eq_prod {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (a M : K) {n : ℕ} (hn : 1 ≤ n) :
    uvarovCoeff L P a M n =
      M * (P n).eval a * (P (n - 1)).eval a /
        ((∏ k ∈ Finset.range n, monicRecSub L P k) *
          (1 + M * formalChristoffelKernel L P n a a)) := by
  rw [uvarovCoeff_def, ite_eq_right (by omega), hO.apply_sq_eq_prod_monicRecSub hmon (n - 1),
    Nat.sub_add_cancel hn]

/-- Monic Uvarov polynomial `U_0 = 1` and
`U_n = P_n - (M * P_n(a) / (1 + M * formalChristoffelKernel L P n a a)) *
formalChristoffelKernelPoly L P n a` for `n ≥ 1`. -/
def uvarovPoly (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K[X] :=
  if n = 0 then 1
  else P n - C (M * (P n).eval a / (1 + M * formalChristoffelKernel L P n a a)) *
    formalChristoffelKernelPoly L P n a

/-- Definitional expansion of `uvarovPoly`. -/
theorem uvarovPoly_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    uvarovPoly L P a M n =
      if n = 0 then 1
      else P n - C (M * (P n).eval a / (1 + M * formalChristoffelKernel L P n a a)) *
        formalChristoffelKernelPoly L P n a :=
  rfl

@[simp, grind =]
theorem uvarovPoly_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    uvarovPoly L P a M 0 = 1 :=
  rfl

@[simp, grind =]
theorem uvarovPoly_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    uvarovPoly L P a M (n + 1) =
      P (n + 1) -
        C (M * (P (n + 1)).eval a / (1 + M * formalChristoffelKernel L P (n + 1) a a)) *
          formalChristoffelKernelPoly L P (n + 1) a := by
  simp [uvarovPoly_def]

/-- Christoffel-polynomial representation of `uvarovPoly` for `1 ≤ n`: whenever
`(P (n - 1)).eval a ≠ 0`, `uvarovPoly L P a M n = P n - C (uvarovCoeff L P a M n) *
christoffelPoly P a (n - 1)`. -/
theorem uvarovPoly_eq_sub_christoffelPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K} (M : K) {n : ℕ}
    (hn : 1 ≤ n) (ha : (P (n - 1)).eval a ≠ 0) :
    uvarovPoly L P a M n = P n - C (uvarovCoeff L P a M n) * christoffelPoly P a (n - 1) := by
  have hchr := christoffelPoly_eq_smul_formalChristoffelKernelPoly hO hmon ha
  rw [Nat.sub_add_cancel hn] at hchr
  rw [uvarovPoly_def, ite_eq_right (by omega), uvarovCoeff_def, ite_eq_right (by omega), hchr,
    ← mul_assoc, ← C_mul]
  congr 2
  by_cases hU : 1 + M * formalChristoffelKernel L P n a a = 0
  · simp [hU]
  · field_simp [hU, hO.apply_sq_ne_zero (n - 1), ha]

private theorem uvarovPoly_tail_degree_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (a M : K) (n : ℕ) :
    (C (M * (P (n + 1)).eval a / (1 + M * formalChristoffelKernel L P (n + 1) a a)) *
        formalChristoffelKernelPoly L P (n + 1) a).degree < (P (n + 1)).degree := by
  rw [hO.degree_eq (n + 1)]
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
    ((natDegree_C_mul_le _ _).trans_lt
      ((natDegree_formalChristoffelKernelPoly_le hO (n + 1) a).trans_lt (by omega))))

/-- Every Uvarov polynomial `uvarovPoly L P a M n` is monic when `P` is a monic formal
orthogonal polynomial family for `L`. -/
theorem uvarovPoly_monic {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (a M : K) (n : ℕ) :
    (uvarovPoly L P a M n).Monic := by
  rcases n with _ | m
  · simp [monic_one]
  · rw [uvarovPoly_succ]
    exact (hmon (m + 1)).sub_of_left (uvarovPoly_tail_degree_lt hO a M m)

/-- Exact `natDegree` of `uvarovPoly L P a M n` when `P` is a formal orthogonal polynomial family
for `L`. -/
theorem natDegree_uvarovPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (a M : K) (n : ℕ) :
    (uvarovPoly L P a M n).natDegree = n := by
  rcases n with _ | m
  · simp
  · rw [uvarovPoly_succ, sub_eq_add_neg,
      natDegree_add_eq_left_of_degree_lt
        (by rw [degree_neg]; exact uvarovPoly_tail_degree_lt hO a M m),
      hO.natDegree_eq (m + 1)]

/-- Relation between `uvarovFunctional L a M 1` and `1 + M * formalChristoffelKernel L P 1 a a`:
`uvarovFunctional L a M 1 = L 1 * (1 + M * formalChristoffelKernel L P 1 a a)`. -/
theorem uvarovFunctional_one_eq_mul_kernel {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (a M : K) :
    uvarovFunctional L a M 1 = L 1 * (1 + M * formalChristoffelKernel L P 1 a a) := by
  have hP0 := hO.poly_zero_eq_one hmon
  rw [uvarovFunctional_one, formalChristoffelKernel_succ, formalChristoffelKernel_zero, zero_add,
    hP0, eval_one, one_pow, one_mul, mul_one_div, mul_add, mul_one,
    mul_div_cancel₀ _ hO.apply_one_ne_zero]

/-- When `1 + M * formalChristoffelKernel L P 1 a a ≠ 0` and `P` is a monic formal orthogonal
family for `L`, `uvarovFunctional L a M 1 ≠ 0`. -/
theorem uvarovFunctional_one_ne_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU1 : 1 + M * formalChristoffelKernel L P 1 a a ≠ 0) :
    uvarovFunctional L a M 1 ≠ 0 := by
  rw [uvarovFunctional_one_eq_mul_kernel hO hmon a M]
  exact mul_ne_zero hO.apply_one_ne_zero hU1

/-- Lower-degree orthogonality of `uvarovPoly L P a M n` under `uvarovFunctional L a M`. -/
theorem uvarovFunctional_uvarovPoly_mul_of_degree_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} {a M : K}
    (hU : 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0) {q : K[X]}
    (hq : q.degree < (n : WithBot ℕ)) :
    uvarovFunctional L a M (uvarovPoly L P a M n * q) = 0 := by
  rcases n with _ | m
  · have hq0 : q = 0 := by
      rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hq
      exact hq
    simp [hq0]
  · have hUm : 1 + M * formalChristoffelKernel L P (m + 1) a a ≠ 0 := hU (Nat.succ_pos m)
    rw [uvarovPoly_succ, sub_mul, map_sub, uvarovFunctional_apply, uvarovFunctional_apply,
      hO.apply_mul_eq_zero_of_degree_lt hq, zero_add]
    have hK_mul :
        L (C (M * (P (m + 1)).eval a / (1 + M * formalChristoffelKernel L P (m + 1) a a)) *
            formalChristoffelKernelPoly L P (m + 1) a * q) =
          (M * (P (m + 1)).eval a / (1 + M * formalChristoffelKernel L P (m + 1) a a)) *
            q.eval a := by
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm _ q,
        apply_mul_formalChristoffelKernelPoly_eq_eval hO hq a]
    rw [hK_mul]
    simp only [eval_mul, eval_C, eval_formalChristoffelKernelPoly]
    field_simp [hUm]
    ring

/-- Squared norm of `uvarovPoly L P a M 0` under `uvarovFunctional L a M`:
`uvarovFunctional L a M (uvarovPoly L P a M 0 ^ 2) = L 1 + M`. -/
theorem uvarovFunctional_uvarovPoly_zero_sq (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    uvarovFunctional L a M (uvarovPoly L P a M 0 ^ 2) = L 1 + M := by
  simp

/-- Squared norm of `uvarovPoly L P a M n` under `uvarovFunctional L a M`:
`uvarovFunctional L a M (uvarovPoly L P a M n ^ 2) =
((1 + M * formalChristoffelKernel L P (n + 1) a a) /
(1 + M * formalChristoffelKernel L P n a a)) * L (P n ^ 2)`. -/
theorem uvarovFunctional_uvarovPoly_sq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {n : ℕ} {a M : K}
    (hU : 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0) :
    uvarovFunctional L a M (uvarovPoly L P a M n ^ 2) =
      ((1 + M * formalChristoffelKernel L P (n + 1) a a) /
        (1 + M * formalChristoffelKernel L P n a a)) * L (P n ^ 2) := by
  rcases n with _ | m
  · rw [uvarovFunctional_uvarovPoly_zero_sq, formalChristoffelKernel_zero, mul_zero, add_zero,
      div_one, hO.poly_zero_eq_one hmon, one_pow, zero_add, mul_comm _ (L 1),
      ← uvarovFunctional_one_eq_mul_kernel hO hmon a M, uvarovFunctional_one]
  · have hUm : 1 + M * formalChristoffelKernel L P (m + 1) a a ≠ 0 := hU (Nat.succ_pos m)
    have hdiff_deg :
        (uvarovPoly L P a M (m + 1) - P (m + 1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [uvarovPoly_succ, show P (m + 1) -
          C (M * (P (m + 1)).eval a / (1 + M * formalChristoffelKernel L P (m + 1) a a)) *
            formalChristoffelKernelPoly L P (m + 1) a - P (m + 1) =
          -(C (M * (P (m + 1)).eval a / (1 + M * formalChristoffelKernel L P (m + 1) a a)) *
            formalChristoffelKernelPoly L P (m + 1) a) by ring,
        degree_neg, ← hO.degree_eq (m + 1)]
      exact uvarovPoly_tail_degree_lt hO a M m
    have hrem :
        uvarovFunctional L a M
          (uvarovPoly L P a M (m + 1) * (uvarovPoly L P a M (m + 1) - P (m + 1))) = 0 :=
      uvarovFunctional_uvarovPoly_mul_of_degree_lt hO hU hdiff_deg
    have hsq_eq :
        uvarovFunctional L a M (uvarovPoly L P a M (m + 1) ^ 2) =
          uvarovFunctional L a M (uvarovPoly L P a M (m + 1) * P (m + 1)) := by
      rw [mul_sub, map_sub, ← sq, sub_eq_zero] at hrem
      exact hrem
    rw [hsq_eq, uvarovFunctional_apply, uvarovPoly_succ, eval_mul, eval_sub, eval_mul, eval_C,
      eval_formalChristoffelKernelPoly, sub_mul, map_sub, ← smul_eq_C_mul, smul_mul_assoc,
      map_smul, smul_eq_mul, ← sq,
      mul_comm (formalChristoffelKernelPoly L P (m + 1) a) (P (m + 1)),
      hO.apply_mul_eq_zero_of_degree_lt (degree_formalChristoffelKernelPoly_lt hO (m + 1) a),
      mul_zero, sub_zero, formalChristoffelKernel_succ L P (m + 1) a a]
    field_simp [hUm, hO.apply_sq_ne_zero (m + 1)]
    ring

/-- Pairwise orthogonality of `uvarovPoly L P a M` with respect to `uvarovFunctional L a M`. -/
theorem uvarovFunctional_uvarovPoly_mul {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0)
    {i j : ℕ} (hij : i ≠ j) :
    uvarovFunctional L a M (uvarovPoly L P a M i * uvarovPoly L P a M j) = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [mul_comm]
    refine uvarovFunctional_uvarovPoly_mul_of_degree_lt hO (hU j) ?_
    exact degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr ((natDegree_uvarovPoly hO a M i).trans_lt hlt))
  · exact absurd rfl hij
  · refine uvarovFunctional_uvarovPoly_mul_of_degree_lt hO (hU i) ?_
    exact degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr ((natDegree_uvarovPoly hO a M j).trans_lt hgt))

/-- Under `1 + M * formalChristoffelKernel L P n a a ≠ 0` for all `n ≥ 1`, `uvarovPoly L P a M`
is a monic formal orthogonal polynomial family for `uvarovFunctional L a M`. -/
theorem isOrthogonalFamily_uvarovPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0) :
    IsOrthogonalFamily (uvarovFunctional L a M) (uvarovPoly L P a M) := by
  refine ⟨fun i ↦ ⟨natDegree_uvarovPoly hO a M i, (uvarovPoly_monic hO hmon a M i).ne_zero⟩,
    fun _ _ hij ↦ uvarovFunctional_uvarovPoly_mul hO hU hij, fun i ↦ ?_⟩
  rw [uvarovFunctional_uvarovPoly_sq hO hmon (hU i)]
  have hden : 1 + M * formalChristoffelKernel L P i a a ≠ 0 := by
    rcases i with _ | m
    · simp
    · exact hU (m + 1) (Nat.succ_pos m)
  exact mul_ne_zero (div_ne_zero (hU (i + 1) (Nat.succ_pos i)) hden) (hO.apply_sq_ne_zero i)

/-- Under `1 + M * formalChristoffelKernel L P n a a ≠ 0` for all `n ≥ 1`, the canonical Uvarov
transformation `uvarovFunctional L a M` is quasi-definite. -/
theorem isQuasiDefinite_uvarovFunctional {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0) :
    IsQuasiDefinite (uvarovFunctional L a M) :=
  (isOrthogonalFamily_uvarovPoly hO hmon hU).isQuasiDefinite

/-- Converse degeneracy criterion: if `1 + M * formalChristoffelKernel L P n a a = 0` for some
`1 ≤ n`, then `uvarovFunctional L a M` is not quasi-definite. -/
theorem not_isQuasiDefinite_uvarovFunctional_of_kernel_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) {a M : K}
    (hzero : 1 + M * formalChristoffelKernel L P n a a = 0) :
    ¬ IsQuasiDefinite (uvarovFunctional L a M) := by
  intro hQ
  let Q : K[X] := formalChristoffelKernelPoly L P n a
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h1 := apply_mul_formalChristoffelKernelPoly_eq_eval hO
      (q := (1 : K[X])) (by simpa using Nat.cast_lt.mpr hn) a
    simp [Q, h0] at h1
  have hQ_deg : Q.natDegree < n :=
    (natDegree_formalChristoffelKernelPoly_le hO n a).trans_lt (by omega)
  let v : Fin n → K := fun j ↦ Q.coeff j
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcoeff : Q.leadingCoeff = 0 := by
      simpa [v] using congrFun hv0 ⟨Q.natDegree, hQ_deg⟩
    exact hQ_ne (leadingCoeff_eq_zero.mp hcoeff)
  have hmul : (hankelMatrix (uvarovFunctional L a M) n) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply]
    have hQ_sum : Q = ∑ j : Fin n, C (Q.coeff j) * X ^ (j : ℕ) := by
      have hsum := as_sum_range_C_mul_X_pow' Q (n := n) hQ_deg
      rwa [← Fin.sum_univ_eq_sum_range] at hsum
    have hrow : ∑ j : Fin n, uvarovFunctional L a M (X ^ ((i : ℕ) + (j : ℕ))) * v j =
        uvarovFunctional L a M (X ^ (i : ℕ) * Q) := by
      conv_rhs => rw [hQ_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show X ^ (i : ℕ) * (C (Q.coeff j) * X ^ (j : ℕ)) =
          Q.coeff j • X ^ ((i : ℕ) + (j : ℕ)) by rw [smul_eq_C_mul, pow_add]; ring,
        map_smul, smul_eq_mul, mul_comm]
    have hi_deg : (X ^ (i : ℕ) : K[X]).degree < (n : WithBot ℕ) := by
      rw [degree_X_pow, Nat.cast_lt]
      exact i.isLt
    rw [hrow, uvarovFunctional_apply, apply_mul_formalChristoffelKernelPoly_eq_eval hO hi_deg a,
      eval_mul, eval_pow, eval_X, eval_formalChristoffelKernelPoly]
    linear_combination a ^ (i : ℕ) * hzero
  exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero (hQ.det_ne_zero n) hmul)

/-- **Necessary and sufficient conditions for quasi-definiteness** of the canonical Uvarov
transformation `uvarovFunctional L a M`: `1 + M * formalChristoffelKernel L P n a a ≠ 0` for all
`n ≥ 1`. -/
theorem isQuasiDefinite_uvarovFunctional_iff {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} :
    IsQuasiDefinite (uvarovFunctional L a M) ↔
      ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0 :=
  ⟨fun hQ n hn h0 ↦ not_isQuasiDefinite_uvarovFunctional_of_kernel_eq hO (n := n) hn h0 hQ,
    isQuasiDefinite_uvarovFunctional hO hmon⟩

/-! ### 3. Exact Uvarov Three-Term Recurrence -/

/-- Exact diagonal three-term recurrence coefficient of `uvarovPoly L P a M`:
`α_n^U = α_n - t_n + t_{n+1}`. -/
def uvarovRecDiag (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K :=
  monicRecDiag L P n - uvarovCoeff L P a M n + uvarovCoeff L P a M (n + 1)

/-- Definitional expansion of `uvarovRecDiag`. -/
theorem uvarovRecDiag_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    uvarovRecDiag L P a M n =
      monicRecDiag L P n - uvarovCoeff L P a M n + uvarovCoeff L P a M (n + 1) :=
  rfl

/-- Exact off-diagonal three-term recurrence coefficient of `uvarovPoly L P a M`:
`β_0^U = L 1 + M`, `β_1^U = (L 1 / (L 1 + M)) * (β_1 + t_1 * P_1(a) / P_0(a))`, and
`β_{k+2}^U = β_{k+1} * ((β_{k+2} + t_{k+2} * P_{k+2}(a) / P_{k+1}(a)) /
(β_{k+1} + t_{k+1} * P_{k+1}(a) / P_k(a)))`. -/
def uvarovRecSub (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K :=
  match n with
  | 0 => L 1 + M
  | 1 =>
    (L 1 / (L 1 + M)) *
      (monicRecSub L P 1 + uvarovCoeff L P a M 1 * ((P 1).eval a / (P 0).eval a))
  | k + 2 =>
    monicRecSub L P (k + 1) *
      ((monicRecSub L P (k + 2) +
          uvarovCoeff L P a M (k + 2) * ((P (k + 2)).eval a / (P (k + 1)).eval a)) /
        (monicRecSub L P (k + 1) +
          uvarovCoeff L P a M (k + 1) * ((P (k + 1)).eval a / (P k).eval a)))

/-- Definitional expansion of `uvarovRecSub`. -/
theorem uvarovRecSub_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    uvarovRecSub L P a M n =
      match n with
      | 0 => L 1 + M
      | 1 =>
        (L 1 / (L 1 + M)) *
          (monicRecSub L P 1 + uvarovCoeff L P a M 1 * ((P 1).eval a / (P 0).eval a))
      | k + 2 =>
        monicRecSub L P (k + 1) *
          ((monicRecSub L P (k + 2) +
              uvarovCoeff L P a M (k + 2) * ((P (k + 2)).eval a / (P (k + 1)).eval a)) /
            (monicRecSub L P (k + 1) +
              uvarovCoeff L P a M (k + 1) * ((P (k + 1)).eval a / (P k).eval a))) :=
  rfl

@[simp, grind =]
theorem uvarovRecSub_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    uvarovRecSub L P a M 0 = L 1 + M :=
  rfl

@[simp, grind =]
theorem uvarovRecSub_one (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    uvarovRecSub L P a M 1 =
      (L 1 / (L 1 + M)) *
        (monicRecSub L P 1 + uvarovCoeff L P a M 1 * ((P 1).eval a / (P 0).eval a)) :=
  rfl

@[simp, grind =]
theorem uvarovRecSub_add_two (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (k : ℕ) :
    uvarovRecSub L P a M (k + 2) =
      monicRecSub L P (k + 1) *
        ((monicRecSub L P (k + 2) +
            uvarovCoeff L P a M (k + 2) * ((P (k + 2)).eval a / (P (k + 1)).eval a)) /
          (monicRecSub L P (k + 1) +
            uvarovCoeff L P a M (k + 1) * ((P (k + 1)).eval a / (P k).eval a))) :=
  rfl

private theorem coeff_eq_one_of_monic_of_natDegree {p : K[X]} {n : ℕ}
    (hmon : p.Monic) (hdeg : p.natDegree = n) : p.coeff n = 1 := by
  rw [← hdeg, coeff_natDegree, hmon.leadingCoeff]

private theorem monicRecDiag_eq_coeff_sub {M : K[X] →ₗ[K] K} {Q : ℕ → K[X]}
    (hQ : IsOrthogonalFamily M Q) (hmon : ∀ k, (Q k).Monic) (n : ℕ) :
    monicRecDiag M Q n = (if n = 0 then 0 else (Q n).coeff (n - 1)) - (Q (n + 1)).coeff n := by
  have hrec := congrArg (fun r : K[X] ↦ r.coeff n) (hQ.three_term_recurrence hmon n)
  have hQn : (Q n).coeff n = 1 := coeff_eq_one_of_monic_of_natDegree (hmon n) (hQ.natDegree_eq n)
  rcases n with _ | m
  · simp only [coeff_X_mul_zero, ↓reduceIte, mul_zero, add_zero, coeff_add, coeff_C_mul, hQn,
      mul_one] at hrec
    rw [ite_eq_left rfl, zero_sub]
    linear_combination -hrec
  · have hQm : (Q m).coeff (m + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hQ.natDegree_eq m]; omega)
    simp only [coeff_X_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, coeff_add, coeff_C_mul, hQn, mul_one, hQm, mul_zero, add_zero] at hrec
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    linear_combination -hrec

private theorem uvarovPoly_subleadingCoeff {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K} (M : K)
    (ha : ∀ k, (P k).eval a ≠ 0) (k : ℕ) :
    (uvarovPoly L P a M (k + 1)).coeff k = (P (k + 1)).coeff k - uvarovCoeff L P a M (k + 1) := by
  rw [uvarovPoly_eq_sub_christoffelPoly hO hmon M (by omega : 1 ≤ k + 1) (ha k),
    Nat.add_sub_cancel]
  have hcmon := christoffelPoly_monic (a := a) (hmon (k + 1)) (hO.natDegree_eq (k + 1))
    (hO.natDegree_eq k).le
  have hcdeg := natDegree_christoffelPoly (a := a) (hmon (k + 1)) (hO.natDegree_eq (k + 1))
    (hO.natDegree_eq k).le
  have hCk : (christoffelPoly P a k).coeff k = 1 := coeff_eq_one_of_monic_of_natDegree hcmon hcdeg
  rw [coeff_sub, coeff_C_mul, hCk, mul_one]

/-- Exact formula for the diagonal recurrence coefficients of the Uvarov polynomials:
`monicRecDiag (uvarovFunctional L a M) (uvarovPoly L P a M) n = uvarovRecDiag L P a M n`
for all `n : ℕ`. -/
theorem monicRecDiag_uvarovFunctional_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0)
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    monicRecDiag (uvarovFunctional L a M) (uvarovPoly L P a M) n = uvarovRecDiag L P a M n := by
  have hOU := isOrthogonalFamily_uvarovPoly hO hmon hU
  have hUmon := uvarovPoly_monic hO hmon a M
  rw [monicRecDiag_eq_coeff_sub hOU hUmon n, uvarovRecDiag_def,
    monicRecDiag_eq_coeff_sub hO hmon n, uvarovPoly_subleadingCoeff hO hmon M ha n]
  rcases n with _ | m
  · rw [ite_eq_left rfl, ite_eq_left rfl, uvarovCoeff_zero]
    ring
  · rw [ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      uvarovPoly_subleadingCoeff hO hmon M ha m]
    ring

private theorem monicRecSub_add_uvarovCoeff_mul_eval_div {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {a M : K} (ha : ∀ k, (P k).eval a ≠ 0)
    {m : ℕ} (hUm : 1 + M * formalChristoffelKernel L P (m + 1) a a ≠ 0) :
    monicRecSub L P (m + 1) +
        uvarovCoeff L P a M (m + 1) * ((P (m + 1)).eval a / (P m).eval a) =
      monicRecSub L P (m + 1) *
        ((1 + M * formalChristoffelKernel L P (m + 2) a a) /
          (1 + M * formalChristoffelKernel L P (m + 1) a a)) := by
  rw [monicRecSub_succ, uvarovCoeff_succ, formalChristoffelKernel_succ L P (m + 1) a a]
  field_simp [hO.apply_sq_ne_zero m, hO.apply_sq_ne_zero (m + 1), ha m, hUm]
  ring

/-- Exact formula for the off-diagonal recurrence coefficients of the Uvarov polynomials:
`monicRecSub (uvarovFunctional L a M) (uvarovPoly L P a M) n = uvarovRecSub L P a M n`
for all `n : ℕ`. -/
theorem monicRecSub_uvarovFunctional_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0)
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    monicRecSub (uvarovFunctional L a M) (uvarovPoly L P a M) n = uvarovRecSub L P a M n := by
  rcases n with _ | _ | k
  · simp
  · have hU1 : 1 + M * formalChristoffelKernel L P 1 a a ≠ 0 := hU 1 le_rfl
    have hLU1 : L 1 + M ≠ 0 := by
      simpa [uvarovFunctional_one] using uvarovFunctional_one_ne_zero hO hmon hU1
    rw [monicRecSub_succ, uvarovRecSub_one,
      uvarovFunctional_uvarovPoly_sq hO hmon (hU 1), uvarovFunctional_uvarovPoly_zero_sq,
      monicRecSub_add_uvarovCoeff_mul_eval_div hO ha hU1, monicRecSub_succ,
      hO.poly_zero_eq_one hmon, one_pow]
    field_simp [hO.apply_one_ne_zero, hLU1, hU1]
  · have hU1 : 1 + M * formalChristoffelKernel L P (k + 1) a a ≠ 0 := hU (k + 1) (Nat.succ_pos k)
    have hU2 : 1 + M * formalChristoffelKernel L P (k + 2) a a ≠ 0 := hU (k + 2) (Nat.succ_pos _)
    have hU3 : 1 + M * formalChristoffelKernel L P (k + 3) a a ≠ 0 := hU (k + 3) (Nat.succ_pos _)
    rw [monicRecSub_succ, uvarovRecSub_add_two,
      uvarovFunctional_uvarovPoly_sq hO hmon (hU (k + 2)),
      uvarovFunctional_uvarovPoly_sq hO hmon (hU (k + 1)),
      monicRecSub_add_uvarovCoeff_mul_eval_div hO ha hU2,
      monicRecSub_add_uvarovCoeff_mul_eval_div hO ha hU1,
      monicRecSub_succ, monicRecSub_succ]
    field_simp [hO.apply_sq_ne_zero k, hO.apply_sq_ne_zero (k + 1), hU1, hU2, hU3]

/-- **Uvarov Three-Term Recurrence**: when `(P k).eval a ≠ 0` for all `k` and
`1 + M * formalChristoffelKernel L P n a a ≠ 0` for all `n ≥ 1`,
`X * U_n = U_{n+1} + c_{n+1}^u U_n + λ_{n+1}^u U_{n-1}` (with `U_{-1} = 0`). -/
theorem uvarovPoly_three_term {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0)
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    X * uvarovPoly L P a M n =
      uvarovPoly L P a M (n + 1) + C (uvarovRecDiag L P a M n) * uvarovPoly L P a M n +
        C (uvarovRecSub L P a M n) * (if n = 0 then 0 else uvarovPoly L P a M (n - 1)) := by
  have hrec := (isOrthogonalFamily_uvarovPoly hO hmon hU).three_term_recurrence
    (uvarovPoly_monic hO hmon a M) n
  rwa [monicRecDiag_uvarovFunctional_eq hO hmon hU ha n,
    monicRecSub_uvarovFunctional_eq hO hmon hU ha n] at hrec

/-- Base step `n = 0` of the Uvarov three-term recurrence:
`X * U_0 = U_1 + c_1^u U_0`. -/
theorem uvarovPoly_three_term_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0)
    (ha : ∀ k, (P k).eval a ≠ 0) :
    X * uvarovPoly L P a M 0 =
      uvarovPoly L P a M 1 + C (uvarovRecDiag L P a M 0) * uvarovPoly L P a M 0 := by
  simpa using uvarovPoly_three_term hO hmon hU ha 0

/-- Inductive step `n + 1` of the Uvarov three-term recurrence:
`X * U_{n+1} = U_{n+2} + c_{n+2}^u U_{n+1} + λ_{n+2}^u U_n`. -/
theorem uvarovPoly_three_term_succ {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0)
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    X * uvarovPoly L P a M (n + 1) =
      uvarovPoly L P a M (n + 2) +
        C (uvarovRecDiag L P a M (n + 1)) * uvarovPoly L P a M (n + 1) +
        C (uvarovRecSub L P a M (n + 1)) * uvarovPoly L P a M n := by
  simpa using uvarovPoly_three_term hO hmon hU ha (n + 1)

/-- Reconstruction of `uvarovPoly L P a M n` from `monicThreeTerm` with coefficients
`uvarovRecDiag L P a M` and `uvarovRecSub L P a M`. -/
theorem uvarovPoly_eq_monicThreeTerm {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K}
    (hU : ∀ n, 1 ≤ n → 1 + M * formalChristoffelKernel L P n a a ≠ 0)
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    uvarovPoly L P a M n =
      monicThreeTerm (uvarovRecDiag L P a M) (uvarovRecSub L P a M) n := by
  have hdiag :
      monicRecDiag (uvarovFunctional L a M) (uvarovPoly L P a M) = uvarovRecDiag L P a M :=
    _root_.funext (monicRecDiag_uvarovFunctional_eq hO hmon hU ha)
  have hsub :
      monicRecSub (uvarovFunctional L a M) (uvarovPoly L P a M) = uvarovRecSub L P a M :=
    _root_.funext (monicRecSub_uvarovFunctional_eq hO hmon hU ha)
  rw [← hdiag, ← hsub]
  exact (isOrthogonalFamily_uvarovPoly hO hmon hU).eq_monicThreeTerm
    (uvarovPoly_monic hO hmon a M) n

end FieldUvarov

/-! ### 3. Non-Vacuity Witnesses over `ℚ` and Sharpness Counterexamples -/

section Witnesses

private theorem one_add_formalChristoffelKernel_formalFavardFunctional_const_one_pos
    (n : ℕ) (a : ℚ) :
    0 < 1 + 1 * formalChristoffelKernel (formalFavardFunctional (0 : ℕ → ℚ) 1 1)
      (monicThreeTerm (0 : ℕ → ℚ) 1) n a a := by
  have hK : 0 ≤ formalChristoffelKernel (formalFavardFunctional (0 : ℕ → ℚ) 1 1)
      (monicThreeTerm (0 : ℕ → ℚ) 1) n a a := by
    rw [formalChristoffelKernel_def]
    refine Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_self_nonneg _) ?_
    exact (formalFavardFunctional_const_one_sq_pos
      (isOrthogonalFamily_formalFavardFunctional_const_one.ne_zero j)).le
  linarith

private theorem eval_two_monicThreeTerm_const_one_ne_zero (n : ℕ) :
    (monicThreeTerm (0 : ℕ → ℚ) 1 n).eval 2 ≠ 0 := by
  have hev : ∀ k, (monicThreeTerm (0 : ℕ → ℚ) 1 k).eval 2 = (k : ℚ) + 1 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [monicThreeTerm_zero]
    | one => norm_num [monicThreeTerm_one]
    | more m ih0 ih1 =>
      push_cast at ih0 ih1 ⊢
      rw [monicThreeTerm_add_two]
      simp only [Pi.zero_apply, Pi.one_apply, map_zero, sub_zero, map_one, one_mul, eval_sub,
        eval_mul, eval_X, ih0, ih1]
      ring
  rw [hev]
  positivity

/-- Positive witness over `ℚ`: at `a = 0, M = 1`, `uvarovPoly` gives a monic formal orthogonal
polynomial family for `uvarovFunctional (formalFavardFunctional 0 1 1) 0 1`. -/
theorem isOrthogonalFamily_uvarovPoly_formalFavardFunctional_const_one :
    IsOrthogonalFamily (uvarovFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0 1)
      (uvarovPoly (formalFavardFunctional (0 : ℕ → ℚ) 1 1) (monicThreeTerm (0 : ℕ → ℚ) 1) 0 1) :=
  isOrthogonalFamily_uvarovPoly isOrthogonalFamily_formalFavardFunctional_const_one
    (monic_monicThreeTerm (0 : ℕ → ℚ) 1) fun n _ ↦
      (one_add_formalChristoffelKernel_formalFavardFunctional_const_one_pos n 0).ne'

/-- Positive witness over `ℚ`: `uvarovFunctional (formalFavardFunctional 0 1 1) 0 1` is
quasi-definite. -/
theorem isQuasiDefinite_uvarovFunctional_formalFavardFunctional_const_one :
    IsQuasiDefinite (uvarovFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0 1) :=
  isOrthogonalFamily_uvarovPoly_formalFavardFunctional_const_one.isQuasiDefinite

/-- Positive three-term witness over `ℚ`: at `a = 2, M = 1`, the Uvarov polynomials of
`formalFavardFunctional 0 1 1` satisfy the exact Uvarov three-term recurrence. -/
theorem uvarovPoly_three_term_formalFavardFunctional_const_one_two (n : ℕ) :
    let L := formalFavardFunctional (0 : ℕ → ℚ) 1 1
    let P := monicThreeTerm (0 : ℕ → ℚ) 1
    X * uvarovPoly L P 2 1 n =
      uvarovPoly L P 2 1 (n + 1) + C (uvarovRecDiag L P 2 1 n) * uvarovPoly L P 2 1 n +
        C (uvarovRecSub L P 2 1 n) * (if n = 0 then 0 else uvarovPoly L P 2 1 (n - 1)) :=
  uvarovPoly_three_term isOrthogonalFamily_formalFavardFunctional_const_one
    (monic_monicThreeTerm (0 : ℕ → ℚ) 1)
    (fun k _ ↦ (one_add_formalChristoffelKernel_formalFavardFunctional_const_one_pos k 2).ne')
    eval_two_monicThreeTerm_const_one_ne_zero n

/-- Negative sharpness witness over any field: when `M = -L 1`,
`uvarovFunctional L a (-L 1) 1 = 0`, so `uvarovFunctional L a (-L 1)` is not quasi-definite. -/
theorem not_isQuasiDefinite_uvarovFunctional_neg_apply_one {K : Type*} [Field K]
    (L : K[X] →ₗ[K] K) (a : K) :
    ¬ IsQuasiDefinite (uvarovFunctional L a (-L 1)) :=
  fun hQ ↦ hQ.apply_one_ne_zero (by simp)

/-- Negative sharpness witness over `ℚ`: at `a = 0, M = -1`,
`uvarovFunctional (formalFavardFunctional 0 1 1) 0 (-1) 1 = 0`, so the transformation is not
quasi-definite. -/
theorem not_isQuasiDefinite_uvarovFunctional_formalFavardFunctional_const_one_neg_one :
    ¬ IsQuasiDefinite (uvarovFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0 (-1)) := by
  simpa using not_isQuasiDefinite_uvarovFunctional_neg_apply_one
    (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0

/-- Negative sharpness witness at order `2` over `ℚ`: at `a = 1, M = -1 / 2`,
`1 + (-1 / 2) * formalChristoffelKernel (formalFavardFunctional 0 1 1)`
`(monicThreeTerm 0 1) 2 1 1 = 0`,
so `uvarovFunctional (formalFavardFunctional 0 1 1) 1 (-1 / 2)` is not quasi-definite even though
`uvarovFunctional (formalFavardFunctional 0 1 1) 1 (-1 / 2) 1 = 1 / 2 ≠ 0`. -/
theorem not_isQuasiDefinite_uvarovFunctional_formalFavardFunctional_const_one_two :
    ¬ IsQuasiDefinite (uvarovFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 1 (-1 / 2)) := by
  refine not_isQuasiDefinite_uvarovFunctional_of_kernel_eq
    isOrthogonalFamily_formalFavardFunctional_const_one (by decide : 1 ≤ 2) ?_
  rw [formalChristoffelKernel_succ, formalChristoffelKernel_succ, formalChristoffelKernel_zero,
    zero_add, monicThreeTerm_zero, monicThreeTerm_one]
  have hsq1 : formalFavardFunctional (0 : ℕ → ℚ) 1 1 (X ^ 2) = 1 := by
    simpa [monicThreeTerm_one] using formalFavardFunctional_monicThreeTerm_sq (0 : ℕ → ℚ) 1 1 1
  simp only [eval_one, one_pow, formalFavardFunctional_one, Pi.zero_apply, map_zero, sub_zero,
    eval_X, mul_one, hsq1]
  norm_num

end Witnesses

end Polynomial

end
