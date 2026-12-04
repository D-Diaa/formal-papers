module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalFavard

/-!
# Formal Christoffel–Darboux Kernel and Canonical Christoffel Transformation

This module develops the formal Christoffel–Darboux reproducing kernel, its polynomial-valued
reproducing property and three-term telescoping identity, and the canonical Christoffel spectral
transformation `L^C(p) = L((X - C a) * p)` for formal orthogonal polynomial families over a field,
together with quasi-definiteness criteria, the Christoffel three-term recurrence coefficients, and
positive/negative non-vacuity witnesses over `ℚ`.

## Main declarations

* `Polynomial.formalChristoffelKernel`, `Polynomial.formalChristoffelKernel_def`,
  `Polynomial.formalChristoffelKernel_zero`, `Polynomial.formalChristoffelKernel_succ`,
  `Polynomial.formalChristoffelKernel_comm`: formal Christoffel–Darboux reproducing kernel.
* `Polynomial.formalChristoffelKernelPoly`, `Polynomial.formalChristoffelKernelPoly_def`,
  `Polynomial.formalChristoffelKernelPoly_zero`, `Polynomial.formalChristoffelKernelPoly_succ`,
  `Polynomial.eval_formalChristoffelKernelPoly`,
  `Polynomial.natDegree_formalChristoffelKernelPoly_le`,
  `Polynomial.degree_formalChristoffelKernelPoly_lt`,
  `Polynomial.apply_mul_formalChristoffelKernelPoly_eq_eval`: polynomial-valued reproducing kernel
  and its reproducing property.
* `Polynomial.X_sub_C_mul_formalChristoffelKernelPoly`, `Polynomial.christoffelDarboux_formal`,
  `Polynomial.christoffelDarboux_formal_prod`: formal Christoffel–Darboux identities in polynomial
  and scalar evaluation forms.
* `Polynomial.christoffelFunctional`, `Polynomial.christoffelFunctional_def`,
  `Polynomial.christoffelFunctional_apply`, `Polynomial.christoffelFunctional_one_eq`,
  `Polynomial.christoffelPoly`, `Polynomial.christoffelPoly_def`,
  `Polynomial.X_sub_C_mul_christoffelPoly`, `Polynomial.christoffelPoly_monic`,
  `Polynomial.natDegree_christoffelPoly`, `Polynomial.christoffelPoly_zero_eq_one`,
  `Polynomial.christoffelPoly_eq_smul_formalChristoffelKernelPoly`,
  `Polynomial.eval_christoffelPoly_eq_kernel`: canonical Christoffel functional, Christoffel
  polynomials, and kernel representation.
* `Polynomial.christoffelFunctional_christoffelPoly_mul`,
  `Polynomial.christoffelFunctional_christoffelPoly_sq`,
  `Polynomial.isOrthogonalFamily_christoffelPoly`,
  `Polynomial.isQuasiDefinite_christoffelFunctional`,
  `Polynomial.not_isQuasiDefinite_christoffelFunctional_of_eval_eq_zero`,
  `Polynomial.isQuasiDefinite_christoffelFunctional_iff`,
  `Polynomial.isQuasiDefinite_christoffelFunctional_iff_one_ne_zero`: orthogonality and
  quasi-definiteness characterization for the Christoffel transformation.
* `Polynomial.christoffelRecDiag`, `Polynomial.christoffelRecDiag_def`,
  `Polynomial.christoffelRecSub`, `Polynomial.christoffelRecSub_def`,
  `Polynomial.christoffelRecSub_zero`, `Polynomial.christoffelRecSub_succ`,
  `Polynomial.monicRecDiag_christoffelFunctional_eq`,
  `Polynomial.monicRecSub_christoffelFunctional_eq`, `Polynomial.christoffelPoly_three_term`,
  `Polynomial.christoffelPoly_three_term_zero`, `Polynomial.christoffelPoly_three_term_succ`,
  `Polynomial.christoffelPoly_eq_monicThreeTerm`: Christoffel three-term recurrence coefficients
  and recurrence relation.
* `Polynomial.isOrthogonalFamily_christoffelPoly_const_one_two`,
  `Polynomial.isQuasiDefinite_christoffelFunctional_const_one_two`,
  `Polynomial.not_isQuasiDefinite_christoffelFunctional_const_one_zero`: positive and negative
  non-vacuity witnesses over `ℚ`.
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open scoped Matrix

namespace Polynomial

/-! ### 1. Formal Christoffel–Darboux Kernel and Reproducing Property -/

section Kernel

variable {K : Type*} [Field K]

/-- Formal Christoffel–Darboux reproducing kernel of length `n` attached to `(L, P)`:
`\sum_{j < n} P_j(x) P_j(y) / L (P_j ^ 2)`. Note that `formalChristoffelKernel L P (n + 1) x y`
corresponds to the `n`-th order kernel `\sum_{j=0}^n P_j(x) P_j(y) / L (P_j ^ 2)`. -/
def formalChristoffelKernel (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) (x y : K) : K :=
  ∑ j ∈ Finset.range n, (P j).eval x * (P j).eval y / L (P j ^ 2)

/-- Definitional expansion of `formalChristoffelKernel`. -/
theorem formalChristoffelKernel_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) (x y : K) :
    formalChristoffelKernel L P n x y =
      ∑ j ∈ Finset.range n, (P j).eval x * (P j).eval y / L (P j ^ 2) := rfl

@[simp, grind =] theorem formalChristoffelKernel_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X])
    (x y : K) : formalChristoffelKernel L P 0 x y = 0 := by
  simp [formalChristoffelKernel_def]

@[simp, grind =] theorem formalChristoffelKernel_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X])
    (n : ℕ) (x y : K) :
    formalChristoffelKernel L P (n + 1) x y =
      formalChristoffelKernel L P n x y + (P n).eval x * (P n).eval y / L (P n ^ 2) := by
  simp [formalChristoffelKernel_def, Finset.sum_range_succ]

/-- Symmetry of the formal Christoffel–Darboux kernel in its evaluation arguments. -/
theorem formalChristoffelKernel_comm (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) (x y : K) :
    formalChristoffelKernel L P n x y = formalChristoffelKernel L P n y x := by
  simp only [formalChristoffelKernel_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Polynomial-valued formal Christoffel–Darboux reproducing kernel of length `n` centered at
`a : K`: `\sum_{j < n} (P_j(a) / L (P_j ^ 2)) P_j`. -/
def formalChristoffelKernelPoly (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) (a : K) : K[X] :=
  ∑ j ∈ Finset.range n, C ((P j).eval a / L (P j ^ 2)) * P j

/-- Definitional expansion of `formalChristoffelKernelPoly`. -/
theorem formalChristoffelKernelPoly_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) (a : K) :
    formalChristoffelKernelPoly L P n a =
      ∑ j ∈ Finset.range n, C ((P j).eval a / L (P j ^ 2)) * P j := rfl

@[simp, grind =] theorem formalChristoffelKernelPoly_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X])
    (a : K) : formalChristoffelKernelPoly L P 0 a = 0 := by
  simp [formalChristoffelKernelPoly_def]

@[simp, grind =] theorem formalChristoffelKernelPoly_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X])
    (n : ℕ) (a : K) :
    formalChristoffelKernelPoly L P (n + 1) a =
      formalChristoffelKernelPoly L P n a + C ((P n).eval a / L (P n ^ 2)) * P n := by
  simp [formalChristoffelKernelPoly_def, Finset.sum_range_succ]

@[simp, grind =] theorem eval_formalChristoffelKernelPoly (L : K[X] →ₗ[K] K) (P : ℕ → K[X])
    (n : ℕ) (a x : K) :
    (formalChristoffelKernelPoly L P n a).eval x = formalChristoffelKernel L P n x a := by
  simp only [formalChristoffelKernelPoly_def, formalChristoffelKernel_def, eval_finsetSum,
    eval_mul, eval_C]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Degree bound for the polynomial-valued formal Christoffel–Darboux kernel:
`(formalChristoffelKernelPoly L P n a).natDegree ≤ n - 1`. -/
theorem natDegree_formalChristoffelKernelPoly_le {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (n : ℕ) (a : K) :
    (formalChristoffelKernelPoly L P n a).natDegree ≤ n - 1 := by
  rw [formalChristoffelKernelPoly_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  exact (natDegree_C_mul_le _ _).trans (by rw [hO.natDegree_eq j]; omega)

/-- Strict `WithBot ℕ` degree bound `(formalChristoffelKernelPoly L P n a).degree < n` for all
`n : ℕ`. -/
theorem degree_formalChristoffelKernelPoly_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (n : ℕ) (a : K) :
    (formalChristoffelKernelPoly L P n a).degree < (n : WithBot ℕ) := by
  rcases n with _ | m
  · simp [formalChristoffelKernelPoly_zero]
  · refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
    exact (natDegree_formalChristoffelKernelPoly_le hO (m + 1) a).trans_lt (by omega)

private theorem exists_sum_range_C_mul_of_degree_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) :
    ∀ {n : ℕ} {q : K[X]}, q.degree < (n : WithBot ℕ) →
      ∃ c : ℕ → K, q = ∑ j ∈ Finset.range n, C (c j) * P j
  | 0, q, hq => by
    by_cases hq0 : q = 0
    · exact ⟨0, by simp [hq0]⟩
    · exfalso
      rw [degree_eq_natDegree hq0, Nat.cast_lt] at hq
      exact Nat.not_lt_zero _ hq
  | n + 1, q, hq => by
    let a : K := q.coeff n / (P n).leadingCoeff
    let r : K[X] := q - C a * P n
    have hr_deg : r.degree < (n : WithBot ℕ) := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hq_le : q.natDegree ≤ n := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · rw [degree_eq_natDegree hq0, Nat.cast_lt] at hq
            omega
        have hr_le : r.natDegree ≤ n :=
          (natDegree_sub_le _ _).trans
            (max_le hq_le ((natDegree_C_mul_le a _).trans (hO.natDegree_eq n).le))
        have hr_coeff : r.coeff n = 0 := by
          have hPn : (P n).coeff n = (P n).leadingCoeff := by
            rw [← coeff_natDegree, hO.natDegree_eq n]
          dsimp [r, a]
          rw [coeff_C_mul, hPn, div_mul_cancel₀ _ (hO.leadingCoeff_ne_zero n), sub_self]
        rw [degree_eq_natDegree hr0, Nat.cast_lt]
        refine lt_of_le_of_ne hr_le fun heq ↦ ?_
        exact (leadingCoeff_ne_zero.mpr hr0) (by rw [leadingCoeff, heq, hr_coeff])
    obtain ⟨c, hc⟩ := exists_sum_range_C_mul_of_degree_lt hO hr_deg
    refine ⟨fun j ↦ if j = n then a else c j, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left rfl]
    have hsum : ∑ j ∈ Finset.range n, C (if j = n then a else c j) * P j = r := by
      rw [hc]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.mem_range.mp hj).ne]
    rw [hsum]
    dsimp [r]
    ring

/-- **Reproducing property** of `formalChristoffelKernelPoly`: for any polynomial `q` with
`q.degree < n`, `L (q * formalChristoffelKernelPoly L P n a) = q.eval a`. -/
theorem apply_mul_formalChristoffelKernelPoly_eq_eval {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} {q : K[X]} (hq : q.degree < (n : WithBot ℕ)) (a : K) :
    L (q * formalChristoffelKernelPoly L P n a) = q.eval a := by
  obtain ⟨c, rfl⟩ := exists_sum_range_C_mul_of_degree_lt hO hq
  rw [Finset.sum_mul, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, eval_mul, eval_C,
    formalChristoffelKernelPoly_def, Finset.mul_sum, map_sum, Finset.sum_eq_single i]
  · rw [← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul, ← sq,
      div_mul_cancel₀ _ (hO.apply_sq_ne_zero i)]
  · intro j _ hji
    rw [← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul,
      hO.apply_mul_eq_zero hji.symm, mul_zero]
  · intro hin
    exact absurd (Finset.mem_range.mpr hi_lt) hin

private theorem X_sub_C_mul_formalChristoffelKernelPoly_aux {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (a : K) (n : ℕ) :
    (X - C a) * formalChristoffelKernelPoly L P (n + 1) a =
      C ((P n).eval a / L (P n ^ 2)) * P (n + 1) -
        C ((P (n + 1)).eval a / L (P n ^ 2)) * P n := by
  induction n with
  | zero =>
    rw [formalChristoffelKernelPoly_succ, formalChristoffelKernelPoly_zero, zero_add]
    have hrec0 := hO.three_term_recurrence_zero hmon
    have hev0 := congrArg (eval a) hrec0
    simp only [eval_mul, eval_X, eval_add, eval_C] at hev0
    have hsub : (X - C a) * P 0 =
        P 1 + C (monicRecDiag L P 0 - a) * P 0 := by
      rw [map_sub]
      linear_combination hrec0
    have ha_eq : monicRecDiag L P 0 * (P 0).eval a - a * (P 0).eval a = -(P 1).eval a := by
      linear_combination -hev0
    calc
      (X - C a) * (C ((P 0).eval a / L (P 0 ^ 2)) * P 0)
        = C (1 / L (P 0 ^ 2)) * (C ((P 0).eval a) * ((X - C a) * P 0)) := by
          simp only [div_eq_mul_inv, one_mul, map_mul]
          ring
      _ = C (1 / L (P 0 ^ 2)) *
            (C ((P 0).eval a) * P 1 +
              C (monicRecDiag L P 0 * (P 0).eval a - a * (P 0).eval a) * P 0) := by
          rw [hsub]
          simp only [map_mul, map_sub]
          ring
      _ = C (1 / L (P 0 ^ 2)) * (C ((P 0).eval a) * P 1 - C ((P 1).eval a) * P 0) := by
          rw [ha_eq, map_neg]
          ring
      _ = C ((P 0).eval a / L (P 0 ^ 2)) * P 1 - C ((P 1).eval a / L (P 0 ^ 2)) * P 0 := by
          simp only [div_eq_mul_inv, one_mul, map_mul]
          ring
  | succ m ih =>
    rw [formalChristoffelKernelPoly_succ, mul_add, ih]
    have hrec := hO.three_term_recurrence_succ hmon m
    have hev := congrArg (eval a) hrec
    simp only [eval_mul, eval_X, eval_add, eval_C] at hev
    have hbeta : monicRecSub L P (m + 1) / L (P (m + 1) ^ 2) = 1 / L (P m ^ 2) := by
      rw [monicRecSub_succ]
      field_simp [hO.apply_sq_ne_zero (m + 1), hO.apply_sq_ne_zero m]
    have hstep : (X - C a) * (C ((P (m + 1)).eval a / L (P (m + 1) ^ 2)) * P (m + 1)) =
        C ((P (m + 1)).eval a / L (P (m + 1) ^ 2)) * P (m + 2) -
          C ((P (m + 2)).eval a / L (P (m + 1) ^ 2)) * P (m + 1) -
          (C ((P m).eval a / L (P m ^ 2)) * P (m + 1) -
            C ((P (m + 1)).eval a / L (P m ^ 2)) * P m) := by
      have hX : (X - C a) * P (m + 1) =
          P (m + 2) + C (monicRecDiag L P (m + 1) - a) * P (m + 1) +
            C (monicRecSub L P (m + 1)) * P m := by
        rw [map_sub]
        linear_combination hrec
      have ha_eq : (monicRecDiag L P (m + 1) - a) * (P (m + 1)).eval a =
          -((P (m + 2)).eval a + monicRecSub L P (m + 1) * (P m).eval a) := by
        linear_combination -hev
      calc
        (X - C a) * (C ((P (m + 1)).eval a / L (P (m + 1) ^ 2)) * P (m + 1))
          = C ((P (m + 1)).eval a / L (P (m + 1) ^ 2)) * ((X - C a) * P (m + 1)) := by ring
        _ = C ((P (m + 1)).eval a / L (P (m + 1) ^ 2)) * P (m + 2) +
              C (((monicRecDiag L P (m + 1) - a) * (P (m + 1)).eval a) / L (P (m + 1) ^ 2)) *
                P (m + 1) +
              C ((P (m + 1)).eval a * (monicRecSub L P (m + 1) / L (P (m + 1) ^ 2))) * P m := by
            rw [hX]
            simp only [div_eq_mul_inv, map_mul]
            ring
        _ = C ((P (m + 1)).eval a / L (P (m + 1) ^ 2)) * P (m + 2) -
              C (((P (m + 2)).eval a + monicRecSub L P (m + 1) * (P m).eval a) /
                L (P (m + 1) ^ 2)) * P (m + 1) +
              C ((P (m + 1)).eval a / L (P m ^ 2)) * P m := by
            rw [ha_eq, hbeta, neg_div, map_neg]
            simp only [div_eq_mul_inv, map_mul, map_one]
            ring
        _ = C ((P (m + 1)).eval a / L (P (m + 1) ^ 2)) * P (m + 2) -
              C ((P (m + 2)).eval a / L (P (m + 1) ^ 2)) * P (m + 1) -
              (C ((P m).eval a / L (P m ^ 2)) * P (m + 1) -
                C ((P (m + 1)).eval a / L (P m ^ 2)) * P m) := by
            have hsplit : ((P (m + 2)).eval a + monicRecSub L P (m + 1) * (P m).eval a) /
                L (P (m + 1) ^ 2) =
                (P (m + 2)).eval a / L (P (m + 1) ^ 2) + (P m).eval a / L (P m ^ 2) := by
              rw [add_div, mul_comm (monicRecSub L P (m + 1)), mul_div_assoc, hbeta, mul_one_div]
            rw [hsplit, map_add]
            ring
    rw [hstep]
    ring

/-- **Polynomial-form Christoffel–Darboux identity**:
`(X - C a) * C (L (P n ^ 2)) * formalChristoffelKernelPoly L P (n + 1) a =
C ((P n).eval a) * P (n + 1) - C ((P (n + 1)).eval a) * P n`. -/
theorem X_sub_C_mul_formalChristoffelKernelPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (n : ℕ) (a : K) :
    (X - C a) * C (L (P n ^ 2)) * formalChristoffelKernelPoly L P (n + 1) a =
      C ((P n).eval a) * P (n + 1) - C ((P (n + 1)).eval a) * P n := by
  have haux := congrArg (fun p ↦ C (L (P n ^ 2)) * p)
    (X_sub_C_mul_formalChristoffelKernelPoly_aux hO hmon a n)
  simp only [mul_sub, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (hO.apply_sq_ne_zero n)] at haux
  rw [map_mul C (L (P n ^ 2)) a] at haux
  linear_combination haux

/-- **Formal Christoffel–Darboux identity**:
`(x - y) * L (P n ^ 2) * formalChristoffelKernel L P (n + 1) x y =
(P (n + 1)).eval x * (P n).eval y - (P (n + 1)).eval y * (P n).eval x`. -/
theorem christoffelDarboux_formal {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (n : ℕ) (x y : K) :
    (x - y) * L (P n ^ 2) * formalChristoffelKernel L P (n + 1) x y =
      (P (n + 1)).eval x * (P n).eval y - (P (n + 1)).eval y * (P n).eval x := by
  have hev := congrArg (eval x) (X_sub_C_mul_formalChristoffelKernelPoly hO hmon n y)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_formalChristoffelKernelPoly] at hev
  linear_combination hev

/-- **Product-form Christoffel–Darboux identity**:
`(x - y) * (∏ k ∈ Finset.range (n + 1), monicRecSub L P k) * formalChristoffelKernel L P (n + 1) x y
= (P (n + 1)).eval x * (P n).eval y - (P (n + 1)).eval y * (P n).eval x`. -/
theorem christoffelDarboux_formal_prod {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (n : ℕ) (x y : K) :
    (x - y) * (∏ k ∈ Finset.range (n + 1), monicRecSub L P k) *
        formalChristoffelKernel L P (n + 1) x y =
      (P (n + 1)).eval x * (P n).eval y - (P (n + 1)).eval y * (P n).eval x := by
  rw [← hO.apply_sq_eq_prod_monicRecSub hmon n]
  exact christoffelDarboux_formal hO hmon n x y

end Kernel

/-! ### 2. Canonical Christoffel Transformation -/

section ChristoffelTransform

variable {K : Type*} [Field K]

/-- The canonical Christoffel transformation of a linear functional `L : K[X] →ₗ[K] K` at `a : K`,
defined by `christoffelFunctional L a p = L ((X - C a) * p)`. -/
def christoffelFunctional (L : K[X] →ₗ[K] K) (a : K) : K[X] →ₗ[K] K :=
  L.comp (LinearMap.mulLeft K (X - C a))

/-- Definitional expansion of `christoffelFunctional`. -/
theorem christoffelFunctional_def (L : K[X] →ₗ[K] K) (a : K) :
    christoffelFunctional L a = L.comp (LinearMap.mulLeft K (X - C a)) := rfl

@[simp, grind =] theorem christoffelFunctional_apply (L : K[X] →ₗ[K] K) (a : K) (p : K[X]) :
    christoffelFunctional L a p = L ((X - C a) * p) := rfl

/-- The `n`-th monic Christoffel polynomial associated with `P` at `a : K`:
`(P (n + 1) - C ((P (n + 1)).eval a / (P n).eval a) * P n) /ₘ (X - C a)`. -/
def christoffelPoly (P : ℕ → K[X]) (a : K) (n : ℕ) : K[X] :=
  (P (n + 1) - C ((P (n + 1)).eval a / (P n).eval a) * P n) /ₘ (X - C a)

/-- Definitional expansion of `christoffelPoly`. -/
theorem christoffelPoly_def (P : ℕ → K[X]) (a : K) (n : ℕ) :
    christoffelPoly P a n =
      (P (n + 1) - C ((P (n + 1)).eval a / (P n).eval a) * P n) /ₘ (X - C a) := rfl

/-- Exact divisibility identity `(X - C a) * christoffelPoly P a n =
P (n + 1) - C ((P (n + 1)).eval a / (P n).eval a) * P n` whenever `(P n).eval a ≠ 0`. -/
theorem X_sub_C_mul_christoffelPoly {P : ℕ → K[X]} {a : K} {n : ℕ} (ha : (P n).eval a ≠ 0) :
    (X - C a) * christoffelPoly P a n =
      P (n + 1) - C ((P (n + 1)).eval a / (P n).eval a) * P n := by
  rw [christoffelPoly_def, mul_divByMonic_eq_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C,
    div_mul_cancel₀ _ ha, sub_self]

private theorem monic_christoffelNumerator {P : ℕ → K[X]} {a : K} {n : ℕ}
    (hmon : (P (n + 1)).Monic) (hdeg1 : (P (n + 1)).natDegree = n + 1)
    (hdeg0 : (P n).natDegree ≤ n) :
    (P (n + 1) - C ((P (n + 1)).eval a / (P n).eval a) * P n).Monic ∧
      (P (n + 1) - C ((P (n + 1)).eval a / (P n).eval a) * P n).natDegree = n + 1 := by
  have hlt : (C ((P (n + 1)).eval a / (P n).eval a) * P n).natDegree < (P (n + 1)).natDegree := by
    rw [hdeg1]
    exact (natDegree_C_mul_le _ _).trans_lt (Nat.lt_succ_of_le hdeg0)
  exact ⟨hmon.sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg1⟩

/-- Under standard degree and monicity hypotheses on `P n` and `P (n + 1)`, `christoffelPoly P a n`
is monic. -/
theorem christoffelPoly_monic {P : ℕ → K[X]} {a : K} {n : ℕ}
    (hmon : (P (n + 1)).Monic) (hdeg1 : (P (n + 1)).natDegree = n + 1)
    (hdeg0 : (P n).natDegree ≤ n) :
    (christoffelPoly P a n).Monic := by
  obtain ⟨hm, hd⟩ := monic_christoffelNumerator (a := a) hmon hdeg1 hdeg0
  rw [christoffelPoly_def, Monic, leadingCoeff_divByMonic_X_sub_C _ (by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast Nat.succ_ne_zero n), hm.leadingCoeff]

/-- Under standard degree and monicity hypotheses on `P n` and `P (n + 1)`,
`(christoffelPoly P a n).natDegree = n`. -/
theorem natDegree_christoffelPoly {P : ℕ → K[X]} {a : K} {n : ℕ}
    (hmon : (P (n + 1)).Monic) (hdeg1 : (P (n + 1)).natDegree = n + 1)
    (hdeg0 : (P n).natDegree ≤ n) :
    (christoffelPoly P a n).natDegree = n := by
  obtain ⟨_, hd⟩ := monic_christoffelNumerator (a := a) hmon hdeg1 hdeg0
  rw [christoffelPoly_def, natDegree_divByMonic _ (monic_X_sub_C a), hd, natDegree_X_sub_C,
    Nat.add_sub_cancel]

/-- The degree-`0` monic Christoffel polynomial equals `1`. -/
theorem christoffelPoly_zero_eq_one {P : ℕ → K[X]} {a : K}
    (hmon : (P 1).Monic) (hdeg1 : (P 1).natDegree = 1) (hdeg0 : (P 0).natDegree ≤ 0) :
    christoffelPoly P a 0 = 1 :=
  eq_one_of_monic_natDegree_zero (christoffelPoly_monic hmon hdeg1 hdeg0)
    (natDegree_christoffelPoly hmon hdeg1 hdeg0)

/-- Kernel-polynomial representation of the Christoffel polynomial:
`christoffelPoly P a n = C (L (P n ^ 2) / (P n).eval a) * formalChristoffelKernelPoly L P (n + 1) a`
whenever `(P n).eval a ≠ 0`. -/
theorem christoffelPoly_eq_smul_formalChristoffelKernelPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {n : ℕ} {a : K}
    (ha : (P n).eval a ≠ 0) :
    christoffelPoly P a n =
      C (L (P n ^ 2) / (P n).eval a) * formalChristoffelKernelPoly L P (n + 1) a := by
  refine mul_left_cancel₀ (X_sub_C_ne_zero a) ?_
  rw [X_sub_C_mul_christoffelPoly ha]
  have hcd := congrArg (fun p ↦ C ((P n).eval a)⁻¹ * p)
    (X_sub_C_mul_formalChristoffelKernelPoly hO hmon n a)
  rw [← mul_assoc, mul_left_comm (C ((P n).eval a)⁻¹) (X - C a), ← map_mul,
    mul_comm ((P n).eval a)⁻¹, ← div_eq_mul_inv, mul_sub, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, inv_mul_eq_div] at hcd
  simpa only [mul_assoc] using hcd.symm

/-- Pointwise evaluation identity between `christoffelPoly` and `formalChristoffelKernel`:
`(christoffelPoly P a n).eval x =
(L (P n ^ 2) / (P n).eval a) * formalChristoffelKernel L P (n + 1) x a`. -/
theorem eval_christoffelPoly_eq_kernel {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {n : ℕ} {a : K}
    (ha : (P n).eval a ≠ 0) (x : K) :
    (christoffelPoly P a n).eval x =
      (L (P n ^ 2) / (P n).eval a) * formalChristoffelKernel L P (n + 1) x a := by
  rw [christoffelPoly_eq_smul_formalChristoffelKernelPoly hO hmon ha, eval_mul, eval_C,
    eval_formalChristoffelKernelPoly]

/-- Lower-degree orthogonality of `christoffelPoly P a n` under `christoffelFunctional L a`. -/
theorem christoffelFunctional_christoffelPoly_mul_of_degree_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} {a : K} (ha : (P n).eval a ≠ 0) {q : K[X]}
    (hq : q.degree < (n : WithBot ℕ)) :
    christoffelFunctional L a (christoffelPoly P a n * q) = 0 := by
  rw [christoffelFunctional_apply, ← mul_assoc, X_sub_C_mul_christoffelPoly ha, sub_mul,
    map_sub, ← smul_eq_C_mul, smul_mul_assoc, map_smul, smul_eq_mul,
    hO.apply_mul_eq_zero_of_degree_lt (hq.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n))),
    hO.apply_mul_eq_zero_of_degree_lt hq, mul_zero, sub_self]

private theorem coeff_eq_one_of_monic_natDegree {p : K[X]} {n : ℕ}
    (hmon : p.Monic) (hdeg : p.natDegree = n) : p.coeff n = 1 := by
  rw [← hdeg, coeff_natDegree, hmon.leadingCoeff]

/-- Exact squared norm of `christoffelPoly P a n` under `christoffelFunctional L a`:
`christoffelFunctional L a (christoffelPoly P a n ^ 2) =
-((P (n + 1)).eval a / (P n).eval a) * L (P n ^ 2)`. -/
theorem christoffelFunctional_christoffelPoly_sq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {n : ℕ} {a : K}
    (ha : (P n).eval a ≠ 0) :
    christoffelFunctional L a (christoffelPoly P a n ^ 2) =
      -((P (n + 1)).eval a / (P n).eval a) * L (P n ^ 2) := by
  have hcmon := christoffelPoly_monic (a := a) (hmon (n + 1)) (hO.natDegree_eq (n + 1))
    (hO.natDegree_eq n).le
  have hcdeg := natDegree_christoffelPoly (a := a) (hmon (n + 1)) (hO.natDegree_eq (n + 1))
    (hO.natDegree_eq n).le
  have hdeg_c : (christoffelPoly P a n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hcmon.ne_zero, hcdeg, Nat.cast_lt]
    exact Nat.lt_succ_self n
  have hdiff_deg : (christoffelPoly P a n - P n).degree < (n : WithBot ℕ) := by
    by_cases h0 : christoffelPoly P a n - P n = 0
    · simp [h0]
    · rw [degree_eq_natDegree h0, Nat.cast_lt]
      refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans
        (max_le hcdeg.le (hO.natDegree_eq n).le)) fun heq ↦ ?_
      have hc_coeff : (christoffelPoly P a n).coeff n = 1 :=
        coeff_eq_one_of_monic_natDegree hcmon hcdeg
      have hp_coeff : (P n).coeff n = 1 :=
        coeff_eq_one_of_monic_natDegree (hmon n) (hO.natDegree_eq n)
      exact (leadingCoeff_ne_zero.mpr h0)
        (by rw [leadingCoeff, heq, coeff_sub, hc_coeff, hp_coeff, sub_self])
  have hinner : L (P n * christoffelPoly P a n) = L (P n ^ 2) := by
    have hperp := hO.apply_mul_eq_zero_of_degree_lt hdiff_deg
    rw [show P n * (christoffelPoly P a n - P n) =
        P n * christoffelPoly P a n - P n ^ 2 by ring, map_sub, sub_eq_zero] at hperp
    exact hperp
  rw [sq, christoffelFunctional_apply, ← mul_assoc, X_sub_C_mul_christoffelPoly ha, sub_mul,
    map_sub, ← smul_eq_C_mul, smul_mul_assoc, map_smul, smul_eq_mul,
    hO.apply_mul_eq_zero_of_degree_lt hdeg_c, zero_sub, hinner]
  ring

/-- Inner-product table for `christoffelPoly P a` under `christoffelFunctional L a`. -/
theorem christoffelFunctional_christoffelPoly_mul {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) (i j : ℕ) :
    christoffelFunctional L a (christoffelPoly P a i * christoffelPoly P a j) =
      if i = j then -((P (i + 1)).eval a / (P i).eval a) * L (P i ^ 2) else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right hij.ne, mul_comm]
    refine christoffelFunctional_christoffelPoly_mul_of_degree_lt hO (ha j) ?_
    have hcmon := christoffelPoly_monic (a := a) (hmon (i + 1)) (hO.natDegree_eq (i + 1))
      (hO.natDegree_eq i).le
    have hcdeg := natDegree_christoffelPoly (a := a) (hmon (i + 1)) (hO.natDegree_eq (i + 1))
      (hO.natDegree_eq i).le
    rw [degree_eq_natDegree hcmon.ne_zero, hcdeg, Nat.cast_lt]
    exact hij
  · rw [ite_eq_left rfl, ← sq]
    exact christoffelFunctional_christoffelPoly_sq hO hmon (ha i)
  · rw [ite_eq_right hij.ne']
    refine christoffelFunctional_christoffelPoly_mul_of_degree_lt hO (ha i) ?_
    have hcmon := christoffelPoly_monic (a := a) (hmon (j + 1)) (hO.natDegree_eq (j + 1))
      (hO.natDegree_eq j).le
    have hcdeg := natDegree_christoffelPoly (a := a) (hmon (j + 1)) (hO.natDegree_eq (j + 1))
      (hO.natDegree_eq j).le
    rw [degree_eq_natDegree hcmon.ne_zero, hcdeg, Nat.cast_lt]
    exact hij

/-- When `(P k).eval a ≠ 0` for all `k`, `christoffelPoly P a` is a formal orthogonal polynomial
family for `christoffelFunctional L a`. -/
theorem isOrthogonalFamily_christoffelPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) :
    IsOrthogonalFamily (christoffelFunctional L a) (christoffelPoly P a) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hcmon := christoffelPoly_monic (a := a) (hmon (i + 1)) (hO.natDegree_eq (i + 1))
      (hO.natDegree_eq i).le
    exact ⟨natDegree_christoffelPoly (hmon (i + 1)) (hO.natDegree_eq (i + 1))
      (hO.natDegree_eq i).le, hcmon.ne_zero⟩
  · rw [christoffelFunctional_christoffelPoly_mul hO hmon ha i j, ite_eq_right hij]
  · rw [christoffelFunctional_christoffelPoly_sq hO hmon (ha i)]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (ha (i + 1)) (ha i)))
      (hO.apply_sq_ne_zero i)

/-- When `(P k).eval a ≠ 0` for all `k`, the canonical Christoffel transformation
`christoffelFunctional L a` is quasi-definite. -/
theorem isQuasiDefinite_christoffelFunctional {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) :
    IsQuasiDefinite (christoffelFunctional L a) :=
  (isOrthogonalFamily_christoffelPoly hO hmon ha).isQuasiDefinite

/-- Converse degeneracy criterion: if `(P n).eval a = 0` for some `1 ≤ n`, then
`christoffelFunctional L a` is not quasi-definite. -/
theorem not_isQuasiDefinite_christoffelFunctional_of_eval_eq_zero {L : K[X] →ₗ[K] K}
    {P : ℕ → K[X]} (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) {a : K}
    (ha : (P n).eval a = 0) :
    ¬ IsQuasiDefinite (christoffelFunctional L a) := by
  intro hQ
  let Q : K[X] := P n /ₘ (X - C a)
  have hQ_mul : (X - C a) * Q = P n := (mul_divByMonic_eq_iff_isRoot).mpr ha
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ_mul
    exact hO.ne_zero n hQ_mul.symm
  have hQ_deg : Q.natDegree = n - 1 := by
    dsimp [Q]
    rw [natDegree_divByMonic _ (monic_X_sub_C a), hO.natDegree_eq n, natDegree_X_sub_C]
  let v : Fin n → K := fun j ↦ Q.coeff j
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcoeff := congrFun hv0 ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    dsimp [v] at hcoeff
    rw [← hQ_deg, coeff_natDegree, leadingCoeff_eq_zero] at hcoeff
    exact hQ_ne hcoeff
  have hmul : (hankelMatrix (christoffelFunctional L a) n) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply]
    have hQ_sum : Q = ∑ j : Fin n, C (Q.coeff j) * X ^ (j : ℕ) := by
      have hsum := as_sum_range_C_mul_X_pow' Q (n := n) (by omega)
      rwa [← Fin.sum_univ_eq_sum_range] at hsum
    have hrow : ∑ j : Fin n, christoffelFunctional L a (X ^ ((i : ℕ) + (j : ℕ))) * v j =
        christoffelFunctional L a (X ^ (i : ℕ) * Q) := by
      conv_rhs => rw [hQ_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show X ^ (i : ℕ) * (C (Q.coeff j) * X ^ (j : ℕ)) =
          Q.coeff j • X ^ ((i : ℕ) + (j : ℕ)) by rw [smul_eq_C_mul, pow_add]; ring,
        map_smul, smul_eq_mul, mul_comm]
    rw [hrow, christoffelFunctional_apply,
      show (X - C a) * (X ^ (i : ℕ) * Q) = X ^ (i : ℕ) * ((X - C a) * Q) by ring,
      hQ_mul]
    exact hO.apply_X_pow_mul_eq_zero_of_lt i.isLt
  exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero (hQ.det_ne_zero n) hmul)

/-- **Necessary and sufficient conditions for quasi-definiteness** of the canonical Christoffel
transformation `christoffelFunctional L a`: `(P k).eval a ≠ 0` for all `k`. -/
theorem isQuasiDefinite_christoffelFunctional_iff {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K} :
    IsQuasiDefinite (christoffelFunctional L a) ↔ ∀ k, (P k).eval a ≠ 0 := by
  refine ⟨fun hQ k hk ↦ ?_, isQuasiDefinite_christoffelFunctional hO hmon⟩
  rcases k with _ | m
  · simp [hO.poly_zero_eq_one hmon] at hk
  · exact not_isQuasiDefinite_christoffelFunctional_of_eval_eq_zero hO (Nat.succ_pos m) hk hQ

/-- Canonical diagonal three-term recurrence coefficient `c_{n+1}^c` of the monic Christoffel
polynomials `christoffelPoly P a`:
`monicRecDiag L P (n + 1) - ((P (n + 1)).eval a ^ 2 - (P n).eval a * (P (n + 2)).eval a) /
((P n).eval a * (P (n + 1)).eval a)`. -/
def christoffelRecDiag (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a : K) (n : ℕ) : K :=
  monicRecDiag L P (n + 1) -
    ((P (n + 1)).eval a ^ 2 - (P n).eval a * (P (n + 2)).eval a) /
      ((P n).eval a * (P (n + 1)).eval a)

/-- Definitional expansion of `christoffelRecDiag`. -/
theorem christoffelRecDiag_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a : K) (n : ℕ) :
    christoffelRecDiag L P a n =
      monicRecDiag L P (n + 1) -
        ((P (n + 1)).eval a ^ 2 - (P n).eval a * (P (n + 2)).eval a) /
          ((P n).eval a * (P (n + 1)).eval a) := rfl

/-- Canonical off-diagonal three-term recurrence coefficient `λ_{n+1}^c` of the monic Christoffel
polynomials `christoffelPoly P a`: `L^C 1` at `n = 0`, and
`monicRecSub L P n * ((P (n + 1)).eval a * (P (n - 1)).eval a / (P n).eval a ^ 2)` for `n ≥ 1`. -/
def christoffelRecSub (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a : K) (n : ℕ) : K :=
  if n = 0 then christoffelFunctional L a 1
  else monicRecSub L P n * ((P (n + 1)).eval a * (P (n - 1)).eval a / (P n).eval a ^ 2)

/-- Definitional expansion of `christoffelRecSub`. -/
theorem christoffelRecSub_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a : K) (n : ℕ) :
    christoffelRecSub L P a n =
      if n = 0 then christoffelFunctional L a 1
      else monicRecSub L P n * ((P (n + 1)).eval a * (P (n - 1)).eval a / (P n).eval a ^ 2) := rfl

@[simp, grind =] theorem christoffelRecSub_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a : K) :
    christoffelRecSub L P a 0 = christoffelFunctional L a 1 := rfl

@[simp, grind =] theorem christoffelRecSub_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a : K)
    (n : ℕ) :
    christoffelRecSub L P a (n + 1) =
      monicRecSub L P (n + 1) *
        ((P (n + 2)).eval a * (P n).eval a / (P (n + 1)).eval a ^ 2) := by
  simp [christoffelRecSub_def]

private theorem monicRecDiag_eq_subleadingCoeff {M : K[X] →ₗ[K] K} {Q : ℕ → K[X]}
    (hQ : IsOrthogonalFamily M Q) (hQmon : ∀ k, (Q k).Monic) (n : ℕ) :
    monicRecDiag M Q n =
      (if n = 0 then 0 else (Q n).coeff (n - 1)) - (Q (n + 1)).coeff n := by
  have hrec := congrArg (fun p ↦ p.coeff n) (hQ.three_term_recurrence hQmon n)
  have hQn : (Q n).coeff n = 1 :=
    coeff_eq_one_of_monic_natDegree (hQmon n) (hQ.natDegree_eq n)
  have hXQn : (X * Q n).coeff n = if n = 0 then 0 else (Q n).coeff (n - 1) := by
    rcases n with _ | m
    · simp
    · simp [coeff_X_mul]
  have hprev : (if n = 0 then 0 else Q (n - 1)).coeff n = 0 := by
    split_ifs with hn
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (by rw [hQ.natDegree_eq (n - 1)]; omega)
  rw [hXQn, coeff_add, coeff_add, coeff_C_mul, hQn, mul_one, coeff_C_mul, hprev, mul_zero,
    add_zero] at hrec
  linear_combination -hrec

private theorem christoffelPoly_subleadingCoeff {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) (k : ℕ) :
    (if k = 0 then 0 else (christoffelPoly P a k).coeff (k - 1)) =
      (P (k + 1)).coeff k + a - (P (k + 1)).eval a / (P k).eval a := by
  have hmul := congrArg (fun p ↦ p.coeff k) (X_sub_C_mul_christoffelPoly (a := a) (ha k))
  have hcmon := christoffelPoly_monic (a := a) (hmon (k + 1)) (hO.natDegree_eq (k + 1))
    (hO.natDegree_eq k).le
  have hcdeg := natDegree_christoffelPoly (a := a) (hmon (k + 1)) (hO.natDegree_eq (k + 1))
    (hO.natDegree_eq k).le
  have hCk : (christoffelPoly P a k).coeff k = 1 :=
    coeff_eq_one_of_monic_natDegree hcmon hcdeg
  have hPk : (P k).coeff k = 1 :=
    coeff_eq_one_of_monic_natDegree (hmon k) (hO.natDegree_eq k)
  have hXCk : (X * christoffelPoly P a k).coeff k =
      if k = 0 then 0 else (christoffelPoly P a k).coeff (k - 1) := by
    rcases k with _ | m
    · simp
    · simp [coeff_X_mul]
  rw [sub_mul, coeff_sub, hXCk, coeff_C_mul, hCk, mul_one, coeff_sub, coeff_C_mul, hPk,
    mul_one] at hmul
  linear_combination hmul

/-- Identification of the canonical diagonal recurrence coefficient `monicRecDiag` of the
Christoffel family with `christoffelRecDiag L P a`. -/
theorem monicRecDiag_christoffelFunctional_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    monicRecDiag (christoffelFunctional L a) (christoffelPoly P a) n =
      christoffelRecDiag L P a n := by
  have hOC := isOrthogonalFamily_christoffelPoly hO hmon ha
  have hCmon : ∀ k, (christoffelPoly P a k).Monic := fun k ↦
    christoffelPoly_monic (hmon (k + 1)) (hO.natDegree_eq (k + 1)) (hO.natDegree_eq k).le
  rw [monicRecDiag_eq_subleadingCoeff hOC hCmon n,
    christoffelPoly_subleadingCoeff hO hmon ha n,
    show (christoffelPoly P a (n + 1)).coeff n =
      if n + 1 = 0 then 0 else (christoffelPoly P a (n + 1)).coeff (n + 1 - 1) by simp,
    christoffelPoly_subleadingCoeff hO hmon ha (n + 1),
    christoffelRecDiag_def, monicRecDiag_eq_subleadingCoeff hO hmon (n + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  field_simp [ha n, ha (n + 1)]
  ring

/-- Identification of the canonical off-diagonal recurrence coefficient `monicRecSub` of the
Christoffel family with `christoffelRecSub L P a`. -/
theorem monicRecSub_christoffelFunctional_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    monicRecSub (christoffelFunctional L a) (christoffelPoly P a) n =
      christoffelRecSub L P a n := by
  rcases n with _ | m
  · rw [monicRecSub_zero, christoffelRecSub_zero]
  · rw [monicRecSub_succ, christoffelRecSub_succ, monicRecSub_succ,
      christoffelFunctional_christoffelPoly_sq hO hmon (ha (m + 1)),
      christoffelFunctional_christoffelPoly_sq hO hmon (ha m)]
    field_simp [ha m, ha (m + 1), hO.apply_sq_ne_zero m]

/-- **Christoffel Three-Term Recurrence**: when `(P k).eval a ≠ 0` for all `k`,
`X * C_n = C_{n+1} + c_{n+1}^c C_n + λ_{n+1}^c C_{n-1}` (with `C_{-1} = 0`). -/
theorem christoffelPoly_three_term {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    X * christoffelPoly P a n = christoffelPoly P a (n + 1) +
      C (christoffelRecDiag L P a n) * christoffelPoly P a n +
      C (christoffelRecSub L P a n) * (if n = 0 then 0 else christoffelPoly P a (n - 1)) := by
  rw [← monicRecDiag_christoffelFunctional_eq hO hmon ha n,
    ← monicRecSub_christoffelFunctional_eq hO hmon ha n]
  exact (isOrthogonalFamily_christoffelPoly hO hmon ha).three_term_recurrence
    (fun k ↦ christoffelPoly_monic (hmon (k + 1)) (hO.natDegree_eq (k + 1))
      (hO.natDegree_eq k).le) n

/-- Base step `n = 0` of the Christoffel three-term recurrence:
`X * C_0 = C_1 + c_1^c C_0`. -/
theorem christoffelPoly_three_term_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) :
    X * christoffelPoly P a 0 =
      christoffelPoly P a 1 + C (christoffelRecDiag L P a 0) * christoffelPoly P a 0 := by
  simpa using christoffelPoly_three_term hO hmon ha 0

/-- Inductive step `n + 1` of the Christoffel three-term recurrence:
`X * C_{n+1} = C_{n+2} + c_{n+2}^c C_{n+1} + λ_{n+2}^c C_n`. -/
theorem christoffelPoly_three_term_succ {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    X * christoffelPoly P a (n + 1) = christoffelPoly P a (n + 2) +
      C (christoffelRecDiag L P a (n + 1)) * christoffelPoly P a (n + 1) +
      C (christoffelRecSub L P a (n + 1)) * christoffelPoly P a n := by
  simpa using christoffelPoly_three_term hO hmon ha (n + 1)

/-- Reconstruction of `christoffelPoly P a n` from `monicThreeTerm` with coefficients
`christoffelRecDiag L P a` and `christoffelRecSub L P a`. -/
theorem christoffelPoly_eq_monicThreeTerm {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K}
    (ha : ∀ k, (P k).eval a ≠ 0) (n : ℕ) :
    christoffelPoly P a n =
      monicThreeTerm (christoffelRecDiag L P a) (christoffelRecSub L P a) n := by
  have hdiag : monicRecDiag (christoffelFunctional L a) (christoffelPoly P a) =
      christoffelRecDiag L P a :=
    _root_.funext (monicRecDiag_christoffelFunctional_eq hO hmon ha)
  have hsub : monicRecSub (christoffelFunctional L a) (christoffelPoly P a) =
      christoffelRecSub L P a :=
    _root_.funext (monicRecSub_christoffelFunctional_eq hO hmon ha)
  rw [← hdiag, ← hsub]
  exact (isOrthogonalFamily_christoffelPoly hO hmon ha).eq_monicThreeTerm
    (fun k ↦ christoffelPoly_monic (hmon (k + 1)) (hO.natDegree_eq (k + 1))
      (hO.natDegree_eq k).le) n

/-- Evaluation of `christoffelFunctional L a` on `1`:
`christoffelFunctional L a 1 = -(P 1).eval a * L 1`. -/
theorem christoffelFunctional_one_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (a : K) :
    christoffelFunctional L a 1 = -(P 1).eval a * L 1 := by
  have hP0 := hO.poly_zero_eq_one hmon
  have hc0 : christoffelPoly P a 0 = 1 :=
    christoffelPoly_zero_eq_one (hmon 1) (hO.natDegree_eq 1) (hO.natDegree_eq 0).le
  have hsq := christoffelFunctional_christoffelPoly_sq hO hmon (n := 0) (a := a) (by simp [hP0])
  simpa [hc0, hP0] using hsq

/-- **Explicit `L^C(1) ≠ 0` form** of the necessary and sufficient quasi-definiteness conditions
for `christoffelFunctional L a`: `(P k).eval a ≠ 0` for all `k ≥ 1` and
`christoffelFunctional L a 1 ≠ 0`. -/
theorem isQuasiDefinite_christoffelFunctional_iff_one_ne_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a : K} :
    IsQuasiDefinite (christoffelFunctional L a) ↔
      (∀ k, 1 ≤ k → (P k).eval a ≠ 0) ∧ christoffelFunctional L a 1 ≠ 0 := by
  rw [isQuasiDefinite_christoffelFunctional_iff hO hmon]
  refine ⟨fun h ↦ ⟨fun k _ ↦ h k, ?_⟩, fun ⟨h, _⟩ k ↦ ?_⟩
  · rw [christoffelFunctional_one_eq hO hmon a]
    exact mul_ne_zero (neg_ne_zero.mpr (h 1)) hO.apply_one_ne_zero
  · rcases k with _ | m
    · simp [hO.poly_zero_eq_one hmon]
    · exact h (m + 1) (Nat.succ_pos m)

end ChristoffelTransform

/-! ### 3. Non-Vacuity Witnesses over `ℚ` -/

section Witnesses

private theorem eval_two_monicThreeTerm_const_one (n : ℕ) :
    (monicThreeTerm (0 : ℕ → ℚ) 1 n).eval 2 = (n : ℚ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [monicThreeTerm_zero]
  | one => norm_num [monicThreeTerm_one]
  | more m ih0 ih1 =>
    push_cast at ih0 ih1 ⊢
    rw [monicThreeTerm_add_two]
    simp only [Pi.zero_apply, Pi.one_apply, map_zero, sub_zero, map_one, one_mul, eval_sub,
      eval_mul, eval_X, ih0, ih1]
    ring

private theorem eval_two_monicThreeTerm_const_one_ne_zero (n : ℕ) :
    (monicThreeTerm (0 : ℕ → ℚ) 1 n).eval 2 ≠ 0 := by
  rw [eval_two_monicThreeTerm_const_one]
  positivity

/-- Positive witness over `ℚ`: at `a = 2`, the Christoffel polynomials of `monicThreeTerm 0 1`
form a formal orthogonal polynomial family for
`christoffelFunctional (formalFavardFunctional 0 1 1) 2`. -/
theorem isOrthogonalFamily_christoffelPoly_const_one_two :
    IsOrthogonalFamily (christoffelFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 2)
      (christoffelPoly (monicThreeTerm (0 : ℕ → ℚ) 1) 2) :=
  isOrthogonalFamily_christoffelPoly isOrthogonalFamily_formalFavardFunctional_const_one
    (monic_monicThreeTerm (0 : ℕ → ℚ) 1) eval_two_monicThreeTerm_const_one_ne_zero

/-- Positive witness over `ℚ`: `christoffelFunctional (formalFavardFunctional 0 1 1) 2` is
quasi-definite. -/
theorem isQuasiDefinite_christoffelFunctional_const_one_two :
    IsQuasiDefinite (christoffelFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 2) :=
  isOrthogonalFamily_christoffelPoly_const_one_two.isQuasiDefinite

/-- Negative witness over `ℚ`: because `(monicThreeTerm 0 1 1).eval 0 = 0`,
`christoffelFunctional (formalFavardFunctional 0 1 1) 0` is not quasi-definite. -/
theorem not_isQuasiDefinite_christoffelFunctional_const_one_zero :
    ¬ IsQuasiDefinite (christoffelFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0) :=
  not_isQuasiDefinite_christoffelFunctional_of_eval_eq_zero
    isOrthogonalFamily_formalFavardFunctional_const_one le_rfl (by simp [monicThreeTerm_one])

end Witnesses

end Polynomial

end
