module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Root Correspondence, Separability, and Irreducibility of Self-Reciprocal Polynomials

Building on `PaperLib.Algebra.Polynomial.SelfReciprocal` (`Polynomial.IsSelfReciprocal`,
`Polynomial.reciprocalLift`, and `Polynomial.reciprocalTrace`), this module establishes root
correspondence, logarithmic derivative identities, and separability criteria over algebraically
closed fields for the Joukowsky reciprocal lift, followed by irreducibility criteria over `ℤ` and
`ℚ` for monic quadratics, monic cubics, and monic even-degree self-reciprocal polynomials (with
explicit Diophantine criteria in degrees `4` and `6`).

## Main declarations

* `Polynomial.eval_reciprocalLift_of_mul_eq_one`, `Polynomial.eval_reciprocalLift`,
  `Polynomial.mul_eval_derivative_reciprocalLift`, `Polynomial.isRoot_reciprocalLift_iff`,
  `Polynomial.isRoot_iff_exists_isRoot_reciprocalLift`: Joukowsky evaluation, derivative, and root
  correspondence.
* `Polynomial.separable_reciprocalLift_iff`: separability criterion for `Polynomial.reciprocalLift`
  over an algebraically closed field.
* `Polynomial.Monic.irreducible_int_iff_of_natDegree_eq_two_or_three`,
  `Polynomial.Monic.irreducible_quadratic_int_iff`, `Polynomial.Monic.irreducible_cubic_int_iff`,
  `Polynomial.Monic.irreducible_int_iff_map_rat`: finite divisor irreducibility criteria for monic
  quadratics and cubics over `ℤ` and `ℚ`.
* `Polynomial.irreducible_reciprocalLift_int_iff`,
  `Polynomial.irreducible_map_rat_reciprocalLift_iff`: reciprocal norm factorization dichotomy for
  monic even-degree self-reciprocal polynomials over `ℤ` and `ℚ`.
* `Polynomial.irreducible_reciprocalLift_two_int_iff_coeff`,
  `Polynomial.irreducible_map_rat_reciprocalLift_two_iff_coeff`,
  `Polynomial.IsSelfReciprocal.irreducible_quartic_int_iff`,
  `Polynomial.IsSelfReciprocal.irreducible_map_rat_quartic_iff`: irreducibility criteria for monic
  self-reciprocal quartics over `ℤ` and `ℚ`.
* `Polynomial.irreducible_reciprocalLift_three_int_iff_coeff`,
  `Polynomial.irreducible_map_rat_reciprocalLift_three_iff_coeff`,
  `Polynomial.IsSelfReciprocal.irreducible_sextic_int_iff`,
  `Polynomial.IsSelfReciprocal.irreducible_map_rat_sextic_iff`: Diophantine irreducibility criteria
  for monic self-reciprocal sextics over `ℤ` and `ℚ`.
-/

@[expose] public section

namespace Polynomial

section JoukowskyRootAndSeparability

/-- Over any commutative ring `R`, if `x * y = 1` and `Q.natDegree ≤ m`, evaluating
`reciprocalLift m Q` at `x` gives `x ^ m * Q.eval (x + y)`. -/
theorem eval_reciprocalLift_of_mul_eq_one {R : Type*} [CommRing R] {m : ℕ} {Q : R[X]}
    (hQ : Q.natDegree ≤ m) {x y : R} (hxy : x * y = 1) :
    (reciprocalLift m Q).eval x = x ^ m * Q.eval (x + y) := by
  rw [reciprocalLift_apply, eval_finsetSum,
    eval_eq_sum_range' (lt_of_le_of_lt hQ (Nat.lt_succ_self m)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hx2 : x ^ 2 + 1 = x * (x + y) := by
    calc x ^ 2 + 1 = x ^ 2 + x * y := by rw [hxy]
      _ = x * (x + y) := by ring
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [hx2, mul_pow]
  calc Q.coeff j * x ^ (m - j) * (x ^ j * (x + y) ^ j)
      = x ^ (m - j + j) * (Q.coeff j * (x + y) ^ j) := by rw [pow_add]; ring
    _ = x ^ m * (Q.coeff j * (x + y) ^ j) := by rw [Nat.sub_add_cancel hj']

/-- Over any field `K`, for `x ≠ 0` and `Q.natDegree ≤ m`,
`(reciprocalLift m Q).eval x = x ^ m * Q.eval (x + x⁻¹)`. -/
theorem eval_reciprocalLift {K : Type*} [Field K] {m : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ m)
    {x : K} (hx : x ≠ 0) : (reciprocalLift m Q).eval x = x ^ m * Q.eval (x + x⁻¹) :=
  eval_reciprocalLift_of_mul_eq_one hQ (mul_inv_cancel₀ hx)

/-- Over any field `K`, for `x ≠ 0` and `Q.natDegree ≤ m`, `(reciprocalLift m Q).IsRoot x` holds
if and only if `Q.IsRoot (x + x⁻¹)`. -/
theorem isRoot_reciprocalLift_iff {K : Type*} [Field K] {m : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ m)
    {x : K} (hx : x ≠ 0) : (reciprocalLift m Q).IsRoot x ↔ Q.IsRoot (x + x⁻¹) := by
  rw [IsRoot.def, IsRoot.def, eval_reciprocalLift hQ hx, mul_eq_zero,
    or_iff_right (pow_ne_zero m hx)]

/-- Root correspondence for `Polynomial.reciprocalLift`: over any field `K`, for `x ≠ 0` and
`Q.natDegree ≤ m`, `x` is a root of `reciprocalLift m Q` if and only if there exists a root `u`
of `Q` such that `x ^ 2 - u * x + 1 = 0`. -/
theorem isRoot_reciprocalLift_iff_exists_root {K : Type*} [Field K] {m : ℕ} {Q : K[X]}
    (hQ : Q.natDegree ≤ m) {x : K} (hx : x ≠ 0) :
    (reciprocalLift m Q).IsRoot x ↔ ∃ u : K, Q.IsRoot u ∧ x ^ 2 - u * x + 1 = 0 := by
  rw [isRoot_reciprocalLift_iff hQ hx]
  refine ⟨fun h ↦ ⟨x + x⁻¹, h, ?_⟩, ?_⟩
  · have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    calc x ^ 2 - (x + x⁻¹) * x + 1 = -(x * x⁻¹) + 1 := by ring
      _ = 0 := by rw [h1]; ring
  · rintro ⟨u, hu, hquad⟩
    have hu_eq : u = x + x⁻¹ := by
      apply mul_right_cancel₀ hx
      rw [add_mul, inv_mul_cancel₀ hx]
      linear_combination -hquad
    rwa [← hu_eq]

/-- Over an algebraically closed field `K`, every `u : K` lifts to a nonzero root `x : K` of
`x ^ 2 - u * x + 1 = 0` satisfying `x + x⁻¹ = u`. -/
theorem exists_joukowsky_preimage {K : Type*} [Field K] [IsAlgClosed K] (u : K) :
    ∃ x : K, x ≠ 0 ∧ x + x⁻¹ = u ∧ x ^ 2 - u * x + 1 = 0 := by
  have hnd : (X ^ 2 - C u * X + 1 : K[X]).natDegree = 2 := by compute_degree!
  have hdeg : (X ^ 2 - C u * X + 1 : K[X]).degree ≠ 0 := fun h0 ↦ by
    have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
  obtain ⟨x, hx_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C u * X + 1 : K[X]) hdeg
  rw [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one] at hx_root
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx_root
  have hsum : x + x⁻¹ = u := by
    apply mul_right_cancel₀ hx0
    rw [add_mul, inv_mul_cancel₀ hx0]
    linear_combination hx_root
  exact ⟨x, hx0, hsum, hx_root⟩

/-- Over an algebraically closed field `K`, for `Q.natDegree ≤ m`, an element `u : K` is a root of
`Q` if and only if there exists `x : K` with `x ≠ 0`, `x ^ 2 - u * x + 1 = 0`, and
`(reciprocalLift m Q).IsRoot x`. -/
theorem isRoot_iff_exists_isRoot_reciprocalLift {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    {Q : K[X]} (hQ : Q.natDegree ≤ m) (u : K) :
    Q.IsRoot u ↔ ∃ x : K, x ≠ 0 ∧ x ^ 2 - u * x + 1 = 0 ∧ (reciprocalLift m Q).IsRoot x := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨x, hx0, hsum, hquad⟩ := exists_joukowsky_preimage u
    exact ⟨x, hx0, hquad, (isRoot_reciprocalLift_iff hQ hx0).mpr (hsum.symm ▸ hu)⟩
  · rintro ⟨x, hx0, hquad, hroot⟩
    exact ((isRoot_reciprocalLift_iff_exists_root hQ hx0).mp hroot).elim fun v ⟨hv, hqv⟩ ↦ by
      have hvu : v = u := mul_right_cancel₀ hx0 (by linear_combination hquad - hqv)
      exact hvu ▸ hv

/-- Logarithmic derivative identity for `Polynomial.reciprocalLift`: over any field `K`, for
`x ≠ 0` and `Q.natDegree ≤ m`, `P = reciprocalLift m Q` satisfies
`x * P'(x) = m * P(x) + x ^ m * (x - x⁻¹) * Q'(x + x⁻¹)`. -/
theorem mul_eval_derivative_reciprocalLift {K : Type*} [Field K] {m : ℕ} {Q : K[X]}
    (hQ : Q.natDegree ≤ m) {x : K} (hx : x ≠ 0) :
    x * (derivative (reciprocalLift m Q)).eval x =
      (m : K) * (reciprocalLift m Q).eval x +
        x ^ m * (x - x⁻¹) * (derivative Q).eval (x + x⁻¹) := by
  induction m generalizing Q with
  | zero =>
    have hQ0 : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
    rw [reciprocalLift_zero_left, derivative_C, eval_zero, mul_zero, Nat.cast_zero, zero_mul,
      zero_add, hQ0, derivative_C, eval_zero, mul_zero]
  | succ m ih =>
    set Q₀ : K[X] := Q.erase (m + 1)
    set c := Q.coeff (m + 1)
    have hQ_eq : Q = Q₀ + C c * X ^ (m + 1) := by
      rw [add_comm, C_mul_X_pow_eq_monomial, monomial_add_erase]
    have hQ₀_deg : Q₀.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [Q₀, coeff_erase]
      split_ifs with hkm
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by omega))
    have hcongr : reciprocalLift m Q = reciprocalLift m Q₀ :=
      reciprocalLift_congr fun j hj ↦ by
        simp only [Q₀, coeff_erase, ite_eq_right (by omega : j ≠ m + 1)]
    have hP_succ : reciprocalLift (m + 1) Q =
        X * reciprocalLift m Q₀ + C c * (X ^ 2 + 1) ^ (m + 1) := by
      rw [reciprocalLift_succ, hcongr]
    have hderiv_pow : derivative ((X ^ 2 + 1 : K[X]) ^ (m + 1)) =
        C ((m + 1 : ℕ) : K) * (X ^ 2 + 1) ^ m * (C 2 * X) := by
      rw [derivative_pow, Nat.add_sub_cancel, derivative_add, derivative_X_pow, derivative_one,
        add_zero]; simp [C_ofNat]
    have hderivP : derivative (reciprocalLift (m + 1) Q) =
        reciprocalLift m Q₀ + X * derivative (reciprocalLift m Q₀) +
          C c * (C ((m + 1 : ℕ) : K) * (X ^ 2 + 1) ^ m * (C 2 * X)) := by
      rw [hP_succ, derivative_add, derivative_mul, derivative_X, one_mul, derivative_C_mul,
        hderiv_pow]
    have hderivQ : derivative Q = derivative Q₀ + C c * (C ((m + 1 : ℕ) : K) * X ^ m) := by
      conv_lhs => rw [hQ_eq]
      rw [derivative_add, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
    have hx2 : x ^ 2 + 1 = x * (x + x⁻¹) := by rw [mul_add, mul_inv_cancel₀ hx]; ring
    have h2x2 : 2 * x ^ 2 = x * (x + x⁻¹) + x * (x - x⁻¹) := by ring
    rw [hderivP, hP_succ, hderivQ]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, Nat.cast_add, Nat.cast_one]
    have hih := ih hQ₀_deg
    set E := (reciprocalLift m Q₀).eval x; set DQ := (derivative Q₀).eval (x + x⁻¹)
    set D := (derivative (reciprocalLift m Q₀)).eval x
    calc x * (E + x * D + c * ((m + 1 : K) * (x ^ 2 + 1) ^ m * (2 * x)))
        = x * E + x * (x * D) + c * (m + 1 : K) * (2 * x ^ 2) * (x ^ 2 + 1) ^ m := by ring
      _ = x * E + x * ((m : K) * E + x ^ m * (x - x⁻¹) * DQ) +
            c * (m + 1 : K) * (x * (x + x⁻¹) + x * (x - x⁻¹)) * (x ^ m * (x + x⁻¹) ^ m) := by
          rw [hih, h2x2, hx2, mul_pow]
      _ = (m + 1 : K) * (x * E + c * (x * (x + x⁻¹)) ^ (m + 1)) +
            x ^ (m + 1) * (x - x⁻¹) * (DQ + c * ((m + 1 : K) * (x + x⁻¹) ^ m)) := by
          rw [mul_pow, pow_succ x, pow_succ (x + x⁻¹)]; ring
      _ = (m + 1 : K) * (x * E + c * (x ^ 2 + 1) ^ (m + 1)) +
            x ^ (m + 1) * (x - x⁻¹) * (DQ + c * ((m + 1 : K) * (x + x⁻¹) ^ m)) := by
          rw [← hx2]

/-- Separability criterion (`Polynomial.Separable`) for `Polynomial.reciprocalLift` over an
algebraically closed field `K`: when `Q.natDegree = m`, `reciprocalLift m Q` is separable if and
only if `Q` is separable, `Q.eval 2 ≠ 0`, and `Q.eval (-2) ≠ 0`. -/
theorem separable_reciprocalLift_iff {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} {Q : K[X]}
    (hQ : Q.natDegree = m) :
    (reciprocalLift m Q).Separable ↔ Q.Separable ∧ Q.eval 2 ≠ 0 ∧ Q.eval (-2) ≠ 0 := by
  by_cases hQ0 : Q = 0
  · subst hQ0; simp only [map_zero, not_separable_zero, false_and]
  set P := reciprocalLift m Q
  have hP0_ne : P.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reciprocalLift_eq_leadingCoeff hQ]
    exact leadingCoeff_ne_zero.mpr hQ0
  rw [separable_def, separable_def,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K P (derivative P),
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K Q (derivative Q)]
  have haeval : ∀ (f : K[X]) (a : K), aeval a f = f.eval a := fun _ _ ↦ by simp
  simp only [haeval]
  constructor
  · intro hsep
    refine ⟨fun u ↦ ?_, ?_, ?_⟩
    · obtain ⟨x, hx0, hsum, _⟩ := exists_joukowsky_preimage u
      by_cases hQu : Q.eval u = 0
      · right
        intro hQ'u
        have hPx : P.eval x = 0 := by rw [eval_reciprocalLift hQ.le hx0, hsum, hQu, mul_zero]
        have hP'x : (derivative P).eval x = 0 := by
          apply mul_left_cancel₀ hx0
          rw [mul_zero, mul_eval_derivative_reciprocalLift hQ.le hx0, hPx, mul_zero, zero_add,
            hsum, hQ'u, mul_zero]
        exact (hsep x).elim (fun h ↦ h hPx) (fun h ↦ h hP'x)
      · exact Or.inl hQu
    · intro hQ2
      have h10 : (1 : K) ≠ 0 := one_ne_zero
      have hP1 : P.eval 1 = 0 := by
        rw [eval_reciprocalLift hQ.le h10, inv_one, one_add_one_eq_two, hQ2, mul_zero]
      have hP'1 : (derivative P).eval 1 = 0 := by
        have h := mul_eval_derivative_reciprocalLift hQ.le h10
        rwa [one_mul, hP1, mul_zero, zero_add, inv_one, sub_self, mul_zero, zero_mul] at h
      exact (hsep 1).elim (fun h ↦ h hP1) (fun h ↦ h hP'1)
    · intro hQm2
      have hm10 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hm2 : (-1 : K) + (-1)⁻¹ = -2 := by rw [inv_neg, inv_one]; ring
      have hPm1 : P.eval (-1) = 0 := by rw [eval_reciprocalLift hQ.le hm10, hm2, hQm2, mul_zero]
      have hP'm1 : (derivative P).eval (-1) = 0 := by
        apply mul_left_cancel₀ hm10
        rw [mul_zero, mul_eval_derivative_reciprocalLift hQ.le hm10, hPm1, mul_zero, zero_add,
          inv_neg, inv_one, sub_self, mul_zero, zero_mul]
      exact (hsep (-1)).elim (fun h ↦ h hPm1) (fun h ↦ h hP'm1)
  · rintro ⟨hQsep, hQ2, hQm2⟩ x
    by_cases hx0 : x = 0
    · subst hx0; exact Or.inl hP0_ne
    by_cases hPx : P.eval x = 0
    · right
      intro hP'x
      have hQu : Q.eval (x + x⁻¹) = 0 := (isRoot_reciprocalLift_iff hQ.le hx0).mp hPx
      have hprod := mul_eval_derivative_reciprocalLift hQ.le hx0
      rw [hP'x, mul_zero, hPx, mul_zero, zero_add] at hprod
      rcases mul_eq_zero.mp hprod.symm with hpow_sub | hQ'u
      · have hsub : x - x⁻¹ = 0 := (mul_eq_zero.mp hpow_sub).resolve_left (pow_ne_zero m hx0)
        have hx2_eq : x ^ 2 = 1 := by
          apply mul_right_cancel₀ hx0
          have hxx := mul_inv_cancel₀ hx0
          calc x ^ 2 * x = x * (x * (x - x⁻¹) + x * x⁻¹) := by ring
            _ = 1 * x := by rw [hsub, mul_zero, zero_add, hxx]; ring
        rcases sq_eq_one_iff.mp hx2_eq with rfl | rfl
        · rw [inv_one, one_add_one_eq_two] at hQu; exact hQ2 hQu
        · have hm2 : (-1 : K) + (-1)⁻¹ = -2 := by rw [inv_neg, inv_one]; ring
          rw [hm2] at hQu; exact hQm2 hQu
      · exact (hQsep (x + x⁻¹)).elim (fun h ↦ h hQu) (fun h ↦ h hQ'u)
    · exact Or.inl hPx

end JoukowskyRootAndSeparability

section MonicReciprocalIrreducibility

private lemma int_eq_one_or_neg_one_of_mul_eq_one {a b : ℤ} (h : a * b = 1) : a = 1 ∨ a = -1 :=
  Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨b, h⟩)

/-- A monic polynomial `Q : ℤ[X]` of degree `2` or `3` is irreducible over `ℤ` if and only if no
integer divisor `r ∣ Q.coeff 0` is a root of `Q`. -/
theorem Monic.irreducible_int_iff_of_natDegree_eq_two_or_three {Q : ℤ[X]} (hmon : Q.Monic)
    (hdeg : Q.natDegree = 2 ∨ Q.natDegree = 3) :
    Irreducible Q ↔ ∀ r : ℤ, r ∣ Q.coeff 0 → Q.eval r ≠ 0 := by
  constructor
  · intro hirr r _ hr0
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hr0
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hirr.ne_zero)
    have hdeg_eq : Q.natDegree = 1 + g.natDegree := by
      rw [hg, (monic_X_sub_C r).natDegree_mul' hg0, natDegree_X_sub_C]
    rcases hirr.isUnit_or_isUnit hg with hu1 | hu2
    · have := natDegree_eq_zero_of_isUnit hu1; rw [natDegree_X_sub_C] at this; omega
    · have := natDegree_eq_zero_of_isUnit hu2; rcases hdeg with hd | hd <;> omega
  · intro hno_root
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun q hq ↦ ?_
    · rw [hmon.natDegree_map, Finset.mem_Icc]; rcases hdeg with hd | hd <;> omega
    · have haeval : aeval q Q = 0 := by rwa [aeval_def, ← eval_map]
      obtain ⟨r, rfl⟩ := isInteger_of_is_root_of_monic hmon haeval
      have hr0 : Q.eval r = 0 := by simpa [aeval_def] using haeval
      obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hr0
      have hdvd : r ∣ Q.coeff 0 := by
        refine ⟨-g.coeff 0, ?_⟩
        have hc0 := congr_arg (fun f ↦ f.coeff 0) hg
        simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hc0
        linarith
      exact hno_root r hdvd hr0

/-- A monic quadratic `Q : ℤ[X]` is irreducible over `ℤ` if and only if
`∀ r : ℤ, r ∣ Q.coeff 0 → Q.eval r ≠ 0`. -/
theorem Monic.irreducible_quadratic_int_iff {Q : ℤ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = 2) :
    Irreducible Q ↔ ∀ r : ℤ, r ∣ Q.coeff 0 → Q.eval r ≠ 0 :=
  hmon.irreducible_int_iff_of_natDegree_eq_two_or_three (Or.inl hdeg)

/-- A monic cubic `Q : ℤ[X]` is irreducible over `ℤ` if and only if
`∀ r : ℤ, r ∣ Q.coeff 0 → Q.eval r ≠ 0`. -/
theorem Monic.irreducible_cubic_int_iff {Q : ℤ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = 3) :
    Irreducible Q ↔ ∀ r : ℤ, r ∣ Q.coeff 0 → Q.eval r ≠ 0 :=
  hmon.irreducible_int_iff_of_natDegree_eq_two_or_three (Or.inr hdeg)

/-- By Gauss's lemma, a monic integer polynomial `P : ℤ[X]` is irreducible over `ℤ` if and only if
its cast in `ℚ[X]` is irreducible over `ℚ`. -/
theorem Monic.irreducible_int_iff_map_rat {P : ℤ[X]} (hmon : P.Monic) :
    Irreducible P ↔ Irreducible (P.map (Int.castRingHom ℚ)) :=
  IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive

private lemma natDegree_C_coeff_zero_mul_reverse {R : Type*} [Semiring R] [NoZeroDivisors R]
    {f : R[X]} (hf0 : f.coeff 0 ≠ 0) : (C (f.coeff 0) * f.reverse).natDegree = f.natDegree := by
  have hf_ne : f ≠ 0 := fun h ↦ hf0 (by rw [h, coeff_zero])
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hf0)
  rw [natDegree_mul (C_ne_zero.mpr hf0) (mt reverse_eq_zero.mp hf_ne), natDegree_C, zero_add,
    reverse_natDegree, htrail, Nat.sub_zero]

private lemma monic_C_coeff_zero_mul_reverse {R : Type*} [Semiring R] [NoZeroDivisors R] {f : R[X]}
    (hf0 : f.coeff 0 * f.coeff 0 = 1) : (C (f.coeff 0) * f.reverse).Monic := by
  nontriviality R
  have hf0_ne : f.coeff 0 ≠ 0 := fun h ↦ zero_ne_one (by rw [h, zero_mul] at hf0; exact hf0)
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hf0_ne)
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff, trailingCoeff, htrail, hf0]

private lemma coeff_zero_eq_one_or_neg_one_of_mul_reverse_eq {m : ℕ} {Q f : ℤ[X]}
    (hmon : Q.Monic) (hQ : Q.natDegree = m) (hf_mon : f.Monic)
    (hfact : C (f.coeff 0) * (f * f.reverse) = reciprocalLift m Q) :
    f.coeff 0 = 1 ∨ f.coeff 0 = -1 := by
  have hc0 := congr_arg (fun p ↦ p.coeff 0) hfact
  rw [coeff_zero_reciprocalLift_eq_leadingCoeff hQ, hmon.leadingCoeff, mul_coeff_zero,
    mul_coeff_zero, coeff_C_zero, coeff_zero_reverse, hf_mon.leadingCoeff, mul_one] at hc0
  exact int_eq_one_or_neg_one_of_mul_eq_one hc0

/-- Reciprocal norm factorization dichotomy for monic even-degree self-reciprocal integer
polynomials: for `1 ≤ m` and a monic irreducible polynomial `Q : ℤ[X]` of degree `m`,
`reciprocalLift m Q` is irreducible over `ℤ` if and only if there is no monic degree-`m` polynomial
`f : ℤ[X]` satisfying `C (f.coeff 0) * (f * f.reverse) = reciprocalLift m Q`. -/
theorem irreducible_reciprocalLift_int_iff {m : ℕ} (hm : 1 ≤ m) {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = m) (hirr : Irreducible Q) :
    Irreducible (reciprocalLift m Q) ↔
      ¬ ∃ f : ℤ[X], f.Monic ∧ f.natDegree = m ∧
        C (f.coeff 0) * (f * f.reverse) = reciprocalLift m Q := by
  set P := reciprocalLift m Q
  have hP_mon : P.Monic := monic_reciprocalLift hmon hQ
  have hP_deg : P.natDegree = 2 * m := natDegree_reciprocalLift hQ
  have hP_sr : P.IsSelfReciprocal := isSelfReciprocal_reciprocalLift hQ
  have hP_c0 : P.coeff 0 = 1 := by
    rw [coeff_zero_reciprocalLift_eq_leadingCoeff hQ, hmon.leadingCoeff]
  have hP_not_unit : ¬ IsUnit P := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
  constructor
  · rintro hP_irr ⟨f, hf_mon, hf_deg, hfact⟩
    have hf0_pm : f.coeff 0 = 1 ∨ f.coeff 0 = -1 :=
      coeff_zero_eq_one_or_neg_one_of_mul_reverse_eq hmon hQ hf_mon hfact
    have hf0_ne : f.coeff 0 ≠ 0 := by rcases hf0_pm with h | h <;> omega
    have hCrev_deg : (C (f.coeff 0) * f.reverse).natDegree = f.natDegree :=
      natDegree_C_coeff_zero_mul_reverse hf0_ne
    have hmul : P = f * (C (f.coeff 0) * f.reverse) := by rw [← hfact]; ring
    rcases hP_irr.isUnit_or_isUnit hmul with hu1 | hu2
    · have := natDegree_eq_zero_of_isUnit hu1; omega
    · have := natDegree_eq_zero_of_isUnit hu2; omega
  · intro hno_norm
    refine ⟨hP_not_unit, fun g₀ h₀ hgh₀ ↦ ?_⟩
    by_contra hnot_unit
    obtain ⟨hg₀_nu, hh₀_nu⟩ := not_or.mp hnot_unit
    have hlc_prod : g₀.leadingCoeff * h₀.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hgh₀, hP_mon.leadingCoeff]
    set s := g₀.leadingCoeff
    set g := C s * g₀
    set h := C s * h₀
    have hs2 : s * s = 1 := by
      rcases int_eq_one_or_neg_one_of_mul_eq_one hlc_prod with hs | hs <;> simp [s, hs]
    have hg_mon : g.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, hs2]
    have hh_mon : h.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc_prod]
    have hgh : P = g * h := by
      calc P = C (s * s) * (g₀ * h₀) := by rw [hs2, C_1, one_mul, hgh₀]
        _ = g * h := by simp only [g, h, C_mul]; ring
    have hpos_of_mon : ∀ {u u₀ : ℤ[X]}, u = C s * u₀ → u.Monic → ¬ IsUnit u₀ →
        1 ≤ u.natDegree := by
      intro u u₀ hu_eq hu_mon hu₀_nu
      by_contra hlt
      have hd0 : u.natDegree = 0 := by omega
      have hc0 : u.coeff 0 = 1 := by have hlc := hu_mon.leadingCoeff; rwa [leadingCoeff, hd0] at hlc
      have hu1 : C s * u₀ = 1 := by rw [← hu_eq, eq_C_of_natDegree_eq_zero hd0, hc0, C_1]
      exact hu₀_nu (isUnit_iff_exists_inv'.mpr ⟨C s, hu1⟩)
    have hg_deg_pos : 1 ≤ g.natDegree := hpos_of_mon rfl hg_mon hg₀_nu
    have hh_deg_pos : 1 ≤ h.natDegree := hpos_of_mon rfl hh_mon hh₀_nu
    set k := g.natDegree
    set l := h.natDegree
    have hkl : k + l = 2 * m := by
      rw [← natDegree_mul hg_mon.ne_zero hh_mon.ne_zero, ← hgh, hP_deg]
    have hc0_gh : g.coeff 0 * h.coeff 0 = 1 := by rw [← mul_coeff_zero, ← hgh, hP_c0]
    have hg0_pm : g.coeff 0 = 1 ∨ g.coeff 0 = -1 := int_eq_one_or_neg_one_of_mul_eq_one hc0_gh
    have hh0_pm : h.coeff 0 = 1 ∨ h.coeff 0 = -1 :=
      int_eq_one_or_neg_one_of_mul_eq_one (mul_comm (g.coeff 0) (h.coeff 0) ▸ hc0_gh)
    have hg0_ne : g.coeff 0 ≠ 0 := by rcases hg0_pm with h0 | h0 <;> omega
    have hh0_ne : h.coeff 0 ≠ 0 := by rcases hh0_pm with h0 | h0 <;> omega
    have hg0_sq : g.coeff 0 * g.coeff 0 = 1 := by rcases hg0_pm with h0 | h0 <;> rw [h0] <;> rfl
    have hh0_sq : h.coeff 0 * h.coeff 0 = 1 := by rcases hh0_pm with h0 | h0 <;> rw [h0] <;> rfl
    have hg_star_mon : (C (g.coeff 0) * g.reverse).Monic := monic_C_coeff_zero_mul_reverse hg0_sq
    have hh_star_mon : (C (h.coeff 0) * h.reverse).Monic := monic_C_coeff_zero_mul_reverse hh0_sq
    have hg_star_deg : (C (g.coeff 0) * g.reverse).natDegree = g.natDegree :=
      natDegree_C_coeff_zero_mul_reverse hg0_ne
    have hh_star_deg : (C (h.coeff 0) * h.reverse).natDegree = h.natDegree :=
      natDegree_C_coeff_zero_mul_reverse hh0_ne
    have hgg_sr : (C (g.coeff 0) * (g * g.reverse)).IsSelfReciprocal :=
      (isSelfReciprocal_C (g.coeff 0)).mul (isSelfReciprocal_mul_reverse hg0_ne)
    have hhh_sr : (C (h.coeff 0) * (h * h.reverse)).IsSelfReciprocal :=
      (isSelfReciprocal_C (h.coeff 0)).mul (isSelfReciprocal_mul_reverse hh0_ne)
    set G := C (g.coeff 0) * (g * g.reverse) with hG_def
    set H := C (h.coeff 0) * (h * h.reverse)
    have hG_eq : G = g * (C (g.coeff 0) * g.reverse) := by simp only [G]; ring
    have hH_eq : H = h * (C (h.coeff 0) * h.reverse) := by simp only [H]; ring
    have hG_mon : G.Monic := hG_eq ▸ hg_mon.mul hg_star_mon
    have hH_mon : H.Monic := hH_eq ▸ hh_mon.mul hh_star_mon
    have hG_deg : G.natDegree = 2 * k := by
      rw [hG_eq, natDegree_mul hg_mon.ne_zero hg_star_mon.ne_zero, hg_star_deg, two_mul]
    have hH_deg : H.natDegree = 2 * l := by
      rw [hH_eq, natDegree_mul hh_mon.ne_zero hh_star_mon.ne_zero, hh_star_deg, two_mul]
    have hGH : G * H = P ^ 2 := by
      have hPrev : g.reverse * h.reverse = P := by
        rw [← reverse_mul_of_domain, ← hgh, hP_sr.reverse_eq]
      calc G * H = C (g.coeff 0 * h.coeff 0) * (g * h) * (g.reverse * h.reverse) := by
            simp only [G, H, C_mul]; ring
        _ = P ^ 2 := by rw [hc0_gh, C_1, one_mul, ← hgh, hPrev, sq]
    set A := reciprocalTrace k G; set B := reciprocalTrace l H
    have hA_deg : A.natDegree = k := natDegree_reciprocalTrace hG_deg
    have hB_deg : B.natDegree = l := natDegree_reciprocalTrace hH_deg
    have hA_mon : A.Monic := monic_reciprocalTrace hG_mon hG_deg
    have hB_mon : B.Monic := monic_reciprocalTrace hH_mon hH_deg
    have hGA : reciprocalLift k A = G := reciprocalLift_reciprocalTrace hgg_sr hG_deg
    have hHB : reciprocalLift l B = H := reciprocalLift_reciprocalTrace hhh_sr hH_deg
    have hAB_lift : reciprocalLift (2 * m) (A * B) = reciprocalLift (2 * m) (Q ^ 2) := by
      calc reciprocalLift (2 * m) (A * B)
          = reciprocalLift (k + l) (A * B) := by rw [hkl]
        _ = P ^ 2 := by rw [reciprocalLift_mul hA_deg.le hB_deg.le, hGA, hHB, hGH]
        _ = reciprocalLift (2 * m) (Q ^ 2) := (reciprocalLift_pow hQ.le 2).symm
    have hAB_deg : (A * B).natDegree ≤ 2 * m := by
      rw [natDegree_mul hA_mon.ne_zero hB_mon.ne_zero, hA_deg, hB_deg, hkl]
    have hQ2_deg : (Q ^ 2).natDegree ≤ 2 * m := by rw [hmon.natDegree_pow, hQ, mul_comm]
    have hAB_eq : A * B = Q ^ 2 := by
      have := congr_arg (reciprocalTrace (2 * m)) hAB_lift
      rwa [reciprocalTrace_reciprocalLift hAB_deg, reciprocalTrace_reciprocalLift hQ2_deg] at this
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    obtain ⟨i, hi_le, hassoc⟩ := (dvd_prime_pow hQ_prime 2).mp ⟨B, hAB_eq.symm⟩
    have hA_eq_pow : A = Q ^ i := eq_of_monic_of_associated hA_mon (hmon.pow i) hassoc
    have hi_eq_one : i = 1 := by
      have hki : k = i * m := by rw [← hA_deg, hA_eq_pow, hmon.natDegree_pow, hQ]
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl <;> omega
    subst hi_eq_one
    rw [pow_one] at hA_eq_pow
    have hkm : k = m := by rw [← hA_deg, hA_eq_pow, hQ]
    exact hno_norm ⟨g, hg_mon, hkm, by rw [← hG_def, ← hGA, hkm, hA_eq_pow]⟩

/-- Over `ℚ`, for `1 ≤ m` and monic irreducible `Q : ℤ[X]` of degree `m`, the rational cast of
`reciprocalLift m Q` is irreducible over `ℚ` if and only if no monic degree-`m` polynomial
`f : ℤ[X]` satisfies `C (f.coeff 0) * (f * f.reverse) = reciprocalLift m Q`. -/
theorem irreducible_map_rat_reciprocalLift_iff {m : ℕ} (hm : 1 ≤ m) {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = m) (hirr : Irreducible Q) :
    Irreducible ((reciprocalLift m Q).map (Int.castRingHom ℚ)) ↔
      ¬ ∃ f : ℤ[X], f.Monic ∧ f.natDegree = m ∧
        C (f.coeff 0) * (f * f.reverse) = reciprocalLift m Q :=
  (monic_reciprocalLift hmon hQ).irreducible_int_iff_map_rat.symm.trans
    (irreducible_reciprocalLift_int_iff hm hmon hQ hirr)

private lemma eq_quad_of_monic_natDegree_two {f : ℤ[X]} (hmon : f.Monic) (hdeg : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have hc2 : f.coeff 2 = 1 := by rw [← hdeg, ← leadingCoeff, hmon.leadingCoeff]
  have hrhs_deg : (X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) : ℤ[X]).natDegree = 2 := by
    compute_degree!
  ext (_ | _ | _ | k)
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [hc2, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma eq_cubic_of_monic_natDegree_three {f : ℤ[X]} (hmon : f.Monic)
    (hdeg : f.natDegree = 3) :
    f = X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have hc3 : f.coeff 3 = 1 := by rw [← hdeg, ← leadingCoeff, hmon.leadingCoeff]
  have hrhs_deg : (X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X +
      C (f.coeff 0) : ℤ[X]).natDegree = 3 := by compute_degree!
  ext (_ | _ | _ | _ | k)
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [hc3, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma C_neg_one_mul_quad_reverse (b : ℤ) :
    C (-1 : ℤ) * ((X ^ 2 + C b * X - 1) * (X ^ 2 + C b * X - 1).reverse) =
      X ^ 4 - C (b ^ 2 + 2) * X ^ 2 + 1 := by
  have hdeg : (X ^ 2 + C b * X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hrev : (X ^ 2 + C b * X - 1 : ℤ[X]).reverse = -X ^ 2 + C b * X + 1 := by
    rw [reverse, hdeg]
    conv_lhs => rw [← pow_one X]
    simp only [reflect_sub, reflect_add, reflect_C_mul, reflect_monomial, reflect_one,
      revAt_le (by decide : 1 ≤ 2)]
    norm_num; ring
  rw [hrev]; simp only [C_neg, C_1, C_add, C_pow, C_ofNat]; ring

/-- Irreducibility criterion for a monic self-reciprocal quartic lifted via
`Polynomial.reciprocalLift` at `m = 2` over `ℤ`: when `Q : ℤ[X]` is monic irreducible of degree
`2`, `reciprocalLift 2 Q` is irreducible over `ℤ` if and only if it does not factor as
`C d * (f * f.reverse)` for `f = X ^ 2 + C b * X + C d` (`b : ℤ`, `d ∈ {1, -1}`). -/
theorem irreducible_reciprocalLift_two_int_iff {Q : ℤ[X]} (hmon : Q.Monic) (hQ : Q.natDegree = 2)
    (hirr : Irreducible Q) :
    Irreducible (reciprocalLift 2 Q) ↔
      ¬ ∃ (b d : ℤ), (d = 1 ∨ d = -1) ∧
        C d * ((X ^ 2 + C b * X + C d) * (X ^ 2 + C b * X + C d).reverse) =
          reciprocalLift 2 Q := by
  rw [irreducible_reciprocalLift_int_iff (by decide : 1 ≤ 2) hmon hQ hirr]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, hf_mon, hf_deg, hfact⟩
    have hd_pm : f.coeff 0 = 1 ∨ f.coeff 0 = -1 :=
      coeff_zero_eq_one_or_neg_one_of_mul_reverse_eq hmon hQ hf_mon hfact
    refine ⟨f.coeff 1, f.coeff 0, hd_pm, ?_⟩
    rwa [← eq_quad_of_monic_natDegree_two hf_mon hf_deg]
  · rintro ⟨b, d, _, hfact⟩
    have hf_deg : (X ^ 2 + C b * X + C d : ℤ[X]).natDegree = 2 := by compute_degree!
    set f : ℤ[X] := X ^ 2 + C b * X + C d
    have hc2 : f.coeff 2 = 1 := by
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have hc0 : f.coeff 0 = d := by
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    exact ⟨f, by rw [Monic, leadingCoeff, hf_deg, hc2], hf_deg, hc0.symm ▸ hfact⟩

/-- Explicit coefficient criterion for irreducibility of a monic self-reciprocal quartic lifted
via `Polynomial.reciprocalLift` over `ℤ`: for monic irreducible quadratic `Q : ℤ[X]`,
`reciprocalLift 2 Q` is irreducible if and only if there is no `b : ℤ` such that `Q.coeff 1 = 0`
and `Q.coeff 0 = -(b ^ 2 + 4)`. -/
theorem irreducible_reciprocalLift_two_int_iff_coeff {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = 2) (hirr : Irreducible Q) :
    Irreducible (reciprocalLift 2 Q) ↔
      ¬ ∃ b : ℤ, Q.coeff 1 = 0 ∧ Q.coeff 0 = -(b ^ 2 + 4) := by
  rw [irreducible_reciprocalLift_two_int_iff hmon hQ hirr]
  have hQc2 : Q.coeff 2 = 1 := by rw [← hQ, ← leadingCoeff, hmon.leadingCoeff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨b, d, hd_pm, hfact⟩
    rcases hd_pm with rfl | rfl
    · exfalso
      set L : ℤ[X] := X + C b
      have hL_deg : L.natDegree = 1 := natDegree_X_add_C b
      have hLiftL : reciprocalLift 1 L = X ^ 2 + C b * X + 1 := by
        rw [reciprocalLift_one]
        have hc1 : L.coeff 1 = 1 := by simp only [L, coeff_add, coeff_X, coeff_C]; norm_num
        have hc0 : L.coeff 0 = b := by simp only [L, coeff_add, coeff_X, coeff_C]; norm_num
        rw [hc1, hc0, C_1]; ring
      have hsr : (X ^ 2 + C b * X + 1 : ℤ[X]).reverse = X ^ 2 + C b * X + 1 :=
        hLiftL ▸ (isSelfReciprocal_reciprocalLift hL_deg).reverse_eq
      rw [C_1, one_mul, hsr, ← sq, ← hLiftL, ← reciprocalLift_pow hL_deg.le 2] at hfact
      have hL2_deg : (L ^ 2).natDegree ≤ 2 := by rw [(monic_X_add_C b).natDegree_pow, hL_deg]
      have hQ_eq : L ^ 2 = Q := by
        have htr := congr_arg (reciprocalTrace 2) hfact
        rwa [reciprocalTrace_reciprocalLift hL2_deg, reciprocalTrace_reciprocalLift hQ.le] at htr
      rw [sq] at hQ_eq
      rcases hirr.isUnit_or_isUnit hQ_eq.symm with hu | hu <;>
        exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
    · have hsub : X ^ 2 + C b * X + C (-1 : ℤ) = X ^ 2 + C b * X - 1 := by simp [sub_eq_add_neg]
      rw [hsub, C_neg_one_mul_quad_reverse, reciprocalLift_two, hQc2, mul_one] at hfact
      have hc3 := congr_arg (·.coeff 3) hfact; have hc2 := congr_arg (·.coeff 2) hfact
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one]
        at hc3 hc2
      norm_num at hc3 hc2
      exact ⟨b, by linarith, by linarith⟩
  · rintro ⟨b, hq1, hq0⟩
    refine ⟨b, -1, Or.inr rfl, ?_⟩
    have hsub : X ^ 2 + C b * X + C (-1 : ℤ) = X ^ 2 + C b * X - 1 := by simp [sub_eq_add_neg]
    rw [hsub, C_neg_one_mul_quad_reverse, reciprocalLift_two, hQc2, hq1, hq0]
    simp only [C_1, C_0, C_neg, C_add, C_pow, C_mul, C_ofNat]; ring

/-- Explicit integer-coefficient criterion for irreducibility over `ℚ` of the rational cast of a
monic self-reciprocal quartic lifted via `Polynomial.reciprocalLift`: for a monic irreducible
quadratic `Q : ℤ[X]`, `(reciprocalLift 2 Q).map (Int.castRingHom ℚ)` is irreducible over `ℚ` if and
only if there is no `b : ℤ` such that `Q.coeff 1 = 0` and `Q.coeff 0 = -(b ^ 2 + 4)`. -/
theorem irreducible_map_rat_reciprocalLift_two_iff_coeff {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = 2) (hirr : Irreducible Q) :
    Irreducible ((reciprocalLift 2 Q).map (Int.castRingHom ℚ)) ↔
      ¬ ∃ b : ℤ, Q.coeff 1 = 0 ∧ Q.coeff 0 = -(b ^ 2 + 4) :=
  (monic_reciprocalLift hmon hQ).irreducible_int_iff_map_rat.symm.trans
    (irreducible_reciprocalLift_two_int_iff_coeff hmon hQ hirr)

private lemma C_mul_cubic_reverse (b c d : ℤ) (hd : d = 1 ∨ d = -1) :
    C d * ((X ^ 3 + C b * X ^ 2 + C c * X + C d) *
        (X ^ 3 + C b * X ^ 2 + C c * X + C d).reverse) =
      X ^ 6 + C (b + d * c) * X ^ 5 + C (d * b * c + d * b + c) * X ^ 4 +
        C (d * (b ^ 2 + c ^ 2 + 2)) * X ^ 3 + C (d * b * c + d * b + c) * X ^ 2 +
        C (b + d * c) * X + 1 := by
  have hf_deg : (X ^ 3 + C b * X ^ 2 + C c * X + C d : ℤ[X]).natDegree = 3 := by
    compute_degree!
  have hXc : C c * (X : ℤ[X]) = C c * X ^ 1 := by rw [pow_one]
  have hrev : (X ^ 3 + C b * X ^ 2 + C c * X + C d : ℤ[X]).reverse =
      C d * X ^ 3 + C c * X ^ 2 + C b * X + 1 := by
    rw [reverse, hf_deg]
    conv_lhs => rw [hXc]
    simp only [reflect_add, reflect_C_mul, reflect_monomial, reflect_C,
      revAt_le (by decide : 3 ≤ 3), revAt_le (by decide : 2 ≤ 3), revAt_le (by decide : 1 ≤ 3)]
    norm_num; ring
  rw [hrev]
  rcases hd with rfl | rfl <;>
    · simp only [C_1, C_neg, C_add, C_mul, C_pow, C_ofNat]; ring

/-- Irreducibility criterion for a monic self-reciprocal sextic lifted via
`Polynomial.reciprocalLift` at `m = 3` over `ℤ`: when `Q : ℤ[X]` is monic irreducible of degree
`3`, `reciprocalLift 3 Q` is irreducible over `ℤ` if and only if there are no `b, c, d : ℤ` with
`d ∈ {1, -1}` such that `C d * (f * f.reverse) = reciprocalLift 3 Q` for
`f = X ^ 3 + C b * X ^ 2 + C c * X + C d`. -/
theorem irreducible_reciprocalLift_three_int_iff {Q : ℤ[X]} (hmon : Q.Monic) (hQ : Q.natDegree = 3)
    (hirr : Irreducible Q) :
    Irreducible (reciprocalLift 3 Q) ↔
      ¬ ∃ (b c d : ℤ), (d = 1 ∨ d = -1) ∧
        C d * ((X ^ 3 + C b * X ^ 2 + C c * X + C d) *
          (X ^ 3 + C b * X ^ 2 + C c * X + C d).reverse) = reciprocalLift 3 Q := by
  rw [irreducible_reciprocalLift_int_iff (by decide : 1 ≤ 3) hmon hQ hirr]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, hf_mon, hf_deg, hfact⟩
    have hd_pm : f.coeff 0 = 1 ∨ f.coeff 0 = -1 :=
      coeff_zero_eq_one_or_neg_one_of_mul_reverse_eq hmon hQ hf_mon hfact
    exact ⟨f.coeff 2, f.coeff 1, f.coeff 0, hd_pm,
      eq_cubic_of_monic_natDegree_three hf_mon hf_deg ▸ hfact⟩
  · rintro ⟨b, c, d, _, hfact⟩
    have hf_deg : (X ^ 3 + C b * X ^ 2 + C c * X + C d : ℤ[X]).natDegree = 3 := by compute_degree!
    set f : ℤ[X] := X ^ 3 + C b * X ^ 2 + C c * X + C d
    have hc3 : f.coeff 3 = 1 := by
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have hc0 : f.coeff 0 = d := by
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    exact ⟨f, by rw [Monic, leadingCoeff, hf_deg, hc3], hf_deg, hc0.symm ▸ hfact⟩

/-- Explicit integer-coefficient Diophantine criterion for irreducibility of a monic
self-reciprocal sextic lifted via `Polynomial.reciprocalLift` over `ℤ`: when `Q : ℤ[X]` is monic
irreducible of degree `3`, `P = reciprocalLift 3 Q` is irreducible over `ℤ` if and only if there
are no `b, c, d : ℤ` with `d ∈ {1, -1}` satisfying `b + d * c = P.coeff 5`,
`d * b * c + d * b + c = P.coeff 4`, and `d * (b ^ 2 + c ^ 2 + 2) = P.coeff 3`. -/
theorem irreducible_reciprocalLift_three_int_iff_coeff {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = 3) (hirr : Irreducible Q) :
    Irreducible (reciprocalLift 3 Q) ↔
      ¬ ∃ (b c d : ℤ), (d = 1 ∨ d = -1) ∧
        b + d * c = (reciprocalLift 3 Q).coeff 5 ∧
        d * b * c + d * b + c = (reciprocalLift 3 Q).coeff 4 ∧
        d * (b ^ 2 + c ^ 2 + 2) = (reciprocalLift 3 Q).coeff 3 := by
  rw [irreducible_reciprocalLift_three_int_iff hmon hQ hirr]
  have hQc3 : Q.coeff 3 = 1 := by rw [← hQ, ← leadingCoeff, hmon.leadingCoeff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨b, c, d, hd_pm, hfact⟩
    have hc5 := congr_arg (·.coeff 5) hfact; have hc4 := congr_arg (·.coeff 4) hfact
    have hc3 := congr_arg (·.coeff 3) hfact
    rw [C_mul_cubic_reverse b c d hd_pm] at hc5 hc4 hc3
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one] at hc5 hc4 hc3
    norm_num at hc5 hc4 hc3
    exact ⟨b, c, d, hd_pm, by linarith, by linarith, by linarith⟩
  · rintro ⟨b, c, d, hd_pm, h5, h4, h3⟩
    refine ⟨b, c, d, hd_pm, ?_⟩
    rw [C_mul_cubic_reverse b c d hd_pm, h5, h4, h3]
    have hP5 : (reciprocalLift 3 Q).coeff 5 = Q.coeff 2 := by
      rw [reciprocalLift_three]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have hP4 : (reciprocalLift 3 Q).coeff 4 = Q.coeff 1 + 3 := by
      rw [reciprocalLift_three]
      simp only [hQc3, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have hP3 : (reciprocalLift 3 Q).coeff 3 = Q.coeff 0 + 2 * Q.coeff 2 := by
      rw [reciprocalLift_three]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    rw [hP5, hP4, hP3, reciprocalLift_three, hQc3]
    simp only [C_1, C_add, C_mul, C_ofNat]; ring

/-- Explicit integer-coefficient Diophantine criterion for irreducibility over `ℚ` of the rational
cast of a monic self-reciprocal sextic lifted via `Polynomial.reciprocalLift`. -/
theorem irreducible_map_rat_reciprocalLift_three_iff_coeff {Q : ℤ[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = 3) (hirr : Irreducible Q) :
    Irreducible ((reciprocalLift 3 Q).map (Int.castRingHom ℚ)) ↔
      ¬ ∃ (b c d : ℤ), (d = 1 ∨ d = -1) ∧ b + d * c = (reciprocalLift 3 Q).coeff 5 ∧
        d * b * c + d * b + c = (reciprocalLift 3 Q).coeff 4 ∧
        d * (b ^ 2 + c ^ 2 + 2) = (reciprocalLift 3 Q).coeff 3 :=
  (monic_reciprocalLift hmon hQ).irreducible_int_iff_map_rat.symm.trans
    (irreducible_reciprocalLift_three_int_iff_coeff hmon hQ hirr)

/-- Direct irreducibility criterion for a monic self-reciprocal quartic `P : ℤ[X]` with irreducible
trace polynomial `reciprocalTrace 2 P`: `P` is irreducible over `ℤ` if and only if there is no
`b : ℤ` with `P.coeff 3 = 0` and `P.coeff 2 = -(b ^ 2 + 2)`. -/
theorem IsSelfReciprocal.irreducible_quartic_int_iff {P : ℤ[X]} (hP : P.IsSelfReciprocal)
    (hmon : P.Monic) (hdeg : P.natDegree = 4) (hirr : Irreducible (reciprocalTrace 2 P)) :
    Irreducible P ↔ ¬ ∃ b : ℤ, P.coeff 3 = 0 ∧ P.coeff 2 = -(b ^ 2 + 2) := by
  have hP4 : P.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hmon.leadingCoeff]
  conv_lhs => rw [← reciprocalLift_reciprocalTrace (m := 2) hP hdeg]
  rw [irreducible_reciprocalLift_two_int_iff_coeff (monic_reciprocalTrace (m := 2) hmon hdeg)
    (natDegree_reciprocalTrace (m := 2) hdeg) hirr, reciprocalTrace_two]
  have hc1 : (C (P.coeff 4) * X ^ 2 + C (P.coeff 3) * X +
      C (P.coeff 2 - 2 * P.coeff 4)).coeff 1 = P.coeff 3 := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc0 : (C (P.coeff 4) * X ^ 2 + C (P.coeff 3) * X +
      C (P.coeff 2 - 2 * P.coeff 4)).coeff 0 = P.coeff 2 - 2 := by
    simp only [hP4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hc1, hc0]
  exact not_congr (exists_congr fun b ↦ and_congr_right fun _ ↦ by omega)

/-- Direct irreducibility criterion over `ℚ` for a monic self-reciprocal quartic `P : ℤ[X]` whose
trace polynomial `reciprocalTrace 2 P` is irreducible: `P.map (Int.castRingHom ℚ)` is irreducible
over `ℚ` if and only if there is no `b : ℤ` with `P.coeff 3 = 0` and `P.coeff 2 = -(b ^ 2 + 2)`. -/
theorem IsSelfReciprocal.irreducible_map_rat_quartic_iff {P : ℤ[X]} (hP : P.IsSelfReciprocal)
    (hmon : P.Monic) (hdeg : P.natDegree = 4) (hirr : Irreducible (reciprocalTrace 2 P)) :
    Irreducible (P.map (Int.castRingHom ℚ)) ↔
      ¬ ∃ b : ℤ, P.coeff 3 = 0 ∧ P.coeff 2 = -(b ^ 2 + 2) :=
  hmon.irreducible_int_iff_map_rat.symm.trans (hP.irreducible_quartic_int_iff hmon hdeg hirr)

/-- Direct irreducibility criterion for a monic self-reciprocal sextic `P : ℤ[X]` with irreducible
trace polynomial `reciprocalTrace 3 P`: `P` is irreducible over `ℤ` if and only if no
`b, c, d : ℤ` with `d ∈ {1, -1}` satisfy `b + d * c = P.coeff 5`,
`d * b * c + d * b + c = P.coeff 4`, and `d * (b ^ 2 + c ^ 2 + 2) = P.coeff 3`. -/
theorem IsSelfReciprocal.irreducible_sextic_int_iff {P : ℤ[X]} (hP : P.IsSelfReciprocal)
    (hmon : P.Monic) (hdeg : P.natDegree = 6) (hirr : Irreducible (reciprocalTrace 3 P)) :
    Irreducible P ↔
      ¬ ∃ (b c d : ℤ), (d = 1 ∨ d = -1) ∧
        b + d * c = P.coeff 5 ∧ d * b * c + d * b + c = P.coeff 4 ∧
        d * (b ^ 2 + c ^ 2 + 2) = P.coeff 3 := by
  have hlift : reciprocalLift 3 (reciprocalTrace 3 P) = P :=
    reciprocalLift_reciprocalTrace (m := 3) hP hdeg
  conv_lhs => rw [← hlift]
  rw [irreducible_reciprocalLift_three_int_iff_coeff (monic_reciprocalTrace (m := 3) hmon hdeg)
    (natDegree_reciprocalTrace (m := 3) hdeg) hirr, hlift]

/-- Direct irreducibility criterion over `ℚ` for a monic self-reciprocal sextic `P : ℤ[X]` whose
trace polynomial `reciprocalTrace 3 P` is irreducible. -/
theorem IsSelfReciprocal.irreducible_map_rat_sextic_iff {P : ℤ[X]} (hP : P.IsSelfReciprocal)
    (hmon : P.Monic) (hdeg : P.natDegree = 6) (hirr : Irreducible (reciprocalTrace 3 P)) :
    Irreducible (P.map (Int.castRingHom ℚ)) ↔
      ¬ ∃ (b c d : ℤ), (d = 1 ∨ d = -1) ∧ b + d * c = P.coeff 5 ∧
        d * b * c + d * b + c = P.coeff 4 ∧ d * (b ^ 2 + c ^ 2 + 2) = P.coeff 3 :=
  hmon.irreducible_int_iff_map_rat.symm.trans (hP.irreducible_sextic_int_iff hmon hdeg hirr)

/-- Concrete positive witness: the `5`-th cyclotomic quartic
`X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = reciprocalLift 2 (X ^ 2 + X - 1)` is irreducible in `ℤ[X]`. -/
theorem irreducible_X_pow_four_add_X_pow_three_add_X_sq_add_X_add_one_int :
    Irreducible (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) := by
  set Q : ℤ[X] := X ^ 2 + X - 1
  have hQ_deg : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
  have hQ_mon : Q.Monic := by
    rw [Monic, leadingCoeff, hQ_deg]
    simp only [Q, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num
  have hQ_irr : Irreducible Q := by
    rw [hQ_mon.irreducible_quadratic_int_iff hQ_deg]
    intro r _ hev
    simp only [Q, eval_sub, eval_add, eval_pow, eval_X, eval_one] at hev
    have : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
    rcases this with h | rfl | rfl | rfl | h <;> nlinarith
  have hlift : reciprocalLift 2 Q = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    rw [reciprocalLift_two]
    have hc2 : Q.coeff 2 = 1 := hQ_deg ▸ hQ_mon.leadingCoeff
    have hc1 : Q.coeff 1 = 1 := by
      simp only [Q, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num
    have hc0 : Q.coeff 0 = -1 := by
      simp only [Q, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num
    rw [hc2, hc1, hc0]; norm_num
  rw [← hlift, irreducible_reciprocalLift_two_int_iff_coeff hQ_mon hQ_deg hQ_irr]
  rintro ⟨b, hq1, _⟩
  simp only [Q, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one] at hq1
  norm_num at hq1

/-- Concrete negative witness (reciprocal norm obstruction): the monic irreducible quadratic
`Q = X ^ 2 - 5 : ℤ[X]` lifts to `reciprocalLift 2 (X ^ 2 - 5) = X ^ 4 - 3 * X ^ 2 + 1`, which is
reducible in `ℤ[X]` via `b = 1` (`Q.coeff 1 = 0` and `Q.coeff 0 = -(1 ^ 2 + 4)`). -/
theorem not_irreducible_X_pow_four_sub_three_mul_X_sq_add_one_int :
    Irreducible (X ^ 2 - 5 : ℤ[X]) ∧ ¬ Irreducible (X ^ 4 - 3 * X ^ 2 + 1 : ℤ[X]) := by
  set Q : ℤ[X] := X ^ 2 - 5
  have hQ_deg : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
  have hQ_mon : Q.Monic := by
    rw [Monic, leadingCoeff, hQ_deg]
    simp [Q]
  have hQ_irr : Irreducible Q := by
    rw [hQ_mon.irreducible_quadratic_int_iff hQ_deg]
    intro r _ hev
    simp only [Q, eval_sub, eval_pow, eval_X, eval_ofNat] at hev
    have : r ≤ -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
    rcases this with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith
  have hlift : reciprocalLift 2 Q = X ^ 4 - 3 * X ^ 2 + 1 := by
    rw [reciprocalLift_two]
    have hc2 : Q.coeff 2 = 1 := hQ_deg ▸ hQ_mon.leadingCoeff
    have hc1 : Q.coeff 1 = 0 := by simp [Q]
    have hc0 : Q.coeff 0 = -5 := by simp [Q]
    rw [hc2, hc1, hc0]; norm_num; ring
  refine ⟨hQ_irr, ?_⟩
  rw [← hlift, irreducible_reciprocalLift_two_int_iff_coeff hQ_mon hQ_deg hQ_irr, not_not]
  exact ⟨1, by simp [Q], by simp [Q]⟩

end MonicReciprocalIrreducibility

end Polynomial
