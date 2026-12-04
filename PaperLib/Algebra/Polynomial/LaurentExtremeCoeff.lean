module

public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Extreme Exponents, Matrix Support Bounds, and Anti-Symmetry for Laurent Polynomials

This module develops an extreme-exponent, extreme-coefficient, matrix-support, and anti-symmetric
normalization API for univariate Laurent polynomials `R[T;T⁻¹]` on top of
`PaperLib.LaurentPolynomial.maxExp`, `PaperLib.LaurentPolynomial.minExp`, and
`PaperLib.LaurentPolynomial.expSpan`:

1. **Support-bound characterizations of extremal exponents**:
   `maxExp_eq_of_bounds`, `minExp_eq_of_bounds`, `coe_expSpan_eq_of_bounds`,
   `expSpan_eq_of_bounds`, `mem_support_bounds`, and shift/scaling/power rules (`maxExp_T_mul`,
   `minExp_T_mul`, `maxExp_C_mul_of_ne_zero`, `minExp_C_mul_of_ne_zero`,
   `expSpan_C_mul_of_ne_zero`, `maxExp_pow`, `minExp_pow`, `expSpan_pow`).
2. **Support bounds and extreme coefficients under algebraic operations**:
   `mem_support_add`, `mem_support_sub`, `add_support_bounds`, `C_mul_support_and_extreme_coeff`,
   `T_mul_support_and_extreme_coeff`, `mul_support_and_extreme_coeff`,
   `mul3_support_and_extreme_coeff`, `prod_support_and_extreme_coeff`,
   `pow_support_and_extreme_coeff`, and the quotient transfer theorem
   `quotient_support_and_extreme_coeff`.
3. **Laurent polynomial matrices and determinant extreme coefficients**:
   `matCoeff`, `MatSupportedIn`, full matrix algebra closure (`zero`, `one`, `add`, `sub`, `neg`,
   `smul`, `T_smul`, `C`, `T_smul_C`, `mul`), and determinant extreme-coefficient formulas for
   arbitrary finite square matrices (`det_support_and_extreme_coeff`) and `Fin d` matrices
   (`det_fin_support_and_extreme_coeff`).
4. **Half-cover embedding and anti-symmetric normalization**:
   `halfCover` ($T \mapsto T^2$), `IsAntiSymmetric` ($\mathrm{invert}(P) = -P$), and
   `exists_antiSymmetric_halfCover_shift`.

All results are proved under standard Lean axioms.
-/

public section

namespace LaurentPolynomial

open Matrix PaperLib.LaurentPolynomial

/-! ### 1. Extreme Exponents from Support Bounds -/

section ExtremeExpSemiring

variable {R : Type*} [Semiring R]

/-- Exact characterization of `maxExp P` from a nonzero top coefficient and upper support bound. -/
theorem maxExp_eq_of_bounds {P : R[T;T⁻¹]} {d : ℤ}
    (hd : P.coeff d ≠ 0) (hub : ∀ e ∈ P.coeff.support, e ≤ d) :
    maxExp P = d := by
  have hP : P ≠ 0 := fun h0 ↦ hd (by simp [h0])
  refine (maxExp_eq_iff hP d).mpr ⟨hd, fun m hm ↦ ?_⟩
  by_contra hmc
  have hle := hub m (Finsupp.mem_support_iff.mpr hmc)
  omega

/-- Left-multiplying a nonzero Laurent polynomial by `T s` shifts `maxExp` by `s`. -/
theorem maxExp_T_mul {P : R[T;T⁻¹]} (hP : P ≠ 0) (s : ℤ) :
    maxExp (T s * P) = s + maxExp P := by
  rw [T_mul, maxExp_mul_T hP s, add_comm]

/-- Multiplying a nonzero Laurent polynomial by a nonzero constant preserves `maxExp` over a
semiring without zero divisors. -/
theorem maxExp_C_mul_of_ne_zero [NoZeroDivisors R] {c : R} (hc : c ≠ 0) {P : R[T;T⁻¹]}
    (hP : P ≠ 0) :
    maxExp (C c * P) = maxExp P := by
  have hne : C c * P ≠ 0 := by
    intro h0
    have hcoeff : (C c * P).coeff (maxExp P) = 0 := by simp [h0]
    rw [coeff_C_mul] at hcoeff
    exact mul_ne_zero hc (coeff_maxExp_ne_zero hP) hcoeff
  refine (maxExp_eq_iff hne (maxExp P)).mpr ⟨?_, fun m hm ↦ ?_⟩
  · rw [coeff_C_mul]
    exact mul_ne_zero hc (coeff_maxExp_ne_zero hP)
  · rw [coeff_C_mul, coeff_eq_zero_of_maxExp_lt P hm, mul_zero]

private lemma mul_ne_zero_of_ne_zero [NoZeroDivisors R] {P Q : R[T;T⁻¹]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : P * Q ≠ 0 := by
  intro h0
  have hlead : (P * Q).coeff (maxExp P + maxExp Q) =
      P.coeff (maxExp P) * Q.coeff (maxExp Q) := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single (maxExp P)]
    · rw [Finsupp.sum_eq_single (maxExp Q)]
      · simp
      · intro b _ hb
        by_cases hlt : maxExp Q < b
        · simp [coeff_eq_zero_of_maxExp_lt Q hlt]
        · simp [show maxExp P + b ≠ maxExp P + maxExp Q by omega]
      · simp
    · intro a _ ha
      by_cases hlt : maxExp P < a
      · simp [coeff_eq_zero_of_maxExp_lt P hlt]
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hblt : maxExp Q < b
        · simp [coeff_eq_zero_of_maxExp_lt Q hblt]
        · simp [show a + b ≠ maxExp P + maxExp Q by omega]
    · simp
  rw [h0, AddMonoidAlgebra.coeff_zero] at hlead
  exact mul_ne_zero (coeff_maxExp_ne_zero hP) (coeff_maxExp_ne_zero hQ) hlead.symm

private lemma pow_ne_zero_of_ne_zero [NoZeroDivisors R] {P : R[T;T⁻¹]}
    (hP : P ≠ 0) (k : ℕ) : P ^ k ≠ 0 := by
  induction k with
  | zero =>
    intro h0
    exact hP (by simpa using congrArg (· * P) h0)
  | succ k ih =>
    rw [pow_succ]
    exact mul_ne_zero_of_ne_zero ih hP

/-- Over a semiring without zero divisors, `maxExp (P ^ k) = k * maxExp P` for nonzero `P`. -/
theorem maxExp_pow [NoZeroDivisors R] {P : R[T;T⁻¹]} (hP : P ≠ 0) (k : ℕ) :
    maxExp (P ^ k) = (k : ℤ) * maxExp P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, maxExp_mul (pow_ne_zero_of_ne_zero hP k) hP, ih, Nat.cast_add, Nat.cast_one]
    ring

end ExtremeExpSemiring

section ExtremeExpCommSemiring

variable {R : Type*} [CommSemiring R]

private lemma coeff_minExp_ne_zero' {P : R[T;T⁻¹]} (hP : P ≠ 0) :
    P.coeff (minExp P) ≠ 0 :=
  ((minExp_eq_iff hP (minExp P)).mp rfl).1

private lemma coeff_eq_zero_of_lt_minExp' (P : R[T;T⁻¹]) {m : ℤ} (hm : m < minExp P) :
    P.coeff m = 0 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact ((minExp_eq_iff hP (minExp P)).mp rfl).2 m hm

/-- Every exponent in the support of `P` lies in `[minExp P, maxExp P]`. -/
theorem mem_support_bounds {P : R[T;T⁻¹]} {e : ℤ} (he : e ∈ P.coeff.support) :
    minExp P ≤ e ∧ e ≤ maxExp P := by
  have hne : P.coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  refine ⟨not_lt.mp fun hlt ↦ hne (coeff_eq_zero_of_lt_minExp' P hlt),
    not_lt.mp fun hlt ↦ hne (coeff_eq_zero_of_maxExp_lt P hlt)⟩

/-- Exact characterization of `minExp P` from a nonzero bottom coefficient and lower support bound.
-/
theorem minExp_eq_of_bounds {P : R[T;T⁻¹]} {d : ℤ}
    (hd : P.coeff d ≠ 0) (hlb : ∀ e ∈ P.coeff.support, d ≤ e) :
    minExp P = d := by
  have hP : P ≠ 0 := fun h0 ↦ hd (by simp [h0])
  refine (minExp_eq_iff hP d).mpr ⟨hd, fun m hm ↦ ?_⟩
  by_contra hmc
  have hge := hlb m (Finsupp.mem_support_iff.mpr hmc)
  omega

/-- Integer-valued exponent span `(expSpan P : ℤ) = dmax - dmin` from nonzero extreme coefficients
and support bounds `[dmin, dmax]`. -/
theorem coe_expSpan_eq_of_bounds {P : R[T;T⁻¹]} {dmax dmin : ℤ}
    (hmax : P.coeff dmax ≠ 0) (hub : ∀ e ∈ P.coeff.support, e ≤ dmax)
    (hmin : P.coeff dmin ≠ 0) (hlb : ∀ e ∈ P.coeff.support, dmin ≤ e) :
    (expSpan P : ℤ) = dmax - dmin := by
  rw [coe_expSpan, maxExp_eq_of_bounds hmax hub, minExp_eq_of_bounds hmin hlb]

/-- Exact characterization of `expSpan P` from nonzero extreme coefficients and support bounds
`[dmin, dmax]`. -/
theorem expSpan_eq_of_bounds {P : R[T;T⁻¹]} {dmax dmin : ℤ}
    (hmax : P.coeff dmax ≠ 0) (hub : ∀ e ∈ P.coeff.support, e ≤ dmax)
    (hmin : P.coeff dmin ≠ 0) (hlb : ∀ e ∈ P.coeff.support, dmin ≤ e) :
    expSpan P = (dmax - dmin).toNat := by
  rw [expSpan_def, maxExp_eq_of_bounds hmax hub, minExp_eq_of_bounds hmin hlb]

/-- Left-multiplying a nonzero Laurent polynomial by `T s` shifts `minExp` by `s`. -/
theorem minExp_T_mul {P : R[T;T⁻¹]} (hP : P ≠ 0) (s : ℤ) :
    minExp (T s * P) = s + minExp P := by
  rw [T_mul, minExp_mul_T hP s, add_comm]

/-- Multiplying a nonzero Laurent polynomial by a nonzero constant preserves `minExp` over a
commutative semiring without zero divisors. -/
theorem minExp_C_mul_of_ne_zero [NoZeroDivisors R] {c : R} (hc : c ≠ 0) {P : R[T;T⁻¹]}
    (hP : P ≠ 0) :
    minExp (C c * P) = minExp P := by
  have hne : C c * P ≠ 0 := by
    intro h0
    have hcoeff : (C c * P).coeff (minExp P) = 0 := by simp [h0]
    rw [coeff_C_mul] at hcoeff
    exact mul_ne_zero hc (coeff_minExp_ne_zero' hP) hcoeff
  refine (minExp_eq_iff hne (minExp P)).mpr ⟨?_, fun m hm ↦ ?_⟩
  · rw [coeff_C_mul]
    exact mul_ne_zero hc (coeff_minExp_ne_zero' hP)
  · rw [coeff_C_mul, coeff_eq_zero_of_lt_minExp' P hm, mul_zero]

/-- Multiplying by a nonzero constant preserves `expSpan` over a commutative semiring without zero
divisors. -/
theorem expSpan_C_mul_of_ne_zero [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (P : R[T;T⁻¹]) :
    expSpan (C c * P) = expSpan P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  apply Nat.cast_injective (R := ℤ)
  rw [coe_expSpan, coe_expSpan, maxExp_C_mul_of_ne_zero hc hP, minExp_C_mul_of_ne_zero hc hP]

/-- Over a commutative semiring without zero divisors, `minExp (P ^ k) = k * minExp P` for nonzero
`P`. -/
theorem minExp_pow [NoZeroDivisors R] {P : R[T;T⁻¹]} (hP : P ≠ 0) (k : ℕ) :
    minExp (P ^ k) = (k : ℤ) * minExp P := by
  have hinv : invert P ≠ 0 := fun h0 ↦ hP (invert.injective (by simpa using h0))
  rw [minExp_def, map_pow, maxExp_pow hinv k, maxExp_invert]
  ring

/-- Over a commutative semiring without zero divisors, `expSpan (P ^ k) = k * expSpan P` for
nonzero `P`. -/
theorem expSpan_pow [NoZeroDivisors R] {P : R[T;T⁻¹]} (hP : P ≠ 0) (k : ℕ) :
    expSpan (P ^ k) = k * expSpan P := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [coe_expSpan, coe_expSpan, maxExp_pow hP k, minExp_pow hP k]
  ring

end ExtremeExpCommSemiring

/-! ### 2. Support Bounds and Extreme Coefficients for Operations -/

section SupportOperations

variable {R : Type*} [Semiring R]

/-- Support membership for a sum `A + B` implies support membership in `A` or `B`. -/
theorem mem_support_add {A B : R[T;T⁻¹]} {e : ℤ}
    (he : e ∈ (A + B).coeff.support) : e ∈ A.coeff.support ∨ e ∈ B.coeff.support := by
  rw [Finsupp.mem_support_iff] at he ⊢
  by_contra h
  push Not at h
  have hb : B.coeff e = 0 := Finsupp.notMem_support_iff.mp h.2
  exact he (by simp [h.1, hb])

/-- Support bounds for a sum `A + B` of Laurent polynomials supported in `[dmin, dmax]`. -/
theorem add_support_bounds {A B : R[T;T⁻¹]} {dmin dmax : ℤ}
    (hA : ∀ e ∈ A.coeff.support, dmin ≤ e ∧ e ≤ dmax)
    (hB : ∀ e ∈ B.coeff.support, dmin ≤ e ∧ e ≤ dmax) :
    ∀ e ∈ (A + B).coeff.support, dmin ≤ e ∧ e ≤ dmax := by
  intro e he
  rcases mem_support_add he with h1 | h2
  · exact hA e h1
  · exact hB e h2

private lemma finset_sum_support_bounds {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹])
    {dmin dmax : ℤ} (hf : ∀ i ∈ s, ∀ e ∈ (f i).coeff.support, dmin ≤ e ∧ e ≤ dmax) :
    ∀ e ∈ (∑ i ∈ s, f i).coeff.support, dmin ≤ e ∧ e ≤ dmax := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e he; simp at he
  | @insert a s ha ih =>
    intro e he
    rw [Finset.sum_insert ha] at he
    rcases mem_support_add he with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) e h1
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) e h2

/-- Constant-multiple support bounds and extreme coefficients for `C c * P`. -/
theorem C_mul_support_and_extreme_coeff (c : R) {P : R[T;T⁻¹]} {dmin dmax : ℤ}
    (hsupp : ∀ e ∈ P.coeff.support, dmin ≤ e ∧ e ≤ dmax) :
    (∀ e ∈ (C c * P).coeff.support, dmin ≤ e ∧ e ≤ dmax) ∧
      (C c * P).coeff dmax = c * P.coeff dmax ∧
      (C c * P).coeff dmin = c * P.coeff dmin := by
  refine ⟨?_, coeff_C_mul c P dmax, coeff_C_mul c P dmin⟩
  intro e he
  have he' : e ∈ P.coeff.support := by
    rw [Finsupp.mem_support_iff] at he ⊢
    intro h0
    apply he
    rw [coeff_C_mul, h0, mul_zero]
  exact hsupp e he'

private lemma coeff_mul_eq_single_of_unique {P Q : R[T;T⁻¹]} {a b : ℤ}
    (huniq : ∀ i ∈ P.coeff.support, ∀ j ∈ Q.coeff.support, i + j = a + b → i = a ∧ j = b) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single a]
  · rw [Finsupp.sum_eq_single b]
    · simp
    · intro j hj hjb
      have hne : a + j ≠ a + b := fun h ↦ hjb (by omega)
      simp [hne]
    · simp
  · intro i hi hia
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i + j ≠ a + b := fun h ↦ hia (huniq i (Finsupp.mem_support_iff.mpr hi) j hj h).1
    simp [hne]
  · intro ha
    simp

/-- Support bounds and extreme coefficients of a product `P * Q` of Laurent polynomials supported
in `[amin, amax]` and `[bmin, bmax]`. -/
theorem mul_support_and_extreme_coeff {P Q : R[T;T⁻¹]}
    {amax amin bmax bmin : ℤ}
    (hPub : ∀ e ∈ P.coeff.support, e ≤ amax) (hPlb : ∀ e ∈ P.coeff.support, amin ≤ e)
    (hQub : ∀ e ∈ Q.coeff.support, e ≤ bmax) (hQlb : ∀ e ∈ Q.coeff.support, bmin ≤ e) :
    (∀ e ∈ (P * Q).coeff.support, amin + bmin ≤ e ∧ e ≤ amax + bmax) ∧
      (P * Q).coeff (amax + bmax) = P.coeff amax * Q.coeff bmax ∧
      (P * Q).coeff (amin + bmin) = P.coeff amin * Q.coeff bmin := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at he
    by_contra hnot
    apply he
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    dsimp only
    split_ifs with hij
    · exfalso
      have h1 := hPlb i hi; have h2 := hPub i hi
      have h3 := hQlb j hj; have h4 := hQub j hj
      omega
    · rfl
  · exact coeff_mul_eq_single_of_unique fun i hi j hj hij ↦
      ⟨by have := hPub i hi; have := hQub j hj; omega,
       by have := hPub i hi; have := hQub j hj; omega⟩
  · exact coeff_mul_eq_single_of_unique fun i hi j hj hij ↦
      ⟨by have := hPlb i hi; have := hQlb j hj; omega,
       by have := hPlb i hi; have := hQlb j hj; omega⟩

/-- Triple-product support bounds and extreme coefficients for Laurent polynomials supported in
`[dmin, dmax]`. -/
theorem mul3_support_and_extreme_coeff {P₁ P₂ P₃ : R[T;T⁻¹]}
    {dmax dmin : ℤ}
    (h1ub : ∀ e ∈ P₁.coeff.support, e ≤ dmax) (h1lb : ∀ e ∈ P₁.coeff.support, dmin ≤ e)
    (h2ub : ∀ e ∈ P₂.coeff.support, e ≤ dmax) (h2lb : ∀ e ∈ P₂.coeff.support, dmin ≤ e)
    (h3ub : ∀ e ∈ P₃.coeff.support, e ≤ dmax) (h3lb : ∀ e ∈ P₃.coeff.support, dmin ≤ e) :
    (∀ e ∈ (P₁ * P₂ * P₃).coeff.support, 3 * dmin ≤ e ∧ e ≤ 3 * dmax) ∧
      (P₁ * P₂ * P₃).coeff (3 * dmax) = P₁.coeff dmax * P₂.coeff dmax * P₃.coeff dmax ∧
      (P₁ * P₂ * P₃).coeff (3 * dmin) = P₁.coeff dmin * P₂.coeff dmin * P₃.coeff dmin := by
  obtain ⟨h12_supp, h12_max, h12_min⟩ := mul_support_and_extreme_coeff h1ub h1lb h2ub h2lb
  obtain ⟨h123_supp, h123_max, h123_min⟩ := mul_support_and_extreme_coeff
    (fun e he ↦ (h12_supp e he).2) (fun e he ↦ (h12_supp e he).1) h3ub h3lb
  have hmax_eq : dmax + dmax + dmax = 3 * dmax := by ring
  have hmin_eq : dmin + dmin + dmin = 3 * dmin := by ring
  rw [hmax_eq] at h123_supp h123_max
  rw [hmin_eq] at h123_supp h123_min
  rw [h123_max, h12_max, h123_min, h12_min]
  exact ⟨h123_supp, rfl, rfl⟩

/-- Monomial shift support bounds and extreme coefficients for `T s * P`. -/
theorem T_mul_support_and_extreme_coeff (s : ℤ) {P : R[T;T⁻¹]} {dmin dmax : ℤ}
    (hsupp : ∀ e ∈ P.coeff.support, dmin ≤ e ∧ e ≤ dmax) :
    (∀ e ∈ (T (R := R) s * P).coeff.support, s + dmin ≤ e ∧ e ≤ s + dmax) ∧
      (T (R := R) s * P).coeff (s + dmax) = P.coeff dmax ∧
      (T (R := R) s * P).coeff (s + dmin) = P.coeff dmin := by
  have hTsupp : (T (R := R) s).coeff.support ⊆ {s} := Finsupp.support_single_subset
  obtain ⟨h1, h2, h3⟩ := mul_support_and_extreme_coeff
    (amax := s) (amin := s) (bmax := dmax) (bmin := dmin)
    (fun e he ↦ by have := Finset.mem_singleton.mp (hTsupp he); omega)
    (fun e he ↦ by have := Finset.mem_singleton.mp (hTsupp he); omega)
    (fun e he ↦ (hsupp e he).2) (fun e he ↦ (hsupp e he).1)
  have hTs : (T (R := R) s).coeff s = 1 := Finsupp.single_eq_same
  rw [hTs, one_mul] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Power support bounds and extreme coefficients for `P ^ k` when `P` is supported in
`[dmin, dmax]`. -/
theorem pow_support_and_extreme_coeff {P : R[T;T⁻¹]} {dmin dmax : ℤ}
    (hsupp : ∀ e ∈ P.coeff.support, dmin ≤ e ∧ e ≤ dmax) (k : ℕ) :
    (∀ e ∈ (P ^ k).coeff.support, (k : ℤ) * dmin ≤ e ∧ e ≤ (k : ℤ) * dmax) ∧
      (P ^ k).coeff ((k : ℤ) * dmax) = (P.coeff dmax) ^ k ∧
      (P ^ k).coeff ((k : ℤ) * dmin) = (P.coeff dmin) ^ k := by
  induction k with
  | zero =>
    refine ⟨?_, by simp, by simp⟩
    intro e he
    have h1 : (1 : R[T;T⁻¹]).coeff.support ⊆ {0} := Finsupp.support_single_subset
    have := Finset.mem_singleton.mp (h1 he)
    simp only [Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    obtain ⟨ih_supp, ih_max, ih_min⟩ := ih
    obtain ⟨hmul_supp, hmul_max, hmul_min⟩ := mul_support_and_extreme_coeff
      (amax := (k : ℤ) * dmax) (amin := (k : ℤ) * dmin) (bmax := dmax) (bmin := dmin)
      (fun e he ↦ (ih_supp e he).2) (fun e he ↦ (ih_supp e he).1)
      (fun e he ↦ (hsupp e he).2) (fun e he ↦ (hsupp e he).1)
    rw [pow_succ, pow_succ, pow_succ, Nat.cast_add, Nat.cast_one]
    have hmax_id : ((k : ℤ) + 1) * dmax = (k : ℤ) * dmax + dmax := by ring
    have hmin_id : ((k : ℤ) + 1) * dmin = (k : ℤ) * dmin + dmin := by ring
    rw [hmax_id, hmin_id, hmul_max, ih_max, hmul_min, ih_min]
    exact ⟨hmul_supp, rfl, rfl⟩

end SupportOperations

section SupportRing

variable {R : Type*} [Ring R]

/-- Support membership for a difference `A - B` implies support membership in `A` or `B`. -/
theorem mem_support_sub {A B : R[T;T⁻¹]} {e : ℤ}
    (he : e ∈ (A - B).coeff.support) : e ∈ A.coeff.support ∨ e ∈ B.coeff.support := by
  rw [Finsupp.mem_support_iff] at he ⊢
  by_contra h
  push Not at h
  have hb : B.coeff e = 0 := Finsupp.notMem_support_iff.mp h.2
  exact he (by simp [h.1, hb])

end SupportRing

section SupportCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Finite-product support bounds and extreme coefficients for a family of Laurent polynomials
supported in `[dmin, dmax]`. -/
theorem prod_support_and_extreme_coeff {ι : Type*}
    (s : Finset ι) (f : ι → R[T;T⁻¹]) {dmin dmax : ℤ}
    (hf : ∀ i ∈ s, ∀ e ∈ (f i).coeff.support, dmin ≤ e ∧ e ≤ dmax) :
    (∀ e ∈ (∏ i ∈ s, f i).coeff.support, (s.card : ℤ) * dmin ≤ e ∧ e ≤ (s.card : ℤ) * dmax) ∧
      (∏ i ∈ s, f i).coeff ((s.card : ℤ) * dmax) = ∏ i ∈ s, (f i).coeff dmax ∧
      (∏ i ∈ s, f i).coeff ((s.card : ℤ) * dmin) = ∏ i ∈ s, (f i).coeff dmin := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp, by simp⟩
    intro e he
    have h1 : (1 : R[T;T⁻¹]).coeff.support ⊆ {0} := Finsupp.support_single_subset
    have := Finset.mem_singleton.mp (h1 he)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    omega
  | @insert a s ha ih =>
    obtain ⟨ih_supp, ih_max, ih_min⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_supp := hf a (Finset.mem_insert_self a s)
    obtain ⟨hmul_supp, hmul_max, hmul_min⟩ := mul_support_and_extreme_coeff
      (amax := dmax) (amin := dmin)
      (bmax := (s.card : ℤ) * dmax) (bmin := (s.card : ℤ) * dmin)
      (fun e he ↦ (ha_supp e he).2) (fun e he ↦ (ha_supp e he).1)
      (fun e he ↦ (ih_supp e he).2) (fun e he ↦ (ih_supp e he).1)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hmax_id : ((s.card : ℤ) + 1) * dmax = dmax + (s.card : ℤ) * dmax := by ring
    have hmin_id : ((s.card : ℤ) + 1) * dmin = dmin + (s.card : ℤ) * dmin := by ring
    rw [hmax_id, hmin_id, hmul_max, ih_max, hmul_min, ih_min]
    exact ⟨hmul_supp, rfl, rfl⟩

/-- Quotient transfer theorem over a commutative semiring without zero divisors: if `D` is
supported in `[bmin, bmax]` with nonzero extreme coefficients `D.coeff bmax` and `D.coeff bmin`,
and `D * Δ` has support contained in `[Dmin, Dmax]` with nonzero extreme coefficients `Cmax` at
`Dmax` and `Cmin` at `Dmin`, then `Δ` has highest exponent `Dmax - bmax`, lowest exponent
`Dmin - bmin`, integer exponent span `(Dmax - bmax) - (Dmin - bmin)`, and matching extreme
coefficients. -/
theorem quotient_support_and_extreme_coeff [NoZeroDivisors R]
    {D Δ : R[T;T⁻¹]} {bmin bmax Dmin Dmax : ℤ} {Cmax Cmin : R}
    (hD_supp : ∀ e ∈ D.coeff.support, bmin ≤ e ∧ e ≤ bmax)
    (hD_max_ne : D.coeff bmax ≠ 0) (hD_min_ne : D.coeff bmin ≠ 0)
    (hsupp : ∀ e ∈ (D * Δ).coeff.support, Dmin ≤ e ∧ e ≤ Dmax)
    (hcoeff_max : (D * Δ).coeff Dmax = Cmax)
    (hcoeff_min : (D * Δ).coeff Dmin = Cmin)
    (hCmax : Cmax ≠ 0) (hCmin : Cmin ≠ 0) :
    maxExp Δ = Dmax - bmax ∧
      minExp Δ = Dmin - bmin ∧
      (expSpan Δ : ℤ) = (Dmax - bmax) - (Dmin - bmin) ∧
      D.coeff bmax * Δ.coeff (Dmax - bmax) = Cmax ∧
      D.coeff bmin * Δ.coeff (Dmin - bmin) = Cmin := by
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, AddMonoidAlgebra.coeff_zero] at hcoeff_max
    exact hCmax hcoeff_max.symm
  obtain ⟨hmul_supp, hmul_max, hmul_min⟩ := mul_support_and_extreme_coeff
    (amax := bmax) (amin := bmin) (bmax := maxExp Δ) (bmin := minExp Δ)
    (fun e he ↦ (hD_supp e he).2) (fun e he ↦ (hD_supp e he).1)
    (fun _ he ↦ (mem_support_bounds he).2) (fun _ he ↦ (mem_support_bounds he).1)
  have htop_mem : bmax + maxExp Δ ∈ (D * Δ).coeff.support := by
    rw [Finsupp.mem_support_iff, hmul_max]
    exact mul_ne_zero hD_max_ne (coeff_maxExp_ne_zero hΔ_ne)
  have hbot_mem : bmin + minExp Δ ∈ (D * Δ).coeff.support := by
    rw [Finsupp.mem_support_iff, hmul_min]
    exact mul_ne_zero hD_min_ne (coeff_minExp_ne_zero' hΔ_ne)
  have hle1 : bmax + maxExp Δ ≤ Dmax := (hsupp _ htop_mem).2
  have hge1 : Dmin ≤ bmin + minExp Δ := (hsupp _ hbot_mem).1
  have hle2 : Dmax ≤ bmax + maxExp Δ :=
    (hmul_supp Dmax (Finsupp.mem_support_iff.mpr (hcoeff_max ▸ hCmax))).2
  have hge2 : bmin + minExp Δ ≤ Dmin :=
    (hmul_supp Dmin (Finsupp.mem_support_iff.mpr (hcoeff_min ▸ hCmin))).1
  have hmax_exp : maxExp Δ = Dmax - bmax := by omega
  have hmin_exp : minExp Δ = Dmin - bmin := by omega
  have hCmax_eq : D.coeff bmax * Δ.coeff (Dmax - bmax) = Cmax := by
    rw [← hmax_exp, ← hmul_max, show bmax + maxExp Δ = Dmax by omega, hcoeff_max]
  have hCmin_eq : D.coeff bmin * Δ.coeff (Dmin - bmin) = Cmin := by
    rw [← hmin_exp, ← hmul_min, show bmin + minExp Δ = Dmin by omega, hcoeff_min]
  exact ⟨hmax_exp, hmin_exp, by rw [coe_expSpan, hmax_exp, hmin_exp], hCmax_eq, hCmin_eq⟩

end SupportCommSemiring

/-! ### 3. Laurent Polynomial Matrices and Determinant Extreme Coefficients -/

section MatrixSupport

variable {R : Type*} [Semiring R]

/-- Coefficient matrix at exponent `e : ℤ` of a Laurent polynomial matrix
`M : Matrix m n R[T;T⁻¹]`. -/
noncomputable def matCoeff {m n : Type*} (M : Matrix m n R[T;T⁻¹]) (e : ℤ) : Matrix m n R :=
  M.map fun p ↦ p.coeff e

/-- Definitional unfolding of `LaurentPolynomial.matCoeff`. -/
theorem matCoeff_def {m n : Type*} (M : Matrix m n R[T;T⁻¹]) (e : ℤ) :
    matCoeff M e = M.map fun p ↦ p.coeff e := by
  rfl

/-- Entrywise evaluation of `LaurentPolynomial.matCoeff`. -/
@[simp]
theorem matCoeff_apply {m n : Type*} (M : Matrix m n R[T;T⁻¹]) (e : ℤ) (i : m) (j : n) :
    matCoeff M e i j = (M i j).coeff e := by
  rfl

/-- Support interval `[dmin, dmax]` for a Laurent polynomial matrix `M : Matrix m n R[T;T⁻¹]`. -/
def MatSupportedIn {m n : Type*} (M : Matrix m n R[T;T⁻¹]) (dmin dmax : ℤ) : Prop :=
  ∀ i j, ∀ e ∈ (M i j).coeff.support, dmin ≤ e ∧ e ≤ dmax

/-- Definitional unfolding of `LaurentPolynomial.MatSupportedIn`. -/
theorem matSupportedIn_def {m n : Type*} (M : Matrix m n R[T;T⁻¹]) (dmin dmax : ℤ) :
    MatSupportedIn M dmin dmax =
      ∀ i j, ∀ e ∈ (M i j).coeff.support, dmin ≤ e ∧ e ≤ dmax := by
  rfl

/-- Characterization of `LaurentPolynomial.MatSupportedIn`. -/
theorem matSupportedIn_iff {m n : Type*} {M : Matrix m n R[T;T⁻¹]} {dmin dmax : ℤ} :
    MatSupportedIn M dmin dmax ↔
      ∀ i j, ∀ e ∈ (M i j).coeff.support, dmin ≤ e ∧ e ≤ dmax :=
  Iff.rfl

/-- Entrywise support bounds extracted from `MatSupportedIn M dmin dmax`. -/
theorem MatSupportedIn.bounds {m n : Type*} {M : Matrix m n R[T;T⁻¹]} {dmin dmax : ℤ}
    (hM : MatSupportedIn M dmin dmax) (i : m) (j : n) {e : ℤ}
    (he : e ∈ (M i j).coeff.support) : dmin ≤ e ∧ e ≤ dmax :=
  hM i j e he

/-- Monotonicity of `MatSupportedIn` under widening `[dmin, dmax]`. -/
theorem MatSupportedIn.mono {m n : Type*} {M : Matrix m n R[T;T⁻¹]}
    {dmin dmax dmin' dmax' : ℤ} (hM : MatSupportedIn M dmin dmax)
    (hlo : dmin' ≤ dmin) (hhi : dmax ≤ dmax') :
    MatSupportedIn M dmin' dmax' := fun i j e he ↦ by
  obtain ⟨h1, h2⟩ := hM i j e he
  exact ⟨by omega, by omega⟩

/-- The zero matrix is supported in every interval `[dmin, dmax]`. -/
theorem matSupportedIn_zero {m n : Type*} (dmin dmax : ℤ) :
    MatSupportedIn (0 : Matrix m n R[T;T⁻¹]) dmin dmax := fun _ _ _ he ↦ by simp at he

/-- Coefficient matrix of `0` is `0`. -/
@[simp]
theorem matCoeff_zero {m n : Type*} (e : ℤ) :
    matCoeff (0 : Matrix m n R[T;T⁻¹]) e = 0 := by
  ext i j
  simp [matCoeff]

/-- Addition preserves `MatSupportedIn`. -/
theorem MatSupportedIn.add {m n : Type*} {M N : Matrix m n R[T;T⁻¹]} {dmin dmax : ℤ}
    (hM : MatSupportedIn M dmin dmax) (hN : MatSupportedIn N dmin dmax) :
    MatSupportedIn (M + N) dmin dmax := fun i j ↦ add_support_bounds (hM i j) (hN i j)

/-- Coefficient matrix of `M + N` is `matCoeff M e + matCoeff N e`. -/
@[simp]
theorem matCoeff_add {m n : Type*} (M N : Matrix m n R[T;T⁻¹]) (e : ℤ) :
    matCoeff (M + N) e = matCoeff M e + matCoeff N e := by
  ext i j
  rfl

/-- Scalar multiplication by `c : R` preserves `MatSupportedIn`. -/
theorem MatSupportedIn.smul {m n : Type*} (c : R) {M : Matrix m n R[T;T⁻¹]}
    {dmin dmax : ℤ} (hM : MatSupportedIn M dmin dmax) :
    MatSupportedIn (c • M) dmin dmax := by
  intro i j e he
  have he' : e ∈ (M i j).coeff.support := by
    rw [Finsupp.mem_support_iff] at he ⊢
    intro h0
    apply he
    change c * (M i j).coeff e = 0
    rw [h0, mul_zero]
  exact hM i j e he'

/-- Coefficient matrix of `c • M` for `c : R`. -/
@[simp]
theorem matCoeff_smul {m n : Type*} (c : R) (M : Matrix m n R[T;T⁻¹]) (e : ℤ) :
    matCoeff (c • M) e = c • matCoeff M e := by
  ext i j
  rfl

/-- Monomial scalar multiplication `T s • M` shifts support by `s`. -/
theorem MatSupportedIn.T_smul {m n : Type*} (s : ℤ) {M : Matrix m n R[T;T⁻¹]}
    {dmin dmax : ℤ} (hM : MatSupportedIn M dmin dmax) :
    MatSupportedIn ((T (R := R) s) • M) (s + dmin) (s + dmax) := fun i j e he ↦
  (T_mul_support_and_extreme_coeff s (hM i j)).1 e he

/-- Coefficient matrix of `T s • M` at exponent `e` is `matCoeff M (e - s)`. -/
@[simp]
theorem matCoeff_T_smul {m n : Type*} (s : ℤ) (M : Matrix m n R[T;T⁻¹]) (e : ℤ) :
    matCoeff ((T (R := R) s) • M) e = matCoeff M (e - s) := by
  ext i j
  exact coeff_T_mul s (M i j) e

private lemma C_eq_single_zero (a : R) :
    (C a : R[T;T⁻¹]) = AddMonoidAlgebra.single 0 a := by
  rw [single_eq_C_mul_T, T_zero, mul_one]

/-- Constant matrix `A.map C` is supported in `[0, 0]`. -/
theorem matSupportedIn_C {m n : Type*} (A : Matrix m n R) :
    MatSupportedIn (A.map (C : R →+* R[T;T⁻¹])) 0 0 := by
  intro i j e he
  have hsub : ((A.map (C : R →+* R[T;T⁻¹])) i j).coeff.support ⊆ {0} := by
    simp only [Matrix.map_apply, C_eq_single_zero]
    exact Finsupp.support_single_subset
  have := Finset.mem_singleton.mp (hsub he)
  omega

/-- Coefficient matrix of `A.map C` at exponent `0` is `A`. -/
@[simp]
theorem matCoeff_C_zero {m n : Type*} (A : Matrix m n R) :
    matCoeff (A.map (C : R →+* R[T;T⁻¹])) 0 = A := by
  ext i j
  simp only [matCoeff_apply, Matrix.map_apply, C_eq_single_zero,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- Coefficient matrix of `A.map C` at `e ≠ 0` is `0`. -/
theorem matCoeff_C_of_ne {m n : Type*} {e : ℤ} (hne : (0 : ℤ) ≠ e) (A : Matrix m n R) :
    matCoeff (A.map (C : R →+* R[T;T⁻¹])) e = 0 := by
  ext i j
  simp only [matCoeff_apply, Matrix.map_apply, C_eq_single_zero,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hne, Matrix.zero_apply]

/-- Monomial matrix `T d • (A.map C)` is supported in `[d, d]`. -/
theorem matSupportedIn_T_smul_C {m n : Type*} (d : ℤ) (A : Matrix m n R) :
    MatSupportedIn ((T (R := R) d) • (A.map (C : R →+* R[T;T⁻¹]))) d d := by
  simpa only [add_zero] using (matSupportedIn_C A).T_smul d

/-- Coefficient matrix of `T d • (A.map C)` at `d` is `A`. -/
theorem matCoeff_T_smul_C_self {m n : Type*} (d : ℤ) (A : Matrix m n R) :
    matCoeff ((T (R := R) d) • (A.map (C : R →+* R[T;T⁻¹]))) d = A := by
  simp

/-- Coefficient matrix of `T d • (A.map C)` at `e ≠ d` is `0`. -/
theorem matCoeff_T_smul_C_of_ne {m n : Type*} {d e : ℤ} (hne : d ≠ e) (A : Matrix m n R) :
    matCoeff ((T (R := R) d) • (A.map (C : R →+* R[T;T⁻¹]))) e = 0 := by
  rw [matCoeff_T_smul]
  exact matCoeff_C_of_ne (by omega) A

private lemma one_eq_map_C {n : Type*} [DecidableEq n] :
    (1 : Matrix n n R[T;T⁻¹]) = (1 : Matrix n n R).map (C : R →+* R[T;T⁻¹]) := by
  ext i j
  simp [Matrix.one_apply]

/-- Identity matrix is supported in `[0, 0]`. -/
theorem matSupportedIn_one {n : Type*} [DecidableEq n] :
    MatSupportedIn (1 : Matrix n n R[T;T⁻¹]) 0 0 := by
  rw [one_eq_map_C]
  exact matSupportedIn_C 1

/-- Coefficient matrix of `1 : Matrix n n R[T;T⁻¹]` at `0` is `1`. -/
@[simp]
theorem matCoeff_one_zero {n : Type*} [DecidableEq n] :
    matCoeff (1 : Matrix n n R[T;T⁻¹]) 0 = 1 := by
  rw [one_eq_map_C]
  exact matCoeff_C_zero 1

/-- Coefficient matrix of `1 : Matrix n n R[T;T⁻¹]` at `e ≠ 0` is `0`. -/
theorem matCoeff_one_of_ne {n : Type*} [DecidableEq n] {e : ℤ} (hne : (0 : ℤ) ≠ e) :
    matCoeff (1 : Matrix n n R[T;T⁻¹]) e = 0 := by
  rw [one_eq_map_C]
  exact matCoeff_C_of_ne hne 1

/-- Matrix product support bounds and extreme coefficient matrices for `M * N`. -/
theorem MatSupportedIn.mul_and_extreme_coeff {m k n : Type*} [Fintype k]
    {M : Matrix m k R[T;T⁻¹]} {N : Matrix k n R[T;T⁻¹]} {amin amax bmin bmax : ℤ}
    (hM : MatSupportedIn M amin amax) (hN : MatSupportedIn N bmin bmax) :
    MatSupportedIn (M * N) (amin + bmin) (amax + bmax) ∧
      matCoeff (M * N) (amax + bmax) = matCoeff M amax * matCoeff N bmax ∧
      matCoeff (M * N) (amin + bmin) = matCoeff M amin * matCoeff N bmin := by
  have hterm : ∀ i l j,
      (∀ e ∈ (M i l * N l j).coeff.support, amin + bmin ≤ e ∧ e ≤ amax + bmax) ∧
        (M i l * N l j).coeff (amax + bmax) = (M i l).coeff amax * (N l j).coeff bmax ∧
        (M i l * N l j).coeff (amin + bmin) = (M i l).coeff amin * (N l j).coeff bmin :=
    fun i l j ↦ mul_support_and_extreme_coeff
      (fun e he ↦ (hM i l e he).2) (fun e he ↦ (hM i l e he).1)
      (fun e he ↦ (hN l j e he).2) (fun e he ↦ (hN l j e he).1)
  refine ⟨fun i j e he ↦ ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply] at he
    exact finset_sum_support_bounds Finset.univ (fun l ↦ M i l * N l j)
      (fun l _ ↦ (hterm i l j).1) e he
  · ext i j
    simp only [matCoeff_apply, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun l _ ↦ (hterm i l j).2.1
  · ext i j
    simp only [matCoeff_apply, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun l _ ↦ (hterm i l j).2.2

/-- Matrix product preserves support bounds by summing intervals `[amin, amax]` and `[bmin, bmax]`.
-/
theorem MatSupportedIn.mul {m k n : Type*} [Fintype k]
    {M : Matrix m k R[T;T⁻¹]} {N : Matrix k n R[T;T⁻¹]} {amin amax bmin bmax : ℤ}
    (hM : MatSupportedIn M amin amax) (hN : MatSupportedIn N bmin bmax) :
    MatSupportedIn (M * N) (amin + bmin) (amax + bmax) :=
  (hM.mul_and_extreme_coeff hN).1

end MatrixSupport

section MatrixSupportRing

variable {R : Type*} [Ring R]

/-- Subtraction preserves `MatSupportedIn`. -/
theorem MatSupportedIn.sub {m n : Type*} {M N : Matrix m n R[T;T⁻¹]} {dmin dmax : ℤ}
    (hM : MatSupportedIn M dmin dmax) (hN : MatSupportedIn N dmin dmax) :
    MatSupportedIn (M - N) dmin dmax := by
  intro i j e he
  rcases mem_support_sub he with h1 | h2
  · exact hM i j e h1
  · exact hN i j e h2

/-- Coefficient matrix of `M - N` is `matCoeff M e - matCoeff N e`. -/
@[simp]
theorem matCoeff_sub {m n : Type*} (M N : Matrix m n R[T;T⁻¹]) (e : ℤ) :
    matCoeff (M - N) e = matCoeff M e - matCoeff N e := by
  ext i j
  rfl

/-- Negation preserves `MatSupportedIn`. -/
theorem MatSupportedIn.neg {m n : Type*} {M : Matrix m n R[T;T⁻¹]} {dmin dmax : ℤ}
    (hM : MatSupportedIn M dmin dmax) :
    MatSupportedIn (-M) dmin dmax := by
  intro i j e he
  have he' : e ∈ (M i j).coeff.support := by
    rw [Finsupp.mem_support_iff] at he ⊢
    intro h0
    apply he
    change -(M i j).coeff e = 0
    rw [h0, neg_zero]
  exact hM i j e he'

/-- Coefficient matrix of `-M` is `-matCoeff M e`. -/
@[simp]
theorem matCoeff_neg {m n : Type*} (M : Matrix m n R[T;T⁻¹]) (e : ℤ) :
    matCoeff (-M) e = -matCoeff M e := by
  ext i j
  rfl

end MatrixSupportRing

section MatrixDet

variable {R : Type*} [CommRing R]

/-- Determinant support bounds and extreme coefficients for a finite square Laurent polynomial
matrix `M : Matrix n n R[T;T⁻¹]` whose entries are supported in `[dmin, dmax]`. -/
theorem det_support_and_extreme_coeff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R[T;T⁻¹]) {dmax dmin : ℤ}
    (hub : ∀ i j, ∀ e ∈ (M i j).coeff.support, e ≤ dmax)
    (hlb : ∀ i j, ∀ e ∈ (M i j).coeff.support, dmin ≤ e) :
    (∀ e ∈ M.det.coeff.support,
        (Fintype.card n : ℤ) * dmin ≤ e ∧ e ≤ (Fintype.card n : ℤ) * dmax) ∧
      M.det.coeff ((Fintype.card n : ℤ) * dmax) = (matCoeff M dmax).det ∧
      M.det.coeff ((Fintype.card n : ℤ) * dmin) = (matCoeff M dmin).det := by
  have hperm : ∀ σ : Equiv.Perm n,
      (∀ e ∈ (Equiv.Perm.sign σ • ∏ i : n, M (σ i) i).coeff.support,
        (Fintype.card n : ℤ) * dmin ≤ e ∧ e ≤ (Fintype.card n : ℤ) * dmax) ∧
      (Equiv.Perm.sign σ • ∏ i : n, M (σ i) i).coeff ((Fintype.card n : ℤ) * dmax) =
        Equiv.Perm.sign σ • ∏ i : n, (matCoeff M dmax) (σ i) i ∧
      (Equiv.Perm.sign σ • ∏ i : n, M (σ i) i).coeff ((Fintype.card n : ℤ) * dmin) =
        Equiv.Perm.sign σ • ∏ i : n, (matCoeff M dmin) (σ i) i := by
    intro σ
    obtain ⟨hsupp, hmax, hmin⟩ := prod_support_and_extreme_coeff
      Finset.univ (fun i : n ↦ M (σ i) i)
      (fun i _ e he ↦ ⟨hlb (σ i) i e he, hub (σ i) i e he⟩)
    rw [Finset.card_univ] at hsupp hmax hmin
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have he' : e ∈ (∏ i : n, M (σ i) i).coeff.support := by
        rw [Finsupp.mem_support_iff] at he ⊢
        intro h0
        apply he
        change Equiv.Perm.sign σ • (∏ i : n, M (σ i) i).coeff e = 0
        rw [h0, smul_zero]
      exact hsupp e he'
    · change Equiv.Perm.sign σ • (∏ i : n, M (σ i) i).coeff ((Fintype.card n : ℤ) * dmax) = _
      rw [hmax]
      rfl
    · change Equiv.Perm.sign σ • (∏ i : n, M (σ i) i).coeff ((Fintype.card n : ℤ) * dmin) = _
      rw [hmin]
      rfl
  rw [Matrix.det_apply, Matrix.det_apply, Matrix.det_apply]
  refine ⟨?_, ?_, ?_⟩
  · exact finset_sum_support_bounds Finset.univ
      (fun σ : Equiv.Perm n ↦ Equiv.Perm.sign σ • ∏ i : n, M (σ i) i)
      (fun σ _ ↦ (hperm σ).1)
  · simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun σ _ ↦ (hperm σ).2.1
  · simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun σ _ ↦ (hperm σ).2.2

/-- Dot-notation determinant support bounds and extreme coefficients from
`MatSupportedIn M dmin dmax` for arbitrary finite square matrices. -/
theorem MatSupportedIn.det_support_and_extreme_coeff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R[T;T⁻¹]} {dmin dmax : ℤ}
    (hM : MatSupportedIn M dmin dmax) :
    (∀ e ∈ M.det.coeff.support,
        (Fintype.card n : ℤ) * dmin ≤ e ∧ e ≤ (Fintype.card n : ℤ) * dmax) ∧
      M.det.coeff ((Fintype.card n : ℤ) * dmax) = (matCoeff M dmax).det ∧
      M.det.coeff ((Fintype.card n : ℤ) * dmin) = (matCoeff M dmin).det :=
  LaurentPolynomial.det_support_and_extreme_coeff M
    (fun i j e he ↦ (hM i j e he).2) (fun i j e he ↦ (hM i j e he).1)

/-- Determinant support bounds and extreme coefficients for a `d × d` Laurent polynomial matrix
`M : Matrix (Fin d) (Fin d) R[T;T⁻¹]`. -/
theorem det_fin_support_and_extreme_coeff {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R[T;T⁻¹]) {dmax dmin : ℤ}
    (hub : ∀ i j, ∀ e ∈ (M i j).coeff.support, e ≤ dmax)
    (hlb : ∀ i j, ∀ e ∈ (M i j).coeff.support, dmin ≤ e) :
    (∀ e ∈ M.det.coeff.support, (d : ℤ) * dmin ≤ e ∧ e ≤ (d : ℤ) * dmax) ∧
      M.det.coeff ((d : ℤ) * dmax) = (matCoeff M dmax).det ∧
      M.det.coeff ((d : ℤ) * dmin) = (matCoeff M dmin).det := by
  simpa only [Fintype.card_fin] using LaurentPolynomial.det_support_and_extreme_coeff M hub hlb

/-- Dot-notation determinant support bounds and extreme coefficients for a `d × d` Laurent
polynomial matrix `M : Matrix (Fin d) (Fin d) R[T;T⁻¹]` satisfying
`MatSupportedIn M dmin dmax`. -/
theorem MatSupportedIn.det_fin_support_and_extreme_coeff {d : ℕ}
    {M : Matrix (Fin d) (Fin d) R[T;T⁻¹]} {dmin dmax : ℤ}
    (hM : MatSupportedIn M dmin dmax) :
    (∀ e ∈ M.det.coeff.support, (d : ℤ) * dmin ≤ e ∧ e ≤ (d : ℤ) * dmax) ∧
      M.det.coeff ((d : ℤ) * dmax) = (matCoeff M dmax).det ∧
      M.det.coeff ((d : ℤ) * dmin) = (matCoeff M dmin).det :=
  LaurentPolynomial.det_fin_support_and_extreme_coeff M
    (fun i j e he ↦ (hM i j e he).2) (fun i j e he ↦ (hM i j e he).1)

end MatrixDet

/-! ### 4. Half-Cover Embedding and Anti-Symmetric Normalization -/

section HalfCover

variable {R : Type*} [CommSemiring R]

/-- Two-fold cover algebra endomorphism `R[T;T⁻¹] →ₐ[R] R[T;T⁻¹]` substituting `T ↦ T^2`. -/
noncomputable def halfCover : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] :=
  TauCeti.laurentEval ((isUnit_T (R := R) 2).unit)

/-- Definitional unfolding of `LaurentPolynomial.halfCover`. -/
theorem halfCover_def :
    (halfCover : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹]) =
      TauCeti.laurentEval ((isUnit_T (R := R) 2).unit) := by
  rfl

private lemma eq_sum_support (P : R[T;T⁻¹]) :
    P = ∑ i ∈ P.coeff.support, C (P.coeff i) * T i := by
  ext e
  simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply', Finset.sum_eq_single e, Finsupp.single_eq_same]
  · intro b _ hb
    rw [Finsupp.single_eq_of_ne' hb]
  · intro he
    rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp he]

private lemma val_isUnit_T_two_unit_inv :
    (((isUnit_T (R := R) 2).unit⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T (-2) := by
  have hunit : (((isUnit_T (R := R) 2).unit : R[T;T⁻¹])) = T 2 :=
    (isUnit_T (R := R) 2).unit_spec
  calc
    (((isUnit_T (R := R) 2).unit⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹])
      = (((isUnit_T (R := R) 2).unit⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) * 1 := by rw [mul_one]
    _ = (((isUnit_T (R := R) 2).unit⁻¹ : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) * (T 2 * T (-2)) := by
        rw [← T_add, add_neg_cancel, T_zero]
    _ = ((((isUnit_T (R := R) 2).unit⁻¹ * (isUnit_T (R := R) 2).unit : R[T;T⁻¹]ˣ) : R[T;T⁻¹])) *
          T (-2) := by
        rw [Units.val_mul, hunit, mul_assoc]
    _ = T (-2) := by
        rw [inv_mul_cancel, Units.val_one, one_mul]

/-- `halfCover` sends `T n` to `T (2 * n)`. -/
@[simp]
theorem halfCover_T (n : ℤ) :
    halfCover (T (R := R) n) = T (R := R) (2 * n) := by
  rw [halfCover, TauCeti.laurentEval_T]
  have hunit : (((isUnit_T (R := R) 2).unit : R[T;T⁻¹])) = T 2 :=
    (isUnit_T (R := R) 2).unit_spec
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, hunit, ← T_add]
    ring_nf
  | pred k ih =>
    rw [sub_eq_add_neg (-(k : ℤ)) 1, zpow_add, zpow_neg_one, Units.val_mul, ih,
      val_isUnit_T_two_unit_inv, ← T_add]
    ring_nf

/-- `halfCover` fixes constants `C r`. -/
theorem halfCover_C (r : R) :
    halfCover (C r) = C r := by
  rw [C_eq_algebraMap, AlgHom.commutes]

/-- `halfCover` commutes with Laurent inversion `invert`. -/
theorem halfCover_invert (P : R[T;T⁻¹]) :
    halfCover (invert P) = invert (halfCover P) := by
  have h1 :
      (invert.toAlgHom.comp (halfCover (R := R))) =
        TauCeti.laurentEval (((isUnit_T (R := R) 2).unit)⁻¹) := by
    apply TauCeti.laurentEval_unique
    change invert (halfCover (T 1)) = _
    rw [halfCover_T, mul_one, invert_T, val_isUnit_T_two_unit_inv]
  rw [halfCover, TauCeti.laurentEval_invert]
  exact (AlgHom.congr_fun h1 P).symm

private lemma halfCover_coeff_eq_sum (P : R[T;T⁻¹]) (e : ℤ) :
    (halfCover P).coeff e =
      ∑ b ∈ P.coeff.support, if 2 * b = e then P.coeff b else 0 := by
  conv_lhs => rw [eq_sum_support P]
  simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, halfCover_C, halfCover_T, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Coefficient at `2 * n` of `halfCover P` equals `P.coeff n`. -/
@[simp]
theorem halfCover_coeff_two_mul (P : R[T;T⁻¹]) (n : ℤ) :
    (halfCover P).coeff (2 * n) = P.coeff n := by
  rw [halfCover_coeff_eq_sum]
  by_cases hn : n ∈ P.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [show 2 * b ≠ 2 * n by omega]
    · intro hnot; exact absurd hn hnot
  · rw [Finsupp.notMem_support_iff.mp hn]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : 2 * b ≠ 2 * n := fun heq ↦ hn (by rwa [show b = n by omega] at hb)
    simp [hne]

/-- Coefficients of `halfCover P` at odd exponents vanish. -/
theorem halfCover_coeff_of_not_even (P : R[T;T⁻¹]) {e : ℤ} (he : ¬ ∃ n : ℤ, e = 2 * n) :
    (halfCover P).coeff e = 0 := by
  rw [halfCover_coeff_eq_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp [show 2 * b ≠ e from fun h ↦ he ⟨b, h.symm⟩]

/-- `halfCover` is injective. -/
theorem halfCover_injective : Function.Injective (halfCover (R := R)) := by
  intro P Q hPQ
  ext n
  have := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (2 * n)) hPQ
  simpa using this

/-- Support bounds and extreme coefficients of `halfCover P` on `[2 * dmin, 2 * dmax]`. -/
theorem halfCover_support_and_extreme_coeff {P : R[T;T⁻¹]} {dmin dmax : ℤ}
    (hub : ∀ e ∈ P.coeff.support, e ≤ dmax) (hlb : ∀ e ∈ P.coeff.support, dmin ≤ e) :
    (∀ e ∈ (halfCover P).coeff.support, 2 * dmin ≤ e ∧ e ≤ 2 * dmax) ∧
      (halfCover P).coeff (2 * dmax) = P.coeff dmax ∧
      (halfCover P).coeff (2 * dmin) = P.coeff dmin := by
  refine ⟨?_, halfCover_coeff_two_mul P dmax, halfCover_coeff_two_mul P dmin⟩
  intro e he
  have heven : ∃ n : ℤ, e = 2 * n := by
    by_contra hnot
    exact Finsupp.mem_support_iff.mp he (halfCover_coeff_of_not_even P hnot)
  obtain ⟨n, rfl⟩ := heven
  have hn : n ∈ P.coeff.support := by
    rw [Finsupp.mem_support_iff, ← halfCover_coeff_two_mul]
    exact Finsupp.mem_support_iff.mp he
  have hlo := hlb n hn; have hhi := hub n hn
  omega

/-- `halfCover` doubles `maxExp`. -/
@[simp]
theorem maxExp_halfCover (P : R[T;T⁻¹]) : maxExp (halfCover P) = 2 * maxExp P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  obtain ⟨hsupp, hmax, _⟩ := halfCover_support_and_extreme_coeff
    (dmin := minExp P) (dmax := maxExp P)
    (fun _ he ↦ (mem_support_bounds he).2) (fun _ he ↦ (mem_support_bounds he).1)
  exact maxExp_eq_of_bounds (hmax ▸ coeff_maxExp_ne_zero hP) (fun e he ↦ (hsupp e he).2)

/-- `halfCover` doubles `minExp`. -/
@[simp]
theorem minExp_halfCover (P : R[T;T⁻¹]) : minExp (halfCover P) = 2 * minExp P := by
  rw [minExp_def, ← halfCover_invert, maxExp_halfCover, maxExp_invert]
  ring

/-- `halfCover` doubles `expSpan`. -/
@[simp]
theorem expSpan_halfCover (P : R[T;T⁻¹]) : expSpan (halfCover P) = 2 * expSpan P := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [coe_expSpan, coe_expSpan, maxExp_halfCover, minExp_halfCover]
  ring

end HalfCover

section AntiSymmetric

variable {R : Type*} [CommRing R]

/-- A Laurent polynomial `P : R[T;T⁻¹]` is anti-symmetric if `invert P = -P`. -/
def IsAntiSymmetric (P : R[T;T⁻¹]) : Prop :=
  invert P = -P

/-- Definitional unfolding of `LaurentPolynomial.IsAntiSymmetric`. -/
theorem isAntiSymmetric_def (P : R[T;T⁻¹]) :
    IsAntiSymmetric P = (invert P = -P) := by
  rfl

/-- Characterization of `LaurentPolynomial.IsAntiSymmetric`. -/
@[simp]
theorem isAntiSymmetric_iff {P : R[T;T⁻¹]} :
    IsAntiSymmetric P ↔ invert P = -P :=
  Iff.rfl

/-- `0` is anti-symmetric. -/
theorem IsAntiSymmetric.zero : IsAntiSymmetric (0 : R[T;T⁻¹]) := by
  simp

/-- Negation preserves `IsAntiSymmetric`. -/
theorem IsAntiSymmetric.neg {P : R[T;T⁻¹]} (h : IsAntiSymmetric P) :
    IsAntiSymmetric (-P) := by
  rw [isAntiSymmetric_iff, map_neg, h]

/-- Addition preserves `IsAntiSymmetric`. -/
theorem IsAntiSymmetric.add {P Q : R[T;T⁻¹]}
    (hP : IsAntiSymmetric P) (hQ : IsAntiSymmetric Q) :
    IsAntiSymmetric (P + Q) := by
  rw [isAntiSymmetric_iff, map_add, hP, hQ, neg_add]

/-- Subtraction preserves `IsAntiSymmetric`. -/
theorem IsAntiSymmetric.sub {P Q : R[T;T⁻¹]}
    (hP : IsAntiSymmetric P) (hQ : IsAntiSymmetric Q) :
    IsAntiSymmetric (P - Q) := by
  rw [isAntiSymmetric_iff, map_sub, hP, hQ]
  ring

/-- Scalar multiplication by `c : R` preserves `IsAntiSymmetric`. -/
theorem IsAntiSymmetric.smul (c : R) {P : R[T;T⁻¹]} (hP : IsAntiSymmetric P) :
    IsAntiSymmetric (c • P) := by
  rw [isAntiSymmetric_iff] at hP ⊢
  rw [show c • P = C c * P from by ext e; simp [coeff_C_mul],
    map_mul, invert_C, hP, mul_neg]

/-- `halfCover` preserves `IsAntiSymmetric`. -/
theorem IsAntiSymmetric.halfCover {P : R[T;T⁻¹]} (hP : IsAntiSymmetric P) :
    IsAntiSymmetric (halfCover P) := by
  rw [isAntiSymmetric_iff] at hP ⊢
  rw [← halfCover_invert, hP, map_neg]

/-- Coefficients of an anti-symmetric Laurent polynomial satisfy `P.coeff (-e) = -P.coeff e`. -/
theorem IsAntiSymmetric.coeff_neg {P : R[T;T⁻¹]} (hP : IsAntiSymmetric P) (e : ℤ) :
    P.coeff (-e) = -P.coeff e := by
  have h := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff e) hP
  simpa [invert_apply] using h

/-- Anti-symmetric normalization via the half-cover embedding: if
`invert P = -T (-(dmax + dmin)) * P`, then `Q := T (-(dmax + dmin)) * halfCover P` is strictly
anti-symmetric (`IsAntiSymmetric Q`), has symmetric extreme exponents `±(dmax - dmin)`, preserves
top and bottom coefficients, and satisfies `expSpan Q = 2 * expSpan P`. -/
theorem exists_antiSymmetric_halfCover_shift {P : R[T;T⁻¹]} {dmax dmin : ℤ}
    (hinv : invert P = -T (R := R) (-(dmax + dmin)) * P)
    (hmax : P.coeff dmax ≠ 0) (hub : ∀ e ∈ P.coeff.support, e ≤ dmax)
    (hmin : P.coeff dmin ≠ 0) (hlb : ∀ e ∈ P.coeff.support, dmin ≤ e) :
    let Q : R[T;T⁻¹] := T (R := R) (-(dmax + dmin)) * halfCover P
    IsAntiSymmetric Q ∧
      maxExp Q = dmax - dmin ∧
      minExp Q = -(dmax - dmin) ∧
      expSpan Q = 2 * expSpan P ∧
      Q.coeff (dmax - dmin) = P.coeff dmax ∧
      Q.coeff (-(dmax - dmin)) = P.coeff dmin := by
  dsimp only
  set Q : R[T;T⁻¹] := T (R := R) (-(dmax + dmin)) * halfCover P
  have hanti : IsAntiSymmetric Q := by
    rw [isAntiSymmetric_iff]
    dsimp only [Q]
    rw [map_mul, invert_T, neg_neg, ← halfCover_invert, hinv, map_mul, map_neg, halfCover_T]
    have hexp : (dmax + dmin) + 2 * -(dmax + dmin) = -(dmax + dmin) := by ring
    calc
      T (dmax + dmin) * (-T (2 * -(dmax + dmin)) * halfCover P)
        = -(T (dmax + dmin) * T (2 * -(dmax + dmin))) * halfCover P := by ring
      _ = -T ((dmax + dmin) + 2 * -(dmax + dmin)) * halfCover P := by rw [← T_add]
      _ = -(T (-(dmax + dmin)) * halfCover P) := by rw [hexp, neg_mul]
  obtain ⟨hhalf_supp, hhalf_max, hhalf_min⟩ := halfCover_support_and_extreme_coeff hub hlb
  obtain ⟨hQ_supp, hQ_max, hQ_min⟩ := T_mul_support_and_extreme_coeff (-(dmax + dmin)) hhalf_supp
  have htop_id : -(dmax + dmin) + 2 * dmax = dmax - dmin := by ring
  have hbot_id : -(dmax + dmin) + 2 * dmin = -(dmax - dmin) := by ring
  rw [htop_id, hhalf_max] at hQ_max
  rw [hbot_id, hhalf_min] at hQ_min
  have hQ_supp' : ∀ e ∈ Q.coeff.support, -(dmax - dmin) ≤ e ∧ e ≤ dmax - dmin := by
    intro e he
    obtain ⟨hlo, hhi⟩ := hQ_supp e he
    exact ⟨by omega, by omega⟩
  have hQ_max_exp : maxExp Q = dmax - dmin :=
    maxExp_eq_of_bounds (hQ_max ▸ hmax) (fun e he ↦ (hQ_supp' e he).2)
  have hQ_min_exp : minExp Q = -(dmax - dmin) :=
    minExp_eq_of_bounds (hQ_min ▸ hmin) (fun e he ↦ (hQ_supp' e he).1)
  have hQ_span : expSpan Q = 2 * expSpan P := by
    rw [show Q = T (R := R) (-(dmax + dmin)) * halfCover P from rfl, expSpan_T_mul,
      expSpan_halfCover]
  exact ⟨hanti, hQ_max_exp, hQ_min_exp, hQ_span, hQ_max, hQ_min⟩

end AntiSymmetric

end LaurentPolynomial
