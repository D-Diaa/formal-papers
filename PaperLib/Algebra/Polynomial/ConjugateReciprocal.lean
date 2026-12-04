module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import PaperLib.FieldTheory.Finite.FrobeniusOrbitPairing
import PaperLib.GroupTheory.SingerCycle.UnitaryHermitian
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Polynomial.XPow.SubC

/-!
# Conjugate-Reciprocal Polynomials and Degree Parity

This module develops the theory of `σ`-conjugate-reciprocal univariate polynomials over arbitrary
fields `K` equipped with a ring endomorphism `σ : K →+* K` and establishes the degree-parity
classification theorems of Fulman–Neumann–Praeger (2005) for irreducible conjugate-reciprocal
polynomials, together with polynomial non-vacuity witnesses over `ℚ` and `GaloisField 2 2`.

## Main declarations

* `Polynomial.monicRev`: monically normalized reversal `C (p.coeff 0)⁻¹ * p.reverse` over a field
  `K`, with `Polynomial.monicRev_def`, `Polynomial.monicRev_apply`, multiplicative/power laws,
  degree/monicity preservation, `(X - 1)^m` cancellation, and reciprocal root duality.
* `Polynomial.sigmaMonicRev`: `σ`-conjugate monic reversal `(p.monicRev).map σ`, with
  `Polynomial.sigmaMonicRev_def`, `Polynomial.sigmaMonicRev_apply`, multiplicativity, and
  involutivity on monic polynomials when `σ` is involutive.
* `Polynomial.IsSigmaConjReciprocal`: predicate `p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.sigmaMonicRev σ = p`
  with `@[simp, grind =] Polynomial.isSigmaConjReciprocal_iff`, multiplicative/power closure,
  `(X - 1)^m` cancellation, and link to `Polynomial.IsSelfReciprocal`.
* `Polynomial.even_natDegree_or_eq_of_irreducible_of_monicRev_eq`,
  `Polynomial.even_natDegree_or_eq_of_irreducible_of_isSigmaConjReciprocal_id`: over any field
  `K`, every irreducible `(RingHom.id K)`-conjugate-reciprocal polynomial has even degree or
  equals `X - 1` or `X + 1`.
* `Polynomial.odd_natDegree_of_irreducible_of_isSigmaConjReciprocal`: over any finite field `E`
  equipped with a quadratic involution `σ`, every irreducible `σ`-conjugate-reciprocal polynomial
  has odd degree.
* `Polynomial.isSigmaConjReciprocal_X_sq_add_one_rat`,
  `Polynomial.isSigmaConjReciprocal_X_add_one_galoisField_two_two`: polynomial non-vacuity
  witnesses in even and odd degree.
-/

public section

namespace Polynomial

/-! ### 1. Monic Normalization of Polynomial Reversal -/

section MonicRev

variable {K : Type*} [Field K] {p q : K[X]}

/-- The monically normalized reversal `C (p.coeff 0)⁻¹ * p.reverse` of a polynomial `p : K[X]`
over a field `K`. When `p.coeff 0 = 0`, Lean's field inverse `0⁻¹ = 0` sends `monicRev p` to
`0`. -/
noncomputable def monicRev (p : K[X]) : K[X] :=
  C (p.coeff 0)⁻¹ * p.reverse

/-- Definitional expansion of `Polynomial.monicRev` as a function. -/
theorem monicRev_def :
    (monicRev : K[X] → K[X]) = fun p ↦ C (p.coeff 0)⁻¹ * p.reverse := by
  rfl

/-- Evaluative formula for `Polynomial.monicRev`. -/
theorem monicRev_apply (p : K[X]) : p.monicRev = C (p.coeff 0)⁻¹ * p.reverse := by
  rfl

/-- The monic reversal of `0` is `0`. -/
@[simp, grind =]
theorem monicRev_zero : (0 : K[X]).monicRev = 0 := by
  rw [monicRev_apply, coeff_zero, inv_zero, map_zero, zero_mul]

/-- Any polynomial with vanishing constant coefficient has monic reversal `0`. -/
theorem monicRev_of_coeff_zero_eq_zero (hp0 : p.coeff 0 = 0) : p.monicRev = 0 := by
  rw [monicRev_apply, hp0, inv_zero, map_zero, zero_mul]

/-- `p.monicRev = 0` if and only if `p.coeff 0 = 0`. -/
theorem monicRev_eq_zero_iff : p.monicRev = 0 ↔ p.coeff 0 = 0 := by
  refine ⟨fun h ↦ ?_, monicRev_of_coeff_zero_eq_zero⟩
  by_contra hp0
  have hne : p ≠ 0 := fun hp ↦ hp0 (by rw [hp, coeff_zero])
  have hC : C (p.coeff 0)⁻¹ ≠ 0 := C_ne_zero.mpr (inv_ne_zero hp0)
  have hrev : p.reverse ≠ 0 := reverse_eq_zero.not.mpr hne
  exact mul_ne_zero hC hrev (by rwa [← monicRev_apply])

/-- `p.monicRev ≠ 0` if and only if `p.coeff 0 ≠ 0`. -/
theorem monicRev_ne_zero_iff : p.monicRev ≠ 0 ↔ p.coeff 0 ≠ 0 :=
  monicRev_eq_zero_iff.not

/-- For any nonzero constant `a : K`, `(C a).monicRev = 1`. -/
theorem monicRev_C {a : K} (ha : a ≠ 0) : (C a).monicRev = 1 := by
  rw [monicRev_apply, coeff_C_zero, reverse_C, ← C_mul, inv_mul_cancel₀ ha, C_1]

/-- The monic reversal of `1` is `1`. -/
@[simp, grind =]
theorem monicRev_one : (1 : K[X]).monicRev = 1 := by
  conv_lhs => rw [← C_1]
  exact monicRev_C one_ne_zero

/-- The monic reversal of `X - 1` is `X - 1`. -/
@[simp, grind =]
theorem monicRev_X_sub_one : (X - 1 : K[X]).monicRev = X - 1 := by
  have hrev : (X - 1 : K[X]).reverse = 1 - X := by
    simpa only [pow_one] using reverse_X_sub_one_pow (R := K) 1
  rw [monicRev_apply, show (X - 1 : K[X]).coeff 0 = -1 by simp, inv_neg, inv_one, hrev,
    C_neg, C_1, neg_one_mul, neg_sub]

/-- The monic reversal of `X + 1` is `X + 1`. -/
@[simp, grind =]
theorem monicRev_X_add_one : (X + 1 : K[X]).monicRev = X + 1 := by
  rw [monicRev_apply, show (X + 1 : K[X]).coeff 0 = 1 by simp, inv_one, C_1, one_mul,
    isSelfReciprocal_X_add_one.reverse_eq]

/-- For any nonzero `a : K`, `(X - C a).monicRev = X - C a⁻¹`. -/
theorem monicRev_X_sub_C {a : K} (ha : a ≠ 0) : (X - C a).monicRev = X - C a⁻¹ := by
  have hrev : (X - C a).reverse = 1 - C a * X := by
    simpa only [pow_one] using reverse_X_sub_C_pow a 1
  have hc0 : (X - C a : K[X]).coeff 0 = -a := by simp
  rw [monicRev_apply, hc0, hrev, inv_neg, C_neg, neg_mul, mul_sub, mul_one, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ ha, C_1, one_mul, neg_sub]

/-- When `p.coeff 0 ≠ 0`, `p.monicRev` has the same degree as `p`. -/
theorem natDegree_monicRev (hp0 : p.coeff 0 ≠ 0) : p.monicRev.natDegree = p.natDegree := by
  have htrail : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hp0)
  rw [monicRev_apply, natDegree_C_mul (inv_ne_zero hp0), reverse_natDegree, htrail, Nat.sub_zero]

/-- When `p.coeff 0 ≠ 0`, `p.monicRev` is monic. -/
theorem monic_monicRev (hp0 : p.coeff 0 ≠ 0) : p.monicRev.Monic := by
  have htrail : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hp0)
  have hrev_deg : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrev_lc : p.reverse.leadingCoeff = p.coeff 0 := by
    rw [leadingCoeff, hrev_deg, reverse, coeff_reflect_self]
  rw [monicRev_apply]
  exact monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hrev_lc, inv_mul_cancel₀ hp0])

/-- The constant coefficient of `p.monicRev` equals `(p.coeff 0)⁻¹ * p.leadingCoeff`. -/
theorem coeff_zero_monicRev (p : K[X]) :
    p.monicRev.coeff 0 = (p.coeff 0)⁻¹ * p.leadingCoeff := by
  rw [monicRev_apply, coeff_C_mul, coeff_zero_reverse]

/-- `Polynomial.monicRev` is multiplicative on `K[X]`. -/
theorem monicRev_mul (p q : K[X]) : (p * q).monicRev = p.monicRev * q.monicRev := by
  by_cases hp0 : p.coeff 0 = 0
  · have hpq0 : (p * q).coeff 0 = 0 := by rw [mul_coeff_zero, hp0, zero_mul]
    rw [monicRev_of_coeff_zero_eq_zero hpq0, monicRev_of_coeff_zero_eq_zero hp0, zero_mul]
  by_cases hq0 : q.coeff 0 = 0
  · have hpq0 : (p * q).coeff 0 = 0 := by rw [mul_coeff_zero, hq0, mul_zero]
    rw [monicRev_of_coeff_zero_eq_zero hpq0, monicRev_of_coeff_zero_eq_zero hq0, mul_zero]
  rw [monicRev_apply, monicRev_apply, monicRev_apply, mul_coeff_zero, mul_inv, C_mul,
    reverse_mul_of_domain]
  ring

/-- `Polynomial.monicRev` commutes with natural-number powers on `K[X]`. -/
theorem monicRev_pow (p : K[X]) (n : ℕ) : (p ^ n).monicRev = p.monicRev ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, monicRev_one]
  | succ n ih => rw [pow_succ, pow_succ, monicRev_mul, ih]

/-- Applying `Polynomial.monicRev` twice to `p` with `p.coeff 0 ≠ 0` yields
`C p.leadingCoeff⁻¹ * p`. -/
theorem monicRev_monicRev (hp0 : p.coeff 0 ≠ 0) :
    p.monicRev.monicRev = C p.leadingCoeff⁻¹ * p := by
  have htrail : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hp0)
  have hrev_deg : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrev_rev : p.reverse.reverse = p := by rw [reverse, hrev_deg, reverse, reflect_reflect]
  have hmrev_rev : p.monicRev.reverse = C (p.coeff 0)⁻¹ * p := by
    rw [monicRev_apply, reverse_mul_of_domain, reverse_C, hrev_rev]
  rw [monicRev_apply, coeff_zero_monicRev, hmrev_rev, mul_inv, inv_inv, C_mul, ← mul_assoc,
    ← C_mul, ← C_mul]
  have hc : (p.coeff 0 * p.leadingCoeff⁻¹) * (p.coeff 0)⁻¹ = p.leadingCoeff⁻¹ := by
    rw [mul_comm (p.coeff 0), mul_assoc, mul_inv_cancel₀ hp0, mul_one]
  rw [hc]

/-- If `p` is monic and `p.coeff 0 ≠ 0`, then `p.monicRev.monicRev = p`. -/
theorem monicRev_monicRev_of_monic (hmon : p.Monic) (hp0 : p.coeff 0 ≠ 0) :
    p.monicRev.monicRev = p := by
  rw [monicRev_monicRev hp0, hmon.leadingCoeff, inv_one, C_1, one_mul]

/-- When `p.coeff 0 ≠ 0`, `p.monicRev = p` if and only if `p.reverse = C (p.coeff 0) * p`. -/
theorem monicRev_eq_self_iff (hp0 : p.coeff 0 ≠ 0) :
    p.monicRev = p ↔ p.reverse = C (p.coeff 0) * p := by
  rw [monicRev_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc p.reverse
        = C (p.coeff 0) * (C (p.coeff 0)⁻¹ * p.reverse) := by
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hp0, C_1, one_mul]
      _ = C (p.coeff 0) * p := by rw [h]
  · rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hp0, C_1, one_mul]

/-- When `p.coeff 0 = 1`, `p.monicRev` coincides with `p.reverse`. -/
theorem monicRev_eq_reverse_of_coeff_zero_eq_one (hp0 : p.coeff 0 = 1) :
    p.monicRev = p.reverse := by
  rw [monicRev_apply, hp0, inv_one, C_1, one_mul]

/-- When `p.coeff 0 = 1`, `p` is self-reciprocal if and only if `p.monicRev = p`. -/
theorem isSelfReciprocal_iff_monicRev_eq (hp0 : p.coeff 0 = 1) :
    p.IsSelfReciprocal ↔ p.monicRev = p := by
  rw [isSelfReciprocal_iff, monicRev_eq_reverse_of_coeff_zero_eq_one hp0]

/-- Every monic self-reciprocal polynomial satisfies `p.monicRev = p`. -/
theorem IsSelfReciprocal.monicRev_eq (hsr : p.IsSelfReciprocal) (hmon : p.Monic) :
    p.monicRev = p :=
  (isSelfReciprocal_iff_monicRev_eq
    (hsr.coeff_zero_eq_leadingCoeff.trans hmon.leadingCoeff)).mp hsr

/-- Cancelling `(X - 1) ^ m` from `((X - 1) ^ m * c).monicRev = (X - 1) ^ m * c`. -/
theorem monicRev_eq_of_X_sub_one_pow_mul {m : ℕ} {c : K[X]}
    (h : ((X - 1) ^ m * c).monicRev = (X - 1) ^ m * c) : c.monicRev = c := by
  rw [monicRev_mul, monicRev_pow, monicRev_X_sub_one] at h
  exact mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero 1)) h

/-- Cancelling `(X + 1) ^ m` from `((X + 1) ^ m * c).monicRev = (X + 1) ^ m * c`. -/
theorem monicRev_eq_of_X_add_one_pow_mul {m : ℕ} {c : K[X]}
    (h : ((X + 1) ^ m * c).monicRev = (X + 1) ^ m * c) : c.monicRev = c := by
  have hne : (X + 1 : K[X]) ≠ 0 := fun h0 ↦ by
    have hdeg := congrArg natDegree h0
    rw [← C_1, natDegree_X_add_C, natDegree_zero] at hdeg
    exact one_ne_zero hdeg
  rw [monicRev_mul, monicRev_pow, monicRev_X_add_one] at h
  exact mul_left_cancel₀ (pow_ne_zero m hne) h

/-- Reciprocal root duality along any field homomorphism `f : K →+* L`: when `p.coeff 0 ≠ 0` and
`x ≠ 0` in `L`, `(p.monicRev).eval₂ f x = 0 ↔ p.eval₂ f x⁻¹ = 0`. -/
theorem eval₂_monicRev_eq_zero_iff {L : Type*} [Field L] (f : K →+* L) {p : K[X]}
    (hp0 : p.coeff 0 ≠ 0) {x : L} (hx : x ≠ 0) :
    p.monicRev.eval₂ f x = 0 ↔ p.eval₂ f x⁻¹ = 0 := by
  rw [monicRev_apply, eval₂_mul, eval₂_C,
    mul_eq_zero_iff_left ((_root_.map_ne_zero f).mpr (inv_ne_zero hp0))]
  simpa only [inv_inv] using p.eval₂_inv_reverse_eq_zero_iff f (inv_ne_zero hx)

/-- Reciprocal root duality in an extension field `L / K`: when `p.coeff 0 ≠ 0` and `x ≠ 0`
in `L`, `(p.monicRev).aeval x = 0 ↔ p.aeval x⁻¹ = 0`. -/
theorem aeval_monicRev_eq_zero_iff {L : Type*} [Field L] [Algebra K L] {p : K[X]}
    (hp0 : p.coeff 0 ≠ 0) {x : L} (hx : x ≠ 0) :
    p.monicRev.aeval x = 0 ↔ p.aeval x⁻¹ = 0 :=
  eval₂_monicRev_eq_zero_iff (algebraMap K L) hp0 hx

/-- Reciprocal root duality over `K`: when `p.coeff 0 ≠ 0` and `x ≠ 0`,
`p.monicRev.eval x = 0 ↔ p.eval x⁻¹ = 0`. -/
theorem eval_monicRev_eq_zero_iff (hp0 : p.coeff 0 ≠ 0) {x : K} (hx : x ≠ 0) :
    p.monicRev.eval x = 0 ↔ p.eval x⁻¹ = 0 :=
  eval₂_monicRev_eq_zero_iff (RingHom.id K) hp0 hx

end MonicRev

/-! ### 2. `σ`-Conjugate Monic Reversal and Predicate `IsSigmaConjReciprocal` -/

section SigmaMonicRev

variable {K : Type*} [Field K] {σ : K →+* K} {p q : K[X]}

/-- The `σ`-conjugate monically normalized reversal `(p.monicRev).map σ` of `p : K[X]` along
`σ : K →+* K`. -/
noncomputable def sigmaMonicRev (σ : K →+* K) (p : K[X]) : K[X] :=
  p.monicRev.map σ

/-- Definitional expansion of `Polynomial.sigmaMonicRev` as a function. -/
theorem sigmaMonicRev_def (σ : K →+* K) :
    (sigmaMonicRev σ : K[X] → K[X]) = fun p ↦ p.monicRev.map σ := by
  rfl

/-- Evaluative formula for `Polynomial.sigmaMonicRev`. -/
theorem sigmaMonicRev_apply (σ : K →+* K) (p : K[X]) : p.sigmaMonicRev σ = p.monicRev.map σ := by
  rfl

/-- Along the identity endomorphism, `Polynomial.sigmaMonicRev` reduces to
`Polynomial.monicRev`. -/
@[simp, grind =]
theorem sigmaMonicRev_id (p : K[X]) : p.sigmaMonicRev (RingHom.id K) = p.monicRev := by
  rw [sigmaMonicRev_apply, map_id]

/-- The `σ`-conjugate monic reversal of `0` is `0`. -/
@[simp, grind =]
theorem sigmaMonicRev_zero (σ : K →+* K) : (0 : K[X]).sigmaMonicRev σ = 0 := by
  rw [sigmaMonicRev_apply, monicRev_zero, Polynomial.map_zero]

/-- Any polynomial with vanishing constant coefficient has `σ`-conjugate monic reversal `0`. -/
theorem sigmaMonicRev_of_coeff_zero_eq_zero (σ : K →+* K) (hp0 : p.coeff 0 = 0) :
    p.sigmaMonicRev σ = 0 := by
  rw [sigmaMonicRev_apply, monicRev_of_coeff_zero_eq_zero hp0, Polynomial.map_zero]

/-- `p.sigmaMonicRev σ = 0` if and only if `p.coeff 0 = 0`. -/
theorem sigmaMonicRev_eq_zero_iff : p.sigmaMonicRev σ = 0 ↔ p.coeff 0 = 0 := by
  rw [sigmaMonicRev_apply, Polynomial.map_eq_zero_iff σ.injective, monicRev_eq_zero_iff]

/-- `p.sigmaMonicRev σ ≠ 0` if and only if `p.coeff 0 ≠ 0`. -/
theorem sigmaMonicRev_ne_zero_iff : p.sigmaMonicRev σ ≠ 0 ↔ p.coeff 0 ≠ 0 :=
  sigmaMonicRev_eq_zero_iff.not

/-- The `σ`-conjugate monic reversal of `1` is `1`. -/
@[simp, grind =]
theorem sigmaMonicRev_one (σ : K →+* K) : (1 : K[X]).sigmaMonicRev σ = 1 := by
  rw [sigmaMonicRev_apply, monicRev_one, Polynomial.map_one]

/-- The `σ`-conjugate monic reversal of `X - 1` is `X - 1`. -/
@[simp, grind =]
theorem sigmaMonicRev_X_sub_one (σ : K →+* K) : (X - 1 : K[X]).sigmaMonicRev σ = X - 1 := by
  rw [sigmaMonicRev_apply, monicRev_X_sub_one, Polynomial.map_sub, map_X, Polynomial.map_one]

/-- The `σ`-conjugate monic reversal of `X + 1` is `X + 1`. -/
@[simp, grind =]
theorem sigmaMonicRev_X_add_one (σ : K →+* K) : (X + 1 : K[X]).sigmaMonicRev σ = X + 1 := by
  rw [sigmaMonicRev_apply, monicRev_X_add_one, Polynomial.map_add, map_X, Polynomial.map_one]

/-- For any nonzero `a : K`, `(X - C a).sigmaMonicRev σ = X - C (σ a⁻¹)`. -/
theorem sigmaMonicRev_X_sub_C {a : K} (ha : a ≠ 0) :
    (X - C a).sigmaMonicRev σ = X - C (σ a⁻¹) := by
  rw [sigmaMonicRev_apply, monicRev_X_sub_C ha, Polynomial.map_sub, map_X, map_C]

/-- When `p.coeff 0 ≠ 0`, `p.sigmaMonicRev σ` is monic. -/
theorem monic_sigmaMonicRev (σ : K →+* K) (hp0 : p.coeff 0 ≠ 0) :
    (p.sigmaMonicRev σ).Monic := by
  rw [sigmaMonicRev_apply]
  exact (monic_monicRev hp0).map σ

/-- When `p.coeff 0 ≠ 0`, `(p.sigmaMonicRev σ).natDegree = p.natDegree`. -/
theorem natDegree_sigmaMonicRev (σ : K →+* K) (hp0 : p.coeff 0 ≠ 0) :
    (p.sigmaMonicRev σ).natDegree = p.natDegree := by
  rw [sigmaMonicRev_apply, (monic_monicRev hp0).natDegree_map, natDegree_monicRev hp0]

/-- `Polynomial.sigmaMonicRev σ` is multiplicative on `K[X]`. -/
theorem sigmaMonicRev_mul (σ : K →+* K) (p q : K[X]) :
    (p * q).sigmaMonicRev σ = p.sigmaMonicRev σ * q.sigmaMonicRev σ := by
  rw [sigmaMonicRev_apply, monicRev_mul, Polynomial.map_mul, ← sigmaMonicRev_apply,
    ← sigmaMonicRev_apply]

/-- `Polynomial.sigmaMonicRev σ` commutes with natural-number powers on `K[X]`. -/
theorem sigmaMonicRev_pow (σ : K →+* K) (p : K[X]) (n : ℕ) :
    (p ^ n).sigmaMonicRev σ = (p.sigmaMonicRev σ) ^ n := by
  rw [sigmaMonicRev_apply, monicRev_pow, Polynomial.map_pow, ← sigmaMonicRev_apply]

/-- When `σ` is involutive, `p` is monic, and `p.coeff 0 ≠ 0`, `sigmaMonicRev σ` is an
involution at `p`. -/
theorem sigmaMonicRev_sigmaMonicRev_of_monic (hσ : Function.Involutive σ) (hmon : p.Monic)
    (hp0 : p.coeff 0 ≠ 0) : (p.sigmaMonicRev σ).sigmaMonicRev σ = p := by
  have hmrev_rev_map : (p.monicRev.map σ).reverse = p.monicRev.reverse.map σ := by
    rw [reverse, reverse, (monic_monicRev hp0).natDegree_map, reflect_map]
  have hσ_comp : σ.comp σ = RingHom.id K := RingHom.ext hσ
  rw [sigmaMonicRev_apply, sigmaMonicRev_apply, monicRev_apply, hmrev_rev_map, coeff_map,
    ← map_inv₀, ← map_C, ← Polynomial.map_mul, ← monicRev_apply,
    monicRev_monicRev_of_monic hmon hp0, map_map, hσ_comp, map_id]

/-- Cancelling `(X - 1) ^ m` from `((X - 1) ^ m * c).sigmaMonicRev σ = (X - 1) ^ m * c`. -/
theorem sigmaMonicRev_eq_of_X_sub_one_pow_mul {m : ℕ} {c : K[X]}
    (h : ((X - 1) ^ m * c).sigmaMonicRev σ = (X - 1) ^ m * c) : c.sigmaMonicRev σ = c := by
  rw [sigmaMonicRev_mul, sigmaMonicRev_pow, sigmaMonicRev_X_sub_one] at h
  exact mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero 1)) h

end SigmaMonicRev

section IsSigmaConjReciprocal

variable {K : Type*} [Field K] {σ : K →+* K} {p q : K[X]}

/-- A polynomial `p : K[X]` over a field `K` is `σ`-conjugate-reciprocal with respect to
`σ : K →+* K` if it is monic, has nonzero constant coefficient, and equals its `σ`-conjugate
monic reversal `p.sigmaMonicRev σ`. -/
def IsSigmaConjReciprocal (σ : K →+* K) (p : K[X]) : Prop :=
  p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.sigmaMonicRev σ = p

/-- Definitional expansion of `Polynomial.IsSigmaConjReciprocal`. -/
theorem isSigmaConjReciprocal_def (σ : K →+* K) :
    (IsSigmaConjReciprocal (K := K) σ) =
      fun p ↦ p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.sigmaMonicRev σ = p := by
  rfl

/-- Characterization of `Polynomial.IsSigmaConjReciprocal`. -/
@[simp, grind =]
theorem isSigmaConjReciprocal_iff :
    p.IsSigmaConjReciprocal σ ↔ p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.sigmaMonicRev σ = p := by
  rfl

/-- Any `σ`-conjugate-reciprocal polynomial is monic. -/
theorem IsSigmaConjReciprocal.monic (hp : p.IsSigmaConjReciprocal σ) : p.Monic :=
  hp.1

/-- Any `σ`-conjugate-reciprocal polynomial has nonzero constant coefficient. -/
theorem IsSigmaConjReciprocal.coeff_zero_ne_zero (hp : p.IsSigmaConjReciprocal σ) :
    p.coeff 0 ≠ 0 :=
  hp.2.1

/-- Any `σ`-conjugate-reciprocal polynomial satisfies `p.sigmaMonicRev σ = p`. -/
theorem IsSigmaConjReciprocal.sigmaMonicRev_eq (hp : p.IsSigmaConjReciprocal σ) :
    p.sigmaMonicRev σ = p :=
  hp.2.2

/-- Any `σ`-conjugate-reciprocal polynomial is nonzero. -/
theorem IsSigmaConjReciprocal.ne_zero (hp : p.IsSigmaConjReciprocal σ) : p ≠ 0 :=
  hp.monic.ne_zero

/-- Any `σ`-conjugate-reciprocal polynomial does not vanish at `0`. -/
theorem IsSigmaConjReciprocal.eval_zero_ne_zero (hp : p.IsSigmaConjReciprocal σ) :
    p.eval 0 ≠ 0 :=
  coeff_zero_eq_eval_zero p ▸ hp.coeff_zero_ne_zero

/-- For any `σ`-conjugate-reciprocal polynomial `p : K[X]`, `p.coeff 0 * σ (p.coeff 0) = 1`. -/
theorem IsSigmaConjReciprocal.coeff_zero_mul_sigma (hp : p.IsSigmaConjReciprocal σ) :
    p.coeff 0 * σ (p.coeff 0) = 1 := by
  have h0 := congrArg (fun f : K[X] ↦ f.coeff 0) hp.sigmaMonicRev_eq
  rw [sigmaMonicRev_apply, coeff_map, coeff_zero_monicRev,
    hp.monic.leadingCoeff, mul_one, map_inv₀] at h0
  calc p.coeff 0 * σ (p.coeff 0)
      = (σ (p.coeff 0))⁻¹ * σ (p.coeff 0) := by conv_lhs => arg 1; rw [← h0]
    _ = 1 := inv_mul_cancel₀ ((_root_.map_ne_zero σ).mpr hp.coeff_zero_ne_zero)

/-- The constant polynomial `1 : K[X]` is `σ`-conjugate-reciprocal for every `σ : K →+* K`. -/
theorem IsSigmaConjReciprocal.one (σ : K →+* K) : (1 : K[X]).IsSigmaConjReciprocal σ :=
  ⟨monic_one, by simp, sigmaMonicRev_one σ⟩

/-- `X - 1 : K[X]` is `σ`-conjugate-reciprocal for every `σ : K →+* K`. -/
theorem IsSigmaConjReciprocal.X_sub_one (σ : K →+* K) : (X - 1 : K[X]).IsSigmaConjReciprocal σ :=
  ⟨by rw [← C_1]; exact monic_X_sub_C 1, by simp, sigmaMonicRev_X_sub_one σ⟩

/-- `X + 1 : K[X]` is `σ`-conjugate-reciprocal for every `σ : K →+* K`. -/
theorem IsSigmaConjReciprocal.X_add_one (σ : K →+* K) : (X + 1 : K[X]).IsSigmaConjReciprocal σ :=
  ⟨by rw [← C_1]; exact monic_X_add_C 1, by simp, sigmaMonicRev_X_add_one σ⟩

/-- The product of two `σ`-conjugate-reciprocal polynomials is `σ`-conjugate-reciprocal. -/
theorem IsSigmaConjReciprocal.mul (hp : p.IsSigmaConjReciprocal σ)
    (hq : q.IsSigmaConjReciprocal σ) : (p * q).IsSigmaConjReciprocal σ :=
  ⟨hp.monic.mul hq.monic, by
    rw [mul_coeff_zero]
    exact mul_ne_zero hp.coeff_zero_ne_zero hq.coeff_zero_ne_zero,
    by rw [sigmaMonicRev_mul, hp.sigmaMonicRev_eq, hq.sigmaMonicRev_eq]⟩

/-- Any natural power of a `σ`-conjugate-reciprocal polynomial is `σ`-conjugate-reciprocal. -/
theorem IsSigmaConjReciprocal.pow (hp : p.IsSigmaConjReciprocal σ) (n : ℕ) :
    (p ^ n).IsSigmaConjReciprocal σ := by
  induction n with
  | zero => rw [pow_zero]; exact IsSigmaConjReciprocal.one σ
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- Cancellation of `(X - 1) ^ m` for `IsSigmaConjReciprocal`: if `(X - 1) ^ m * c` is
`σ`-conjugate-reciprocal and `c` is monic, then `c` is `σ`-conjugate-reciprocal. -/
theorem IsSigmaConjReciprocal.of_X_sub_one_pow_mul {m : ℕ} {c : K[X]}
    (h : ((X - 1) ^ m * c).IsSigmaConjReciprocal σ) (hc : c.Monic) :
    c.IsSigmaConjReciprocal σ := by
  refine ⟨hc, fun hc0 ↦ h.coeff_zero_ne_zero ?_,
    sigmaMonicRev_eq_of_X_sub_one_pow_mul h.sigmaMonicRev_eq⟩
  rw [mul_coeff_zero, hc0, mul_zero]

/-- For `σ = RingHom.id K`, `p.IsSigmaConjReciprocal (RingHom.id K)` reduces to
`p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.monicRev = p`. -/
theorem isSigmaConjReciprocal_id_iff :
    p.IsSigmaConjReciprocal (RingHom.id K) ↔ p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.monicRev = p := by
  rw [isSigmaConjReciprocal_iff, sigmaMonicRev_id]

/-- When `p` is monic with `p.coeff 0 = 1`, `p.IsSigmaConjReciprocal (RingHom.id K)` is
equivalent to `p.IsSelfReciprocal`. -/
theorem isSigmaConjReciprocal_id_iff_isSelfReciprocal (hmon : p.Monic) (hp0 : p.coeff 0 = 1) :
    p.IsSigmaConjReciprocal (RingHom.id K) ↔ p.IsSelfReciprocal := by
  rw [isSigmaConjReciprocal_id_iff, isSelfReciprocal_iff_monicRev_eq hp0]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hmon, by simp [hp0], h⟩⟩

/-- `0 : K[X]` is not `σ`-conjugate-reciprocal. -/
theorem not_isSigmaConjReciprocal_zero (σ : K →+* K) : ¬ (0 : K[X]).IsSigmaConjReciprocal σ :=
  fun h ↦ h.ne_zero rfl

/-- `X : K[X]` is not `σ`-conjugate-reciprocal. -/
theorem not_isSigmaConjReciprocal_X (σ : K →+* K) : ¬ (X : K[X]).IsSigmaConjReciprocal σ :=
  fun h ↦ h.coeff_zero_ne_zero coeff_X_zero

end IsSigmaConjReciprocal

/-! ### 3. Degree Parity for Irreducible Conjugate-Reciprocal Polynomials -/

section DegreeParity

/-- Over an arbitrary field `K`, every monic irreducible polynomial `p : K[X]` satisfying
`p.monicRev = p` either has even degree or equals `X - 1` or `X + 1`. -/
theorem even_natDegree_or_eq_of_irreducible_of_monicRev_eq {K : Type*} [Field K] {p : K[X]}
    (hp_mon : p.Monic) (hp_irr : Irreducible p) (hrev : p.monicRev = p) :
    Even p.natDegree ∨ p = X - 1 ∨ p = X + 1 := by
  have hp0 : p.coeff 0 ≠ 0 := fun hc ↦ hp_mon.ne_zero (hrev ▸ monicRev_of_coeff_zero_eq_zero hc)
  have hc0_inv : (p.coeff 0)⁻¹ = p.coeff 0 := by
    have h := congrArg (fun f : K[X] ↦ f.coeff 0) hrev
    rwa [coeff_zero_monicRev, hp_mon.leadingCoeff, mul_one] at h
  have hc0_sq : p.coeff 0 * p.coeff 0 = 1 := by
    conv_lhs => rhs; rw [← hc0_inv]
    exact mul_inv_cancel₀ hp0
  rcases Nat.even_or_odd p.natDegree with hEven | hOdd
  · exact Or.inl hEven
  · rcases mul_self_eq_one_iff.mp hc0_sq with hc1 | hc1
    · have hsr : p.IsSelfReciprocal := (isSelfReciprocal_iff_monicRev_eq hc1).mpr hrev
      have hdvd : X + 1 ∣ p := hsr.X_add_one_dvd_of_odd hOdd
      have hX1 : (X + 1 : K[X]) = X - C (-1) := by simp [sub_eq_add_neg]
      have hX1_mon : (X + 1 : K[X]).Monic := hX1 ▸ monic_X_sub_C (-1)
      have hX1_irr : Irreducible (X + 1 : K[X]) := hX1 ▸ irreducible_X_sub_C (-1)
      exact Or.inr (Or.inr (eq_of_monic_of_associated hp_mon hX1_mon
        (associated_of_dvd_dvd (hX1_irr.dvd_symm hp_irr hdvd) hdvd)))
    · by_cases h2 : (2 : K) = 0
      · have hneg1 : (-1 : K) = 1 :=
          neg_eq_iff_add_eq_zero.mpr (by simpa [one_add_one_eq_two] using h2)
        have hc1' : p.coeff 0 = 1 := hc1.trans hneg1
        have hsr : p.IsSelfReciprocal := (isSelfReciprocal_iff_monicRev_eq hc1').mpr hrev
        have hdvd : X + 1 ∣ p := hsr.X_add_one_dvd_of_odd hOdd
        have hX1 : (X + 1 : K[X]) = X - C (-1) := by simp [sub_eq_add_neg]
        have hX1_mon : (X + 1 : K[X]).Monic := hX1 ▸ monic_X_sub_C (-1)
        have hX1_irr : Irreducible (X + 1 : K[X]) := hX1 ▸ irreducible_X_sub_C (-1)
        exact Or.inr (Or.inr (eq_of_monic_of_associated hp_mon hX1_mon
          (associated_of_dvd_dvd (hX1_irr.dvd_symm hp_irr hdvd) hdvd)))
      · have hrev_neg : p.reverse = -p := by
          have h := hrev
          rw [monicRev_apply, hc1, inv_neg, inv_one, C_neg, C_1, neg_one_mul] at h
          exact neg_eq_iff_eq_neg.mp h
        have heval1 : p.eval 1 = -p.eval 1 := by
          have h1 := eval_reverse_of_ne_zero p (one_ne_zero (α := K))
          rw [one_pow, one_mul, inv_one, hrev_neg, eval_neg] at h1
          exact h1.symm
        have hroot1 : p.eval 1 = 0 := by
          have h2ev : (2 : K) * p.eval 1 = 0 := by
            rw [two_mul]
            exact add_eq_zero_iff_eq_neg.mpr heval1
          exact (mul_eq_zero.mp h2ev).resolve_left h2
        have hdvd : X - 1 ∣ p := by
          rw [← C_1, dvd_iff_isRoot, IsRoot.def]
          exact hroot1
        have hX1_mon : (X - 1 : K[X]).Monic := by rw [← C_1]; exact monic_X_sub_C 1
        have hX1_irr : Irreducible (X - 1 : K[X]) := by rw [← C_1]; exact irreducible_X_sub_C 1
        exact Or.inr (Or.inl (eq_of_monic_of_associated hp_mon hX1_mon
          (associated_of_dvd_dvd (hX1_irr.dvd_symm hp_irr hdvd) hdvd)))

/-- Over an arbitrary field `K`, every irreducible `(RingHom.id K)`-conjugate-reciprocal
polynomial either has even degree or equals `X - 1` or `X + 1`. -/
theorem even_natDegree_or_eq_of_irreducible_of_isSigmaConjReciprocal_id {K : Type*} [Field K]
    {p : K[X]} (hp_irr : Irreducible p) (hcr : p.IsSigmaConjReciprocal (RingHom.id K)) :
    Even p.natDegree ∨ p = X - 1 ∨ p = X + 1 :=
  even_natDegree_or_eq_of_irreducible_of_monicRev_eq hcr.monic hp_irr
    (by simpa [sigmaMonicRev_id] using hcr.sigmaMonicRev_eq)

/-- Over any finite field `E` equipped with a quadratic involution `σ : E →+* E`, every
irreducible `σ`-conjugate-reciprocal polynomial `p : E[X]` has odd degree. -/
theorem odd_natDegree_of_irreducible_of_isSigmaConjReciprocal {E : Type*} [Field E] [Finite E]
    {σ : E →+* E} [hinv : FiniteField.IsQuadraticInvolution σ] {p : E[X]}
    (hp_irr : Irreducible p) (hcr : p.IsSigmaConjReciprocal σ) : Odd p.natDegree := by
  let instStar : StarRing E :=
    { star := σ
      star_involutive := hinv.involutive
      star_mul := fun x y ↦ by rw [map_mul, mul_comm]
      star_add := σ.map_add }
  have hstar_eq : starRingEnd E = σ := RingHom.ext fun _ ↦ rfl
  have instQuad : FiniteField.IsQuadraticInvolution (starRingEnd E) := hstar_eq ▸ hinv
  have hp_mon : p.Monic := hcr.monic
  have hp0 : p.coeff 0 ≠ 0 := hcr.coeff_zero_ne_zero
  have hp_ne : p ≠ 0 := hp_mon.ne_zero
  have instIrr : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  let bL := AdjoinRoot.powerBasisAux' hp_mon
  have instFin : Finite L := Finite.of_equiv (Fin p.natDegree → E) bL.equivFun.symm
  have hfinrank : Module.finrank E L = p.natDegree := by
    rw [Module.finrank_eq_card_basis bL, Fintype.card_fin]
  let α : L := AdjoinRoot.root p
  have hmin : minpoly E α = p := by
    rw [AdjoinRoot.minpoly_root hp_ne, hp_mon.leadingCoeff, inv_one, C_1, mul_one]
  have haeval_p : p.aeval α = 0 := AdjoinRoot.eval₂_root p
  have hα0 : α ≠ 0 := by
    intro h0
    have hev := haeval_p
    rw [h0, aeval_def, eval₂_at_zero] at hev
    exact hp0 ((algebraMap E L).injective (hev.trans (map_zero _).symm))
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  let τ := SingerCycle.qFrobEquiv E L
  have hτ_apply (x : L) : τ x = x ^ q := SingerCycle.qFrobEquiv_apply E L x
  have hτ_alg (c : E) : τ (algebraMap E L c) = algebraMap E L (σ c) := by
    exact (SingerCycle.qFrobEquiv_algebraMap E L c).trans rfl
  have hrev_eval : p.monicRev.aeval α⁻¹ = 0 :=
    (aeval_monicRev_eq_zero_iff (L := L) hp0 (inv_ne_zero hα0)).mpr (by simpa using haeval_p)
  have haeval_conj : p.aeval ((α ^ q)⁻¹) = 0 := by
    have h0 := congrArg (fun z ↦ τ.toRingHom z) hrev_eval
    rw [map_zero, aeval_def, hom_eval₂] at h0
    have hcomp : τ.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp σ := by
      ext c
      exact hτ_alg c
    have hτ_inv : τ.toRingHom α⁻¹ = (α ^ q)⁻¹ := by
      change τ α⁻¹ = (α ^ q)⁻¹
      rw [map_inv₀, hτ_apply]
    rw [hcomp, ← eval₂_map, ← sigmaMonicRev_apply, hcr.sigmaMonicRev_eq, hτ_inv,
      ← aeval_def] at h0
    exact h0
  have haeval_min : (minpoly E α).aeval ((α ^ q)⁻¹) = 0 := hmin.symm ▸ haeval_conj
  obtain ⟨k, hk, hpow⟩ := SingerCycle.eq_pow_of_minpoly_root haeval_min
  have hn_pos : 0 < p.natDegree := by omega
  have hcardE : Nat.card E = q ^ 2 :=
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)
  have hα_fix : α ^ (Nat.card E ^ p.natDegree) = α := by
    rw [← hfinrank, ← Module.natCard_eq_pow_finrank (K := E) (V := L)]
    let instFintype := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card α
  have horb : FiniteField.frobeniusOrbitDeg (Nat.card E) p.natDegree α = p.natDegree := by
    rw [FiniteField.frobeniusOrbitDeg_eq_natDegree_minpoly hn_pos hα_fix, hmin]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hq1 : α ^ q = α⁻¹ := by
      simpa using congrArg Inv.inv hpow
    have hq2 : α ^ (Nat.card E ^ 1) = α := by
      rw [pow_one, hcardE, sq, pow_mul, hq1, inv_pow, hq1, inv_inv]
    have hdvd1 := (FiniteField.pow_pow_eq_self_iff_frobeniusOrbitDeg_dvd hn_pos hα_fix 1).mp hq2
    rw [horb] at hdvd1
    rw [Nat.dvd_one.mp hdvd1]
    exact odd_one
  · have hx_eq : α ^ (q ^ (2 * k)) = (α ^ q)⁻¹ := hpow.symm
    have hxq : (α ^ (q ^ (2 * k))) ^ q = (α ^ (q ^ 2))⁻¹ := by
      rw [hx_eq, inv_pow, ← pow_mul, ← sq]
    have hx_self : (α ^ (q ^ (2 * k))) ^ (q ^ (2 * k)) = α ^ (q ^ 2) := by
      calc (α ^ (q ^ (2 * k))) ^ (q ^ (2 * k))
          = ((α ^ q)⁻¹) ^ (q ^ (2 * k)) := by rw [hx_eq]
        _ = ((α ^ q) ^ (q ^ (2 * k)))⁻¹ := inv_pow _ _
        _ = ((α ^ (q ^ (2 * k))) ^ q)⁻¹ := by rw [pow_right_comm]
        _ = ((α ^ (q ^ 2))⁻¹)⁻¹ := by rw [hxq]
        _ = α ^ (q ^ 2) := inv_inv _
    have hexp : q ^ (2 * k) * q ^ (2 * k) = q ^ (2 * (2 * k - 1)) * q ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hqsq : SingerCycle.qSqFrobAlgEquiv E L (α ^ (q ^ (2 * (2 * k - 1)))) =
        SingerCycle.qSqFrobAlgEquiv E L α := by
      rw [SingerCycle.qSqFrobAlgEquiv_apply, SingerCycle.qSqFrobAlgEquiv_apply, ← pow_mul, ← hexp,
        pow_mul]
      exact hx_self
    have hfix_odd : α ^ (Nat.card E ^ (2 * k - 1)) = α := by
      rw [hcardE, ← pow_mul]
      exact (SingerCycle.qSqFrobAlgEquiv E L).injective hqsq
    have hdvd := (FiniteField.pow_pow_eq_self_iff_frobeniusOrbitDeg_dvd
      hn_pos hα_fix (2 * k - 1)).mp hfix_odd
    rw [horb] at hdvd
    exact Odd.of_dvd_nat ⟨k - 1, by omega⟩ hdvd

end DegreeParity

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness over `ℚ`: `X ^ 2 + 1` is irreducible and
`(RingHom.id ℚ)`-conjugate-reciprocal of even degree `2`. -/
theorem isSigmaConjReciprocal_X_sq_add_one_rat :
    (X ^ 2 + 1 : ℚ[X]).IsSigmaConjReciprocal (RingHom.id ℚ) ∧
      Irreducible (X ^ 2 + 1 : ℚ[X]) ∧
      Even (X ^ 2 + 1 : ℚ[X]).natDegree := by
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by
    rw [← C_1]
    exact monic_X_pow_add_C 1 two_ne_zero
  have hsr : (X ^ 2 + 1 : ℚ[X]).IsSelfReciprocal := by
    have hd : (X ^ 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow 2
    have hXrev : (X ^ 2 : ℚ[X]).reverse = 1 := by
      rw [← one_mul (X ^ 2), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
    rw [isSelfReciprocal_iff, ← C_1, reverse_add_C, hd, hXrev, C_1, one_mul, add_comm]
  have hc0 : (X ^ 2 + 1 : ℚ[X]).coeff 0 = 1 := by simp
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by rw [← C_1, natDegree_X_pow_add_C]
  have hirr : Irreducible (X ^ 2 + 1 : ℚ[X]) := irreducible_X_sq_add_one ℚ
  exact ⟨(isSigmaConjReciprocal_id_iff_isSelfReciprocal hmon hc0).mpr hsr, hirr,
    by rw [hdeg]; exact ⟨1, rfl⟩⟩

/-- Non-vacuity witness over `GaloisField 2 2` with its Frobenius quadratic involution: `X + 1` is
irreducible and `σ`-conjugate-reciprocal of odd degree `1`. -/
theorem isSigmaConjReciprocal_X_add_one_galoisField_two_two :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    (X + 1 : (GaloisField 2 2)[X]).IsSigmaConjReciprocal σ ∧
      Irreducible (X + 1 : (GaloisField 2 2)[X]) ∧
      Odd (X + 1 : (GaloisField 2 2)[X]).natDegree := by
  refine ⟨IsSigmaConjReciprocal.X_add_one _, ?_, ?_⟩
  · rw [← C_1, show X + C (1 : GaloisField 2 2) = X - C (-1) by simp [sub_eq_add_neg]]
    exact irreducible_X_sub_C (-1)
  · rw [← C_1, natDegree_X_add_C]
    exact odd_one

end Witnesses

end Polynomial
