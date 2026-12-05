module

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.WellKnown

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Riordan Arrays, Fundamental Summation, and Stirling--Lah Arrays

This module develops the formal theory of Riordan arrays over semirings, commutative rings, and
commutative $\mathbb{Q}$-algebras in `PowerSeries`:

1. **Formal shift operator (`PaperLib.PowerSeries.shiftX`)**: shifting $\varphi(X) \mapsto
   (\varphi(X) - \varphi(0)) / X$, constant splitting $X \cdot \mathrm{shiftX}(\varphi) +
   C(\varphi(0)) = \varphi$, substitution shift, and unit shifts for $e^X - 1$, $\log(1 + X)$,
   and $-\log(1 - X)$.
2. **Riordan entries (`PaperLib.PowerSeries.riordanCoeff`, `PaperLib.PowerSeries.riordanEntry`)**:
   matrix entries $[X^n](d \cdot f^k)$ and $[X^n](b \cdot (X c)^k)$, lower triangularity, diagonal
   values, column recurrences, homomorphism functoriality, and Pascal's triangle.
3. **Fundamental Theorem of Riordan Arrays**: finite summation property matching coefficient
   extraction from $d \cdot g(f)$ and $b \cdot g(X c)$.
4. **Riordan group product and inversion**: multiplication of Riordan arrays, associativity,
   explicit two-sided compositional inverses, and bidirectional Riordan linear inversion.
5. **Classical Stirling and Lah Riordan arrays**: exact characterizations of the unsigned and
   signed Stirling arrays of the first kind, Stirling array of the second kind, and Lah array,
   exponential generating series transformations, and Riordan group factorizations.

## Main declarations

- `PaperLib.PowerSeries.shiftX`, `PaperLib.PowerSeries.shiftX_def`,
  `PaperLib.PowerSeries.coeff_shiftX`, `PaperLib.PowerSeries.constantCoeff_shiftX`,
  `PaperLib.PowerSeries.shiftX_X_mul`, `PaperLib.PowerSeries.X_mul_shiftX_add_C`,
  `PaperLib.PowerSeries.X_mul_shiftX_of_constantCoeff_eq_zero`,
  `PaperLib.PowerSeries.map_shiftX`, `PaperLib.PowerSeries.shiftX_add`,
  `PaperLib.PowerSeries.shiftX_smul`, `PaperLib.PowerSeries.shiftX_exp_sub_one_constantCoeff`,
  `PaperLib.PowerSeries.isUnit_shiftX_exp_sub_one`.
- `PaperLib.PowerSeries.riordanCoeff`, `PaperLib.PowerSeries.riordanEntry`,
  `PaperLib.PowerSeries.riordanEntry_eq_riordanCoeff`,
  `PaperLib.PowerSeries.riordanCoeff_eq_zero_of_lt`,
  `PaperLib.PowerSeries.riordanEntry_eq_zero_of_lt`, `PaperLib.PowerSeries.riordanCoeff_self`,
  `PaperLib.PowerSeries.riordanEntry_self`, `PaperLib.PowerSeries.riordanEntry_X_mul`,
  `PaperLib.PowerSeries.riordanEntry_succ_succ`,
  `PaperLib.PowerSeries.riordanEntry_succ_succ_eq_sum`.
- `PaperLib.PowerSeries.sum_riordanCoeff_mul_coeff`,
  `PaperLib.PowerSeries.sum_riordanCoeff_mul`, `PaperLib.PowerSeries.sum_riordanEntry_mul_coeff`,
  `PaperLib.PowerSeries.sum_riordanEntry_mul`.
- `PaperLib.PowerSeries.sum_riordanCoeff_mul_riordanCoeff`,
  `PaperLib.PowerSeries.sum_riordanEntry_mul_riordanEntry`,
  `PaperLib.PowerSeries.sum_riordanCoeff_mul_inv`,
  `PaperLib.PowerSeries.sum_riordanEntry_mul_inv`,
  `PaperLib.PowerSeries.riordanEntry_inversion_iff`.
- `PaperLib.PowerSeries.riordanEntry_one_shiftX_neg_log_subst_neg_X`,
  `PaperLib.PowerSeries.riordanEntry_one_shiftX_log`,
  `PaperLib.PowerSeries.riordanEntry_one_shiftX_exp_sub_one`,
  `PaperLib.PowerSeries.riordanEntry_one_invOneSubPow_one`.
-/

public section

open scoped PowerSeries
open _root_.PowerSeries

namespace PaperLib.PowerSeries

/-! ### Formal shift operator -/

section ShiftXSemiring

variable {R : Type*} [Semiring R]

/-- The formal shift operator $\varphi(X) \mapsto \frac{\varphi(X) - \varphi(0)}{X}$, sending a
formal power series $\sum_{n \ge 0} a_n X^n$ to $\sum_{n \ge 0} a_{n+1} X^n$. -/
@[expose] noncomputable def shiftX (φ : R⟦X⟧) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦ coeff (n + 1) φ

/-- Definitional unfolding of `PaperLib.PowerSeries.shiftX`. -/
theorem shiftX_def (φ : R⟦X⟧) : shiftX φ = _root_.PowerSeries.mk fun n ↦ coeff (n + 1) φ := rfl

/-- The `n`-th coefficient of `PaperLib.PowerSeries.shiftX φ` is `coeff (n + 1) φ`. -/
@[simp, grind =] theorem coeff_shiftX (n : ℕ) (φ : R⟦X⟧) :
    coeff n (shiftX φ) = coeff (n + 1) φ := coeff_mk _ _

/-- The constant coefficient of `PaperLib.PowerSeries.shiftX φ` is `coeff 1 φ`. -/
@[simp] theorem constantCoeff_shiftX (φ : R⟦X⟧) : constantCoeff (shiftX φ) = coeff 1 φ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_shiftX]

/-- Shifting `0` gives `0`. -/
@[simp] theorem shiftX_zero : shiftX (0 : R⟦X⟧) = 0 := by ext n; simp

/-- Shifting `1` gives `0`. -/
@[simp] theorem shiftX_one : shiftX (1 : R⟦X⟧) = 0 := by ext n; simp

/-- Shifting any constant series `C a` gives `0`. -/
@[simp] theorem shiftX_C (a : R) : shiftX (C a : R⟦X⟧) = 0 := by ext n; simp

/-- Shifting `X` gives `1`. -/
@[simp] theorem shiftX_X : shiftX (X : R⟦X⟧) = 1 := by ext n; simp [coeff_X]

/-- Shifting `X * φ` recovers `φ`. -/
@[simp] theorem shiftX_X_mul (φ : R⟦X⟧) : shiftX (X * φ) = φ := by ext n; simp

/-- Shifting `φ * X` recovers `φ`. -/
@[simp] theorem shiftX_mul_X (φ : R⟦X⟧) : shiftX (φ * X) = φ := by ext n; simp

/-- Shifting `X ^ (k + 1)` yields `X ^ k`. -/
theorem shiftX_X_pow_succ (k : ℕ) : shiftX ((X : R⟦X⟧) ^ (k + 1)) = X ^ k := by
  rw [pow_succ', shiftX_X_mul]

/-- Constant-splitting identity `X * shiftX φ + C (constantCoeff φ) = φ`. -/
theorem X_mul_shiftX_add_C (φ : R⟦X⟧) : X * shiftX φ + C (constantCoeff φ) = φ := by
  simpa only [shiftX_def] using (eq_X_mul_shift_add_const φ).symm

/-- If `constantCoeff φ = 0`, then `X * shiftX φ = φ`. -/
theorem X_mul_shiftX_of_constantCoeff_eq_zero {φ : R⟦X⟧} (hφ : constantCoeff φ = 0) :
    X * shiftX φ = φ := by simpa [hφ] using X_mul_shiftX_add_C φ

/-- If `constantCoeff φ = 0`, then `shiftX (φ * ψ) = shiftX φ * ψ`. -/
theorem shiftX_mul_of_constantCoeff_eq_zero {φ : R⟦X⟧} (hφ : constantCoeff φ = 0) (ψ : R⟦X⟧) :
    shiftX (φ * ψ) = shiftX φ * ψ := by
  calc
    shiftX (φ * ψ) = shiftX (X * shiftX φ * ψ) := by rw [X_mul_shiftX_of_constantCoeff_eq_zero hφ]
    _ = shiftX (X * (shiftX φ * ψ)) := by rw [mul_assoc]
    _ = shiftX φ * ψ := shiftX_X_mul _

/-- If `constantCoeff ψ = 0`, then `shiftX (φ * ψ) = φ * shiftX ψ`. -/
theorem mul_shiftX_of_constantCoeff_eq_zero {ψ : R⟦X⟧} (hψ : constantCoeff ψ = 0) (φ : R⟦X⟧) :
    shiftX (φ * ψ) = φ * shiftX ψ := by
  have hcomm : φ * (X * shiftX ψ) = X * (φ * shiftX ψ) := by
    calc
      φ * (X * shiftX ψ) = (φ * X) * shiftX ψ := (mul_assoc _ _ _).symm
      _ = (X * φ) * shiftX ψ := by rw [X_mul]
      _ = X * (φ * shiftX ψ) := mul_assoc _ _ _
  calc
    shiftX (φ * ψ) = shiftX (φ * (X * shiftX ψ)) := by rw [X_mul_shiftX_of_constantCoeff_eq_zero hψ]
    _ = shiftX (X * (φ * shiftX ψ)) := by rw [hcomm]
    _ = φ * shiftX ψ := shiftX_X_mul _

/-- Ring homomorphisms commute with `PaperLib.PowerSeries.shiftX`. -/
@[simp] theorem map_shiftX {S : Type*} [Semiring S] (f : R →+* S) (φ : R⟦X⟧) :
    map f (shiftX φ) = shiftX (map f φ) := by ext n; simp

/-- `PaperLib.PowerSeries.shiftX` preserves addition. -/
@[simp] theorem shiftX_add (φ ψ : R⟦X⟧) : shiftX (φ + ψ) = shiftX φ + shiftX ψ := by ext n; simp

/-- `PaperLib.PowerSeries.shiftX` commutes with scalar multiplication. -/
@[simp] theorem shiftX_smul {A : Type*} [Semiring A] [Module A R] (a : A) (φ : R⟦X⟧) :
    shiftX (a • φ) = a • shiftX φ := by ext n; simp

end ShiftXSemiring

section ShiftXRing
variable {R : Type*} [Ring R]
/-- `PaperLib.PowerSeries.shiftX` preserves negation. -/
@[simp] theorem shiftX_neg (φ : R⟦X⟧) : shiftX (-φ) = -shiftX φ := by ext n; simp

/-- `PaperLib.PowerSeries.shiftX` preserves subtraction. -/
@[simp] theorem shiftX_sub (φ ψ : R⟦X⟧) : shiftX (φ - ψ) = shiftX φ - shiftX ψ := by ext n; simp

/-- Difference identity `X * shiftX φ = φ - C (constantCoeff φ)`. -/
theorem X_mul_shiftX_eq_sub_C (φ : R⟦X⟧) : X * shiftX φ = φ - C (constantCoeff φ) :=
  eq_sub_iff_add_eq.mpr (X_mul_shiftX_add_C φ)
end ShiftXRing

section ShiftXCommRing
variable {R : Type*} [CommRing R]
/-- Substitution shift formula `shiftX (f.subst (X * M)) = M * (shiftX f).subst (X * M)`. -/
theorem shiftX_subst_X_mul (f M : R⟦X⟧) :
    shiftX (f.subst (X * M)) = M * (shiftX f).subst (X * M) := by
  ext n; rw [coeff_shiftX, coeff_succ_subst_X_mul, shiftX_def]
end ShiftXCommRing

section ShiftXQAlgebra
/-- The constant coefficient of `shiftX (exp R - 1)` is `1` over any `ℚ`-algebra `R`. -/
theorem shiftX_exp_sub_one_constantCoeff {R : Type*} [Ring R] [Algebra ℚ R] :
    constantCoeff (shiftX (exp R - 1)) = 1 := by simp

/-- `shiftX (exp R - 1)` is a unit in `R⟦X⟧` over any `ℚ`-algebra `R`. -/
theorem isUnit_shiftX_exp_sub_one {R : Type*} [Ring R] [Algebra ℚ R] :
    IsUnit (shiftX (exp R - 1)) :=
  isUnit_iff_constantCoeff.mpr (by rw [shiftX_exp_sub_one_constantCoeff]; exact isUnit_one)

/-- The constant coefficient of `shiftX (log R)` is `1` over any commutative `ℚ`-algebra `R`. -/
theorem constantCoeff_shiftX_log {R : Type*} [CommRing R] [Algebra ℚ R] :
    constantCoeff (shiftX (log R)) = 1 := by simp

/-- `shiftX (log R)` is a unit in `R⟦X⟧` over any commutative `ℚ`-algebra `R`. -/
theorem isUnit_shiftX_log {R : Type*} [CommRing R] [Algebra ℚ R] : IsUnit (shiftX (log R)) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_shiftX_log]; exact isUnit_one)

/-- The constant coefficient of `shiftX (-(log R).subst (-X))` is `1` over any commutative
`ℚ`-algebra `R`. -/
theorem constantCoeff_shiftX_neg_log_subst_neg_X {R : Type*} [CommRing R] [Algebra ℚ R] :
    constantCoeff (shiftX (-(log R).subst (-X : R⟦X⟧))) = 1 := by
  have hneg : (-X : R⟦X⟧) = (-1 : R) • X := by rw [neg_one_smul]
  rw [constantCoeff_shiftX, map_neg, hneg, ← rescale_eq_subst, coeff_rescale, coeff_one_log]
  simp

/-- `shiftX (-(log R).subst (-X))` is a unit in `R⟦X⟧` over any commutative `ℚ`-algebra `R`. -/
theorem isUnit_shiftX_neg_log_subst_neg_X {R : Type*} [CommRing R] [Algebra ℚ R] :
    IsUnit (shiftX (-(log R).subst (-X : R⟦X⟧))) :=
  isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_shiftX_neg_log_subst_neg_X]; exact isUnit_one)
end ShiftXQAlgebra

/-! ### Riordan coefficients, parameterized entries, and column recurrences -/

section RiordanSemiring

variable {R : Type*} [Semiring R]

/-- The $(n, k)$-th coefficient $[X^n](d \cdot f^k)$ of the formal Riordan pair $(d, f)$. -/
@[expose] noncomputable def riordanCoeff (d f : R⟦X⟧) (n k : ℕ) : R :=
  coeff n (d * f ^ k)

/-- The $(n, k)$-th entry $[X^n](b \cdot (X c)^k)$ of the parameterized formal Riordan array
with multiplier $b$ and step series $c$. -/
@[expose] noncomputable def riordanEntry (b c : R⟦X⟧) (n k : ℕ) : R :=
  coeff n (b * (X * c) ^ k)

/-- Definitional unfolding of `PaperLib.PowerSeries.riordanCoeff`. -/
theorem riordanCoeff_def (d f : R⟦X⟧) (n k : ℕ) :
    riordanCoeff d f n k = coeff n (d * f ^ k) :=
  rfl

/-- Evaluation formula for `PaperLib.PowerSeries.riordanCoeff`. -/
@[simp, grind =] theorem riordanCoeff_eq (d f : R⟦X⟧) (n k : ℕ) :
    riordanCoeff d f n k = coeff n (d * f ^ k) := rfl

/-- Definitional unfolding of `PaperLib.PowerSeries.riordanEntry`. -/
theorem riordanEntry_def (b c : R⟦X⟧) (n k : ℕ) :
    riordanEntry b c n k = coeff n (b * (X * c) ^ k) := rfl

/-- Evaluation formula for `PaperLib.PowerSeries.riordanEntry`. -/
@[simp, grind =] theorem riordanEntry_eq (b c : R⟦X⟧) (n k : ℕ) :
    riordanEntry b c n k = coeff n (b * (X * c) ^ k) := rfl

/-- Expressing `riordanEntry b c` via `riordanCoeff b (X * c)`. -/
theorem riordanEntry_eq_riordanCoeff (b c : R⟦X⟧) (n k : ℕ) :
    riordanEntry b c n k = riordanCoeff b (X * c) n k := rfl

/-- Expressing `riordanCoeff d f` via `riordanEntry d (shiftX f)` when `constantCoeff f = 0`. -/
theorem riordanCoeff_eq_riordanEntry_shiftX {d f : R⟦X⟧} (hf : constantCoeff f = 0) (n k : ℕ) :
    riordanCoeff d f n k = riordanEntry d (shiftX f) n k := by
  rw [riordanEntry_eq_riordanCoeff, X_mul_shiftX_of_constantCoeff_eq_zero hf]

/-- The `0`-th column of `riordanCoeff d f` consists of the coefficients of `d`. -/
theorem riordanCoeff_zero_right (d f : R⟦X⟧) (n : ℕ) : riordanCoeff d f n 0 = coeff n d := by simp

/-- The `0`-th column of `riordanEntry b c` consists of the coefficients of `b`. -/
theorem riordanEntry_zero_right (b c : R⟦X⟧) (n : ℕ) : riordanEntry b c n 0 = coeff n b := by simp

/-- Vanishing of `riordanCoeff` when the multiplier series is `0`. -/
theorem riordanCoeff_zero_left (f : R⟦X⟧) (n k : ℕ) :
    riordanCoeff (0 : R⟦X⟧) f n k = 0 := by simp

/-- Vanishing of `riordanEntry` when the multiplier series is `0`. -/
theorem riordanEntry_zero_left (c : R⟦X⟧) (n k : ℕ) :
    riordanEntry (0 : R⟦X⟧) c n k = 0 := by simp

/-- Additivity of `riordanCoeff` in its multiplier series. -/
theorem riordanCoeff_add_left (d₁ d₂ f : R⟦X⟧) (n k : ℕ) :
    riordanCoeff (d₁ + d₂) f n k = riordanCoeff d₁ f n k + riordanCoeff d₂ f n k := by
  simp [add_mul]

/-- Additivity of `riordanEntry` in its multiplier series. -/
theorem riordanEntry_add_left (b₁ b₂ c : R⟦X⟧) (n k : ℕ) :
    riordanEntry (b₁ + b₂) c n k = riordanEntry b₁ c n k + riordanEntry b₂ c n k := by
  simp [add_mul]

/-- Scalar linearity of `riordanCoeff` in its multiplier series. -/
theorem riordanCoeff_smul_left (a : R) (d f : R⟦X⟧) (n k : ℕ) :
    riordanCoeff (a • d) f n k = a * riordanCoeff d f n k := by simp [smul_eq_C_mul, mul_assoc]

/-- Scalar linearity of `riordanEntry` in its multiplier series. -/
theorem riordanEntry_smul_left (a : R) (b c : R⟦X⟧) (n k : ℕ) :
    riordanEntry (a • b) c n k = a * riordanEntry b c n k := by simp [smul_eq_C_mul, mul_assoc]

/-- The identity Riordan array `(1, X)` has Kronecker delta entries. -/
theorem riordanCoeff_one_X (n k : ℕ) :
    riordanCoeff (1 : R⟦X⟧) X n k = if n = k then 1 else 0 := by simp [coeff_X_pow]

/-- The parameterized identity Riordan array `(1, 1)` has Kronecker delta entries. -/
theorem riordanEntry_one_one (n k : ℕ) :
    riordanEntry (1 : R⟦X⟧) 1 n k = if n = k then 1 else 0 := by simp [coeff_X_pow]

/-- Lower triangularity of `riordanCoeff d f`: entries vanish above the main diagonal when
`constantCoeff f = 0`. -/
theorem riordanCoeff_eq_zero_of_lt {d f : R⟦X⟧} (hf : constantCoeff f = 0) {n k : ℕ} (h : n < k) :
    riordanCoeff d f n k = 0 := by
  rw [riordanCoeff_eq]
  exact coeff_mul_of_lt_order
    ((Nat.cast_lt.mpr h).trans_le (le_order_pow_of_constantCoeff_eq_zero k hf))

/-- Unconditional lower triangularity of `riordanEntry b c`: entries vanish for `n < k`. -/
theorem riordanEntry_eq_zero_of_lt (b c : R⟦X⟧) {n k : ℕ} (h : n < k) :
    riordanEntry b c n k = 0 :=
  riordanCoeff_eq_zero_of_lt (by simp) h

private lemma X_pow_mul_shiftX_pow {f : R⟦X⟧} (hf : constantCoeff f = 0) (k : ℕ) :
    f ^ k = X ^ k * (shiftX f) ^ k := by
  conv_lhs => rw [← X_mul_shiftX_of_constantCoeff_eq_zero hf]
  exact (commute_X (shiftX f)).symm.mul_pow k

/-- Main-diagonal formula `riordanCoeff d f n n = constantCoeff d * coeff 1 f ^ n` when
`constantCoeff f = 0`. -/
theorem riordanCoeff_self {d f : R⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    riordanCoeff d f n n = constantCoeff d * coeff 1 f ^ n := by
  rw [riordanCoeff_eq, X_pow_mul_shiftX_pow hf n, ← mul_assoc, ← X_pow_mul, mul_assoc]
  nth_rw 1 [← zero_add n]
  rw [coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, constantCoeff_shiftX]

/-- Main-diagonal formula `riordanEntry b c n n = constantCoeff b * constantCoeff c ^ n`. -/
theorem riordanEntry_self (b c : R⟦X⟧) (n : ℕ) :
    riordanEntry b c n n = constantCoeff b * constantCoeff c ^ n := by
  rw [riordanEntry_eq_riordanCoeff, riordanCoeff_self (by simp) n, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply]

/-- Shifted-index coefficient formula `riordanEntry b c n k = coeff (n - k) (b * c ^ k)` for
`k ≤ n`. -/
theorem riordanEntry_of_le (b c : R⟦X⟧) {n k : ℕ} (hk : k ≤ n) :
    riordanEntry b c n k = coeff (n - k) (b * c ^ k) := by
  rw [riordanEntry_eq, (commute_X c).symm.mul_pow k, ← mul_assoc, ← X_pow_mul, mul_assoc,
    coeff_X_pow_mul', ite_eq_left hk]

/-- Semiring homomorphisms commute with `PaperLib.PowerSeries.riordanCoeff`. -/
theorem map_riordanCoeff {S : Type*} [Semiring S] (φ : R →+* S) (d f : R⟦X⟧) (n k : ℕ) :
    φ (riordanCoeff d f n k) = riordanCoeff (d.map φ) (f.map φ) n k := by simp [← coeff_map]

/-- Semiring homomorphisms commute with `PaperLib.PowerSeries.riordanEntry`. -/
theorem map_riordanEntry {S : Type*} [Semiring S] (φ : R →+* S) (b c : R⟦X⟧) (n k : ℕ) :
    φ (riordanEntry b c n k) = riordanEntry (b.map φ) (c.map φ) n k := by simp [← coeff_map]

/-- Shifting the multiplier by `X` vanishes in row `0`. -/
theorem riordanEntry_zero_X_mul (b c : R⟦X⟧) (k : ℕ) :
    riordanEntry (X * b) c 0 k = 0 := by simp [mul_assoc]

/-- Shifting the multiplier by `X` shifts the row index by `1`. -/
theorem riordanEntry_X_mul (b c : R⟦X⟧) (n k : ℕ) :
    riordanEntry (X * b) c (n + 1) k = riordanEntry b c n k := by simp [mul_assoc]

/-- Column-shift identity `riordanCoeff d f n (k + 1) = riordanCoeff (d * f) f n k`. -/
theorem riordanCoeff_succ_right (d f : R⟦X⟧) (n k : ℕ) :
    riordanCoeff d f n (k + 1) = riordanCoeff (d * f) f n k := by
  rw [riordanCoeff_eq, riordanCoeff_eq, pow_succ', mul_assoc]

/-- Column recurrence for `riordanCoeff`. -/
theorem riordanCoeff_succ_right_eq_sum (d f : R⟦X⟧) (n k : ℕ) :
    riordanCoeff d f n (k + 1) =
      ∑ j ∈ Finset.range (n + 1), riordanCoeff d f j k * coeff (n - j) f := by
  rw [riordanCoeff_eq, pow_succ, ← mul_assoc, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- Diagonal column-shift identity `riordanEntry b c (n + 1) (k + 1) = riordanEntry (b * c) c n k`.
-/
theorem riordanEntry_succ_succ (b c : R⟦X⟧) (n k : ℕ) :
    riordanEntry b c (n + 1) (k + 1) = riordanEntry (b * c) c n k := by
  have hcomm : b * X = X * b := X_mul.symm
  have hrew : b * (X * c * (X * c) ^ k) = X * (b * c * (X * c) ^ k) := by
    rw [← mul_assoc b (X * c), ← mul_assoc b X c, hcomm, mul_assoc X b c, mul_assoc X (b * c)]
  rw [riordanEntry_eq, riordanEntry_eq, pow_succ', hrew, coeff_succ_X_mul]

end RiordanSemiring

section RiordanCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Column recurrence for `riordanEntry` over any commutative semiring. -/
theorem riordanEntry_succ_succ_eq_sum (b c : R⟦X⟧) (n k : ℕ) :
    riordanEntry b c (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1), riordanEntry b c j k * coeff (n - j) c := by
  rw [riordanEntry_succ_succ, riordanEntry_eq, mul_right_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

end RiordanCommSemiring

section RiordanPascal

/-- Pascal's triangle as the Riordan array `((1 - X)⁻¹, (1 - X)⁻¹)` over any commutative ring. -/
theorem riordanEntry_invOneSubPow (R : Type*) [CommRing R] (n k : ℕ) :
    riordanEntry (invOneSubPow R 1).val (invOneSubPow R 1).val n k = (n.choose k : R) := by
  by_cases hkn : k ≤ n
  · have hpow : (invOneSubPow R 1).val * (invOneSubPow R 1).val ^ k =
        (invOneSubPow R (k + 1)).val := by
      rw [← pow_succ', ← Units.val_pow_eq_pow_val, invOneSubPow_eq_inv_one_sub_pow, pow_one,
        ← invOneSubPow_eq_inv_one_sub_pow]
    rw [riordanEntry_of_le _ _ hkn, hpow, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
      Nat.add_sub_cancel' hkn]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [riordanEntry_eq_zero_of_lt _ _ hlt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

end RiordanPascal

/-! ### Fundamental Theorem of Riordan Arrays -/

section FundamentalTheorem

variable {R : Type*} [CommRing R]

/-- **Fundamental Theorem of Riordan Arrays** (`riordanCoeff` form): if `constantCoeff f = 0`,
then applying the Riordan matrix `(d, f)` to the coefficient sequence of `g` yields the
coefficients of `d * g.subst f`. -/
theorem sum_riordanCoeff_mul_coeff {d f : R⟦X⟧} (hf : constantCoeff f = 0) (g : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), riordanCoeff d f n k * coeff k g = coeff n (d * g.subst f) := by
  symm
  rw [coeff_mul]
  have hsub : ∀ ij ∈ Finset.antidiagonal n,
      coeff ij.2 (g.subst f) = ∑ k ∈ Finset.range (n + 1), coeff k g * coeff ij.2 (f ^ k) := by
    intro ij hij
    rw [coeff_subst_eq_sum_range g hf ij.2]
    refine Finset.sum_subset (Finset.range_mono (by
      have := Finset.mem_antidiagonal.mp hij
      omega)) fun k _ hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [coeff_of_lt_order _ ((Nat.cast_lt.mpr (by omega : ij.2 < k)).trans_le
      (le_order_pow_of_constantCoeff_eq_zero k hf)), smul_zero]
  calc
    ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 d * coeff ij.2 (g.subst f)
        = ∑ ij ∈ Finset.antidiagonal n,
            ∑ k ∈ Finset.range (n + 1), coeff ij.1 d * (coeff k g * coeff ij.2 (f ^ k)) := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          rw [hsub ij hij, Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (n + 1),
            ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 d * (coeff k g * coeff ij.2 (f ^ k)) :=
          Finset.sum_comm
    _ = ∑ k ∈ Finset.range (n + 1), riordanCoeff d f n k * coeff k g := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [riordanCoeff_eq, coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij _ ↦ by ring

/-- Sequence form of the Fundamental Theorem of Riordan Arrays for `riordanCoeff`. -/
theorem sum_riordanCoeff_mul {d f : R⟦X⟧} (hf : constantCoeff f = 0) (g : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), riordanCoeff d f n k * g k =
      coeff n (d * (_root_.PowerSeries.mk g).subst f) := by
  simpa only [coeff_mk] using sum_riordanCoeff_mul_coeff hf (_root_.PowerSeries.mk g) n

/-- **Fundamental Theorem of Riordan Arrays** (`riordanEntry` form): for all `b, c, g : R⟦X⟧`,
summing `riordanEntry b c n k * coeff k g` gives `coeff n (b * g.subst (X * c))`. -/
theorem sum_riordanEntry_mul_coeff (b c g : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), riordanEntry b c n k * coeff k g =
      coeff n (b * g.subst (X * c)) := by
  simpa only [riordanEntry_eq_riordanCoeff] using
    sum_riordanCoeff_mul_coeff (d := b) (f := X * c) (by simp) g n

/-- Sequence form of the Fundamental Theorem of Riordan Arrays for `riordanEntry`. -/
theorem sum_riordanEntry_mul (b c : R⟦X⟧) (g : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), riordanEntry b c n k * g k =
      coeff n (b * (_root_.PowerSeries.mk g).subst (X * c)) := by
  simpa only [coeff_mk] using sum_riordanEntry_mul_coeff b c (_root_.PowerSeries.mk g) n

/-- Power-series form of the Fundamental Theorem of Riordan Arrays for `riordanCoeff`. -/
theorem mk_sum_riordanCoeff_mul_coeff {d f : R⟦X⟧} (hf : constantCoeff f = 0) (g : R⟦X⟧) :
    _root_.PowerSeries.mk
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), riordanCoeff d f n k * coeff k g) =
      d * g.subst f :=
  _root_.PowerSeries.ext fun n ↦ by rw [coeff_mk, sum_riordanCoeff_mul_coeff hf g n]

/-- Sequence power-series form of the Fundamental Theorem of Riordan Arrays for `riordanCoeff`. -/
theorem mk_sum_riordanCoeff_mul {d f : R⟦X⟧} (hf : constantCoeff f = 0) (g : ℕ → R) :
    _root_.PowerSeries.mk (fun n ↦ ∑ k ∈ Finset.range (n + 1), riordanCoeff d f n k * g k) =
      d * (_root_.PowerSeries.mk g).subst f :=
  _root_.PowerSeries.ext fun n ↦ by rw [coeff_mk, sum_riordanCoeff_mul hf g n]

/-- Power-series form of the Fundamental Theorem of Riordan Arrays for `riordanEntry`. -/
theorem mk_sum_riordanEntry_mul_coeff (b c g : R⟦X⟧) :
    _root_.PowerSeries.mk
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), riordanEntry b c n k * coeff k g) =
      b * g.subst (X * c) :=
  _root_.PowerSeries.ext fun n ↦ by rw [coeff_mk, sum_riordanEntry_mul_coeff b c g n]

/-- Sequence power-series form of the Fundamental Theorem of Riordan Arrays for `riordanEntry`. -/
theorem mk_sum_riordanEntry_mul (b c : R⟦X⟧) (g : ℕ → R) :
    _root_.PowerSeries.mk (fun n ↦ ∑ k ∈ Finset.range (n + 1), riordanEntry b c n k * g k) =
      b * (_root_.PowerSeries.mk g).subst (X * c) :=
  _root_.PowerSeries.ext fun n ↦ by rw [coeff_mk, sum_riordanEntry_mul b c g n]

end FundamentalTheorem

/-! ### Riordan group multiplication, associativity, and inversion -/

section RiordanGroup

variable {R : Type*} [CommRing R]

/-- **Riordan group product** (`riordanCoeff` form): whenever `constantCoeff f₁ = 0`, matrix
multiplication of `(d₁, f₁)` and `(d₂, f₂)` equals `(d₁ * d₂.subst f₁, f₂.subst f₁)`. -/
theorem sum_riordanCoeff_mul_riordanCoeff {d₁ f₁ : R⟦X⟧} (hf₁ : constantCoeff f₁ = 0)
    (d₂ f₂ : R⟦X⟧) (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), riordanCoeff d₁ f₁ n j * riordanCoeff d₂ f₂ j k =
      riordanCoeff (d₁ * d₂.subst f₁) (f₂.subst f₁) n k := by
  have hsub : HasSubst f₁ := HasSubst.of_constantCoeff_zero' hf₁
  have hft := sum_riordanCoeff_mul_coeff (d := d₁) hf₁ (d₂ * f₂ ^ k) n
  simp only [riordanCoeff_eq] at hft ⊢
  rw [hft, subst_mul hsub, subst_pow hsub, mul_assoc]

/-- **Riordan group product** (`riordanEntry` form): matrix multiplication of parameterized
Riordan arrays `(b₁, c₁)` and `(b₂, c₂)` equals
`(b₁ * b₂.subst (X * c₁), c₁ * c₂.subst (X * c₁))`. -/
theorem sum_riordanEntry_mul_riordanEntry (b₁ c₁ b₂ c₂ : R⟦X⟧) (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), riordanEntry b₁ c₁ n j * riordanEntry b₂ c₂ j k =
      riordanEntry (b₁ * b₂.subst (X * c₁)) (c₁ * c₂.subst (X * c₁)) n k := by
  have h0 : constantCoeff (X * c₁) = 0 := by simp
  have hsub : HasSubst (X * c₁) := HasSubst.of_constantCoeff_zero' h0
  rw [riordanEntry_eq_riordanCoeff]
  simp_rw [riordanEntry_eq_riordanCoeff]
  rw [sum_riordanCoeff_mul_riordanCoeff h0 b₂ (X * c₂) n k, subst_mul hsub, subst_X hsub,
    mul_assoc X c₁]

/-- Closure of the zero-constant-coefficient condition under Riordan group composition. -/
theorem constantCoeff_subst_riordan {f₁ f₂ : R⟦X⟧} (hf₁ : constantCoeff f₁ = 0)
    (hf₂ : constantCoeff f₂ = 0) : constantCoeff (f₂.subst f₁) = 0 := by
  rw [constantCoeff_eq, constantCoeff_subst_eq_zero hf₁ f₂ hf₂]

/-- Closure of unit constant term of the multiplier under Riordan group composition. -/
theorem isUnit_constantCoeff_mul_subst {d₁ d₂ f₁ : R⟦X⟧} (hd₁ : IsUnit (constantCoeff d₁))
    (hd₂ : IsUnit (constantCoeff d₂)) (hf₁ : constantCoeff f₁ = 0) :
    IsUnit (constantCoeff (d₁ * d₂.subst f₁)) := by
  have hcc : constantCoeff (d₂.subst f₁ : R⟦X⟧) = constantCoeff d₂ := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hf₁, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [map_mul, hcc]
  exact hd₁.mul hd₂

/-- Closure of unit linear coefficient under Riordan group composition. -/
theorem isUnit_coeff_one_subst {f₁ f₂ : R⟦X⟧} (hf₁₀ : constantCoeff f₁ = 0)
    (hf₁₁ : IsUnit (coeff 1 f₁)) (hf₂₁ : IsUnit (coeff 1 f₂)) :
    IsUnit (coeff 1 (f₂.subst f₁)) := by
  rw [coeff_one_subst hf₁₀, Algebra.algebraMap_self, RingHom.id_apply]
  exact hf₂₁.mul hf₁₁

/-- Associativity of parameterized Riordan pair composition. -/
theorem riordanEntry_prod_assoc (b₁ c₁ b₂ c₂ b₃ c₃ : R⟦X⟧) :
    (b₁ * b₂.subst (X * c₁)) * b₃.subst (X * (c₁ * c₂.subst (X * c₁))) =
        b₁ * (b₂ * b₃.subst (X * c₂)).subst (X * c₁) ∧
      (c₁ * c₂.subst (X * c₁)) * c₃.subst (X * (c₁ * c₂.subst (X * c₁))) =
        c₁ * (c₂ * c₃.subst (X * c₂)).subst (X * c₁) := by
  have h1 : HasSubst (X * c₁) := HasSubst.of_constantCoeff_zero' (by simp)
  have h2 : HasSubst (X * c₂) := HasSubst.of_constantCoeff_zero' (by simp)
  have hx : X * (c₁ * c₂.subst (X * c₁)) = (X * c₂).subst (X * c₁) := by
    rw [subst_mul h1, subst_X h1, mul_assoc]
  constructor
  · rw [hx, ← subst_comp_subst_apply h2 h1, mul_assoc, ← subst_mul h1]
  · rw [hx, ← subst_comp_subst_apply h2 h1, mul_assoc, ← subst_mul h1]

/-- Right inverse identity for a proper Riordan pair `(d, f)`. -/
theorem sum_riordanCoeff_mul_inv {d f : R⟦X⟧} (hd : IsUnit (constantCoeff d))
    (hf₀ : constantCoeff f = 0) (hf₁ : IsUnit (coeff 1 f)) (n k : ℕ) :
    let fInv : R⟦X⟧ := f.substInvOfIsUnit hf₁
    let dInv : R⟦X⟧ := (↑((isUnit_iff_constantCoeff.mpr hd).unit⁻¹) : R⟦X⟧).subst fInv
    ∑ j ∈ Finset.range (n + 1), riordanCoeff d f n j * riordanCoeff dInv fInv j k =
      if n = k then 1 else 0 := by
  intro fInv dInv
  have hf_sub : HasSubst f := HasSubst.of_constantCoeff_zero' hf₀
  have hfinv_sub : HasSubst fInv := HasSubst.substInvOfIsUnit f hf₁
  have hcomp_f : fInv.subst f = X := subst_substInvOfIsUnit_left f hf₀ hf₁
  have hcomp_d : d * dInv.subst f = 1 := by
    dsimp only [dInv]
    rw [subst_comp_subst_apply hfinv_sub hf_sub, hcomp_f, X_subst]
    exact (isUnit_iff_constantCoeff.mpr hd).mul_val_inv
  rw [sum_riordanCoeff_mul_riordanCoeff hf₀, hcomp_d, hcomp_f, riordanCoeff_one_X]

/-- Left inverse identity for a proper Riordan pair `(d, f)`. -/
theorem sum_riordanCoeff_inv_mul {d f : R⟦X⟧} (hd : IsUnit (constantCoeff d))
    (hf₀ : constantCoeff f = 0) (hf₁ : IsUnit (coeff 1 f)) (n k : ℕ) :
    let fInv : R⟦X⟧ := f.substInvOfIsUnit hf₁
    let dInv : R⟦X⟧ := (↑((isUnit_iff_constantCoeff.mpr hd).unit⁻¹) : R⟦X⟧).subst fInv
    ∑ j ∈ Finset.range (n + 1), riordanCoeff dInv fInv n j * riordanCoeff d f j k =
      if n = k then 1 else 0 := by
  intro fInv dInv
  have hfinv₀ : constantCoeff fInv = 0 := constantCoeff_substInvOfIsUnit f hf₁
  have hfinv_sub : HasSubst fInv := HasSubst.substInvOfIsUnit f hf₁
  have hcomp_f : f.subst fInv = X := subst_substInvOfIsUnit_right f hf₀ hf₁
  have hcomp_d : dInv * d.subst fInv = 1 := by
    dsimp only [dInv]
    rw [← subst_mul hfinv_sub, (isUnit_iff_constantCoeff.mpr hd).val_inv_mul, subst_one]
  rw [sum_riordanCoeff_mul_riordanCoeff hfinv₀, hcomp_d, hcomp_f, riordanCoeff_one_X]

/-- Bidirectional Riordan linear inversion for proper Riordan pairs `(d, f)`. -/
theorem riordanCoeff_inversion_iff {d f : R⟦X⟧} (hd : IsUnit (constantCoeff d))
    (hf₀ : constantCoeff f = 0) (hf₁ : IsUnit (coeff 1 f)) (x y : ℕ → R) :
    let fInv : R⟦X⟧ := f.substInvOfIsUnit hf₁
    let dInv : R⟦X⟧ := (↑((isUnit_iff_constantCoeff.mpr hd).unit⁻¹) : R⟦X⟧).subst fInv
    (∀ n, y n = ∑ k ∈ Finset.range (n + 1), riordanCoeff d f n k * x k) ↔
      (∀ n, x n = ∑ k ∈ Finset.range (n + 1), riordanCoeff dInv fInv n k * y k) := by
  intro fInv dInv
  let u := (isUnit_iff_constantCoeff.mpr hd).unit
  have hu : (u : R⟦X⟧) = d := IsUnit.unit_spec _
  have hf_sub : HasSubst f := HasSubst.of_constantCoeff_zero' hf₀
  have hfinv₀ : constantCoeff fInv = 0 := constantCoeff_substInvOfIsUnit f hf₁
  have hfinv_sub : HasSubst fInv := HasSubst.substInvOfIsUnit f hf₁
  have hmk : ∀ (a b : ℕ → R) (D F : R⟦X⟧), constantCoeff F = 0 →
      ((∀ n, b n = ∑ k ∈ Finset.range (n + 1), riordanCoeff D F n k * a k) ↔
        _root_.PowerSeries.mk b = D * (_root_.PowerSeries.mk a).subst F) := by
    intro a b D F hF
    rw [_root_.PowerSeries.ext_iff]
    exact forall_congr' fun n ↦ by rw [coeff_mk, sum_riordanCoeff_mul hF]
  rw [hmk x y d f hf₀, hmk y x dInv fInv hfinv₀]
  constructor <;> intro h
  · have h1 : (↑u⁻¹ : R⟦X⟧) * _root_.PowerSeries.mk y = (_root_.PowerSeries.mk x).subst f := by
      rw [h, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
    have h2 := congrArg (subst fInv) h1
    rw [subst_mul hfinv_sub, subst_comp_subst_apply hf_sub hfinv_sub,
      subst_substInvOfIsUnit_right f hf₀ hf₁, X_subst] at h2
    exact h2.symm
  · have h1 : d * (_root_.PowerSeries.mk x).subst f =
        d * (dInv.subst f * _root_.PowerSeries.subst f ((_root_.PowerSeries.mk y).subst fInv)) := by
      rw [h, subst_mul hf_sub]
    have hdinv_sub : dInv.subst f = (↑u⁻¹ : R⟦X⟧) := by
      dsimp only [dInv]
      rw [subst_comp_subst_apply hfinv_sub hf_sub, subst_substInvOfIsUnit_left f hf₀ hf₁, X_subst]
    rw [hdinv_sub, subst_comp_subst_apply hfinv_sub hf_sub,
      subst_substInvOfIsUnit_left f hf₀ hf₁, X_subst, ← mul_assoc, ← hu, Units.mul_inv,
      one_mul] at h1
    exact h1.symm

private lemma X_mul_shiftX_substInvOfIsUnit {c : R⟦X⟧} (hc1 : IsUnit (coeff 1 (X * c))) :
    X * shiftX ((X * c).substInvOfIsUnit hc1) = (X * c).substInvOfIsUnit hc1 :=
  X_mul_shiftX_of_constantCoeff_eq_zero (constantCoeff_substInvOfIsUnit _ _)

/-- Right inverse identity for a proper parameterized Riordan pair `(b, c)`. -/
theorem sum_riordanEntry_mul_inv {b c : R⟦X⟧} (hb : IsUnit (constantCoeff b))
    (hc : IsUnit (constantCoeff c)) (n k : ℕ) :
    let hc1 : IsUnit (coeff 1 (X * c)) := by simpa using hc
    let cInv : R⟦X⟧ := shiftX ((X * c).substInvOfIsUnit hc1)
    let bInv : R⟦X⟧ := (↑((isUnit_iff_constantCoeff.mpr hb).unit⁻¹) : R⟦X⟧).subst (X * cInv)
    ∑ j ∈ Finset.range (n + 1), riordanEntry b c n j * riordanEntry bInv cInv j k =
      if n = k then 1 else 0 := by
  intro hc1 cInv bInv; dsimp only [bInv, cInv]
  simpa only [riordanEntry_eq_riordanCoeff, X_mul_shiftX_substInvOfIsUnit hc1] using
    sum_riordanCoeff_mul_inv (d := b) (f := X * c) hb (by simp) hc1 n k

/-- Left inverse identity for a proper parameterized Riordan pair `(b, c)`. -/
theorem sum_riordanEntry_inv_mul {b c : R⟦X⟧} (hb : IsUnit (constantCoeff b))
    (hc : IsUnit (constantCoeff c)) (n k : ℕ) :
    let hc1 : IsUnit (coeff 1 (X * c)) := by simpa using hc
    let cInv : R⟦X⟧ := shiftX ((X * c).substInvOfIsUnit hc1)
    let bInv : R⟦X⟧ := (↑((isUnit_iff_constantCoeff.mpr hb).unit⁻¹) : R⟦X⟧).subst (X * cInv)
    ∑ j ∈ Finset.range (n + 1), riordanEntry bInv cInv n j * riordanEntry b c j k =
      if n = k then 1 else 0 := by
  intro hc1 cInv bInv; dsimp only [bInv, cInv]
  simpa only [riordanEntry_eq_riordanCoeff, X_mul_shiftX_substInvOfIsUnit hc1] using
    sum_riordanCoeff_inv_mul (d := b) (f := X * c) hb (by simp) hc1 n k

/-- Bidirectional Riordan linear inversion for proper parameterized Riordan pairs `(b, c)`. -/
theorem riordanEntry_inversion_iff {b c : R⟦X⟧} (hb : IsUnit (constantCoeff b))
    (hc : IsUnit (constantCoeff c)) (x y : ℕ → R) :
    let hc1 : IsUnit (coeff 1 (X * c)) := by simpa using hc
    let cInv : R⟦X⟧ := shiftX ((X * c).substInvOfIsUnit hc1)
    let bInv : R⟦X⟧ := (↑((isUnit_iff_constantCoeff.mpr hb).unit⁻¹) : R⟦X⟧).subst (X * cInv)
    (∀ n, y n = ∑ k ∈ Finset.range (n + 1), riordanEntry b c n k * x k) ↔
      (∀ n, x n = ∑ k ∈ Finset.range (n + 1), riordanEntry bInv cInv n k * y k) := by
  intro hc1 cInv bInv; dsimp only [bInv, cInv]
  simpa only [riordanEntry_eq_riordanCoeff, X_mul_shiftX_substInvOfIsUnit hc1] using
    riordanCoeff_inversion_iff (d := b) (f := X * c) hb (by simp) hc1 x y

end RiordanGroup

/-! ### Classical Stirling and Lah Riordan arrays and exponential generating action -/

section StirlingAndLah

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma constantCoeff_neg_log_subst_neg_X :
    constantCoeff (-(_root_.PowerSeries.log R).subst (-X : R⟦X⟧)) = 0 := by
  have h0 : MvPowerSeries.constantCoeff (-X : R⟦X⟧) = 0 := by
    rw [← constantCoeff_eq, map_neg, constantCoeff_X, neg_zero]
  rw [map_neg, constantCoeff_eq, constantCoeff_subst_eq_zero h0 _ constantCoeff_log, neg_zero]

/-- **Unsigned Stirling numbers of the first kind** as a Riordan array:
`riordanEntry 1 (shiftX (-(log R).subst (-X))) n k = (k! / n!) * [n, k]`. -/
theorem riordanEntry_one_shiftX_neg_log_subst_neg_X (n k : ℕ) :
    riordanEntry 1 (shiftX (-(_root_.PowerSeries.log R).subst (-X))) n k =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ) * (Nat.stirlingFirst n k : ℚ)) := by
  have hneg : (-X : R⟦X⟧) = (-1 : R) • X := by rw [neg_one_smul]
  have hf : X * shiftX (-(_root_.PowerSeries.log R).subst (-X : R⟦X⟧)) =
      -rescale (-1 : R) (_root_.PowerSeries.log R) := by
    rw [X_mul_shiftX_of_constantCoeff_eq_zero constantCoeff_neg_log_subst_neg_X, hneg,
      ← rescale_eq_subst]
  rw [riordanEntry_eq, hf, one_mul, neg_pow, ← map_pow (rescale (-1 : R)),
    log_pow_eq_factorial_smul_stirlingFirstPow, smul_eq_C_mul,
    map_mul (rescale (-1 : R))]
  have hpow : ((-1 : R⟦X⟧) ^ k) = C ((-1 : R) ^ k) := by
    rw [← map_one C, ← map_neg, ← map_pow]
  have hCfac : rescale (-1 : R) (C (k.factorial : R)) = C (k.factorial : R) := by
    rw [map_natCast (C : R →+* R⟦X⟧), map_natCast, ← map_natCast (C : R →+* R⟦X⟧)]
  rw [hpow, hCfac, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_stirlingFirstPow]
  have hr : ((-1 : R) ^ k * ((k.factorial : R) *
      ((-1 : R) ^ n * algebraMap ℚ R ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ))))) =
      algebraMap ℚ R (((-1 : ℚ) ^ k * (-1 : ℚ) ^ n) * (k.factorial : ℚ) *
        ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ))) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hr]
  refine congrArg (algebraMap ℚ R) ?_
  by_cases hkn : k ≤ n
  · rw [Nat.signedStirlingFirst_def]
    push_cast
    have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k) = 1 := by
      rw [← pow_add, ← pow_add, show k + n + (n - k) = 2 * n by omega, pow_mul]
      norm_num
    linear_combination (k.factorial : ℚ) * ((Nat.stirlingFirst n k : ℚ) / (n.factorial : ℚ)) *
      hsign
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.signedStirlingFirst_eq_zero_of_lt hlt, Nat.stirlingFirst_eq_zero_of_lt hlt]
    simp

/-- **Signed Stirling numbers of the first kind** as a Riordan array:
`riordanEntry 1 (shiftX (log R)) n k = (k! / n!) * s(n, k)`. -/
theorem riordanEntry_one_shiftX_log (n k : ℕ) :
    riordanEntry 1 (shiftX (_root_.PowerSeries.log R)) n k =
      algebraMap ℚ R
        ((k.factorial : ℚ) / (n.factorial : ℚ) * (Nat.signedStirlingFirst n k : ℚ)) := by
  rw [riordanEntry_eq, X_mul_shiftX_of_constantCoeff_eq_zero constantCoeff_log, one_mul,
    log_pow_eq_factorial_smul_stirlingFirstPow, coeff_smul, coeff_stirlingFirstPow, smul_eq_mul,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  ring

/-- **Stirling numbers of the second kind** as a Riordan array:
`riordanEntry 1 (shiftX (exp R - 1)) n k = (k! / n!) * {n, k}`. -/
theorem riordanEntry_one_shiftX_exp_sub_one (n k : ℕ) :
    riordanEntry 1 (shiftX (_root_.PowerSeries.exp R - 1)) n k =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ)) := by
  have hconst : constantCoeff (_root_.PowerSeries.exp R - 1) = 0 := by simp
  rw [riordanEntry_eq, X_mul_shiftX_of_constantCoeff_eq_zero hconst, one_mul,
    exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, coeff_stirlingSecondPow,
    smul_eq_mul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  ring

/-- **Classical unsigned Lah numbers** as a Riordan array:
`riordanEntry (1 : R⟦X⟧) (invOneSubPow R 1).val n k = (k! / n!) * L(n, k)`. -/
theorem riordanEntry_one_invOneSubPow_one (n k : ℕ) :
    riordanEntry (1 : R⟦X⟧) (invOneSubPow R 1).val n k =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ) * (Nat.lahNumber n k : ℚ)) := by
  cases k with
  | zero =>
    rw [riordanEntry_zero_right]
    cases n with
    | zero => simp
    | succ m => simp [Nat.lahNumber_succ_zero]
  | succ j =>
    by_cases hkn : j + 1 ≤ n
    · have hpow : (invOneSubPow R 1).val ^ (j + 1) = (invOneSubPow R (j + 1)).val := by
        rw [← Units.val_pow_eq_pow_val, invOneSubPow_eq_inv_one_sub_pow, pow_one,
          ← invOneSubPow_eq_inv_one_sub_pow]
      rw [riordanEntry_of_le _ _ hkn, one_mul, hpow, invOneSubPow_val_succ_eq_mk_add_choose,
        coeff_mk, show j + (n - (j + 1)) = n - 1 by omega, ← map_natCast (algebraMap ℚ R)]
      refine congrArg (algebraMap ℚ R) ?_
      have hfac := Nat.factorial_mul_lahNumber (by omega : 1 ≤ n) (by omega : 1 ≤ j + 1)
      have hfac_q : ((j + 1).factorial : ℚ) * (Nat.lahNumber n (j + 1) : ℚ) =
          (n.factorial : ℚ) * ((n - 1).choose j : ℚ) := by
        simpa [Nat.add_sub_cancel] using congrArg (Nat.cast : ℕ → ℚ) hfac
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn0]
      linarith
    · have hlt : n < j + 1 := Nat.lt_of_not_ge hkn
      rw [riordanEntry_eq_zero_of_lt _ _ hlt, Nat.lahNumber_eq_zero_of_lt hlt]
      simp

/-- Exponential generating series action for `riordanCoeff`. -/
theorem factorial_mul_coeff_mul_subst_egf {d f : R⟦X⟧} (hf : constantCoeff f = 0) (a : ℕ → R)
    (n : ℕ) :
    (n.factorial : R) * coeff n (d * (egf a).subst f) =
      ∑ k ∈ Finset.range (n + 1),
        (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          riordanCoeff d f n k * a k := by
  rw [← sum_riordanCoeff_mul_coeff hf (egf a) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_egf]
  ring

/-- Exponential generating series action for `riordanEntry`. -/
theorem factorial_mul_coeff_mul_subst_egf_entry (b c : R⟦X⟧) (a : ℕ → R) (n : ℕ) :
    (n.factorial : R) * coeff n (b * (egf a).subst (X * c)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) * riordanEntry b c n k *
          a k := by
  simpa only [riordanEntry_eq_riordanCoeff] using
    factorial_mul_coeff_mul_subst_egf (d := b) (f := X * c) (by simp) a n

private lemma egf_riordan_simplify {c : R⟦X⟧} {n : ℕ} (a : ℕ → R) (m : ℕ → ℕ → ℚ)
    (hm : ∀ k, riordanEntry (1 : R⟦X⟧) c n k =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ) * m n k)) :
    (n.factorial : R) * coeff n ((egf a).subst (X * c)) =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (m n k) * a k := by
  have h := factorial_mul_coeff_mul_subst_egf_entry (1 : R⟦X⟧) c a n
  rw [one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hm k]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) *
      ((k.factorial : ℚ) / (n.factorial : ℚ) * m n k) = m n k := by
    field_simp [hk0, hn0]
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, ← map_mul, hq]

/-- Exponential generating transform for Stirling numbers of the second kind. -/
theorem sum_stirlingSecond_mul_eq_factorial_coeff_egf_subst (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * a k =
      (n.factorial : R) * coeff n ((egf a).subst (exp R - 1)) := by
  have hc : X * shiftX (exp R - 1) = exp R - 1 :=
    X_mul_shiftX_of_constantCoeff_eq_zero (by simp)
  simpa only [hc, map_natCast] using
    (egf_riordan_simplify (c := shiftX (exp R - 1)) a
      (fun n k ↦ (Nat.stirlingSecond n k : ℚ))
      (fun k ↦ riordanEntry_one_shiftX_exp_sub_one n k)).symm

/-- Exponential generating transform for signed Stirling numbers of the first kind. -/
theorem sum_signedStirlingFirst_mul_eq_factorial_coeff_egf_subst (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : R) * a k =
      (n.factorial : R) * coeff n ((egf a).subst (log R)) := by
  have hc : X * shiftX (log R) = log R :=
    X_mul_shiftX_of_constantCoeff_eq_zero constantCoeff_log
  simpa only [hc, map_intCast] using
    (egf_riordan_simplify (c := shiftX (log R)) a
      (fun n k ↦ (Nat.signedStirlingFirst n k : ℚ))
      (fun k ↦ riordanEntry_one_shiftX_log n k)).symm

/-- Exponential generating transform for unsigned Stirling numbers of the first kind. -/
theorem sum_stirlingFirst_mul_eq_factorial_coeff_egf_subst (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : R) * a k =
      (n.factorial : R) * coeff n ((egf a).subst (-(log R).subst (-X : R⟦X⟧))) := by
  have hc : X * shiftX (-(log R).subst (-X : R⟦X⟧)) = -(log R).subst (-X : R⟦X⟧) :=
    X_mul_shiftX_of_constantCoeff_eq_zero constantCoeff_neg_log_subst_neg_X
  simpa only [hc, map_natCast] using
    (egf_riordan_simplify (c := shiftX (-(log R).subst (-X : R⟦X⟧))) a
      (fun n k ↦ (Nat.stirlingFirst n k : ℚ))
      (fun k ↦ riordanEntry_one_shiftX_neg_log_subst_neg_X n k)).symm

/-- Exponential generating transform for unsigned Lah numbers. -/
theorem sum_lahNumber_mul_eq_factorial_coeff_egf_subst (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) * a k =
      (n.factorial : R) * coeff n ((egf a).subst (X * (invOneSubPow R 1).val)) := by
  simpa only [map_natCast] using
    (egf_riordan_simplify (c := (invOneSubPow R 1).val) a
      (fun n k ↦ (Nat.lahNumber n k : ℚ))
      (fun k ↦ riordanEntry_one_invOneSubPow_one n k)).symm

/-- Riordan group inversion between `(1, shiftX (exp R - 1))` and `(1, shiftX (log R))`. -/
theorem shiftX_exp_sub_one_mul_shiftX_log_subst :
    shiftX (exp R - 1) * (shiftX (log R)).subst (X * shiftX (exp R - 1)) = 1 := by
  refine X_mul_cancel ?_
  have hc1 : X * shiftX (exp R - 1) = exp R - 1 :=
    X_mul_shiftX_of_constantCoeff_eq_zero (by simp)
  have hc2 : X * shiftX (log R) = log R :=
    X_mul_shiftX_of_constantCoeff_eq_zero constantCoeff_log
  have hsub : (X * shiftX (log R)).subst (exp R - 1) =
      (exp R - 1) * (shiftX (log R)).subst (exp R - 1) := by
    rw [subst_mul HasSubst.exp_sub_one, subst_X HasSubst.exp_sub_one]
  calc
    X * (shiftX (exp R - 1) * (shiftX (log R)).subst (X * shiftX (exp R - 1)))
        = (exp R - 1) * (shiftX (log R)).subst (exp R - 1) := by rw [← mul_assoc, hc1]
    _ = (X * shiftX (log R)).subst (exp R - 1) := hsub.symm
    _ = X := by rw [hc2, subst_log_exp_sub_one R]
    _ = X * 1 := (mul_one X).symm

/-- Reverse Riordan group inversion between `(1, shiftX (log R))` and `(1, shiftX (exp R - 1))`. -/
theorem shiftX_log_mul_shiftX_exp_sub_one_subst :
    shiftX (log R) * (shiftX (exp R - 1)).subst (X * shiftX (log R)) = 1 := by
  refine X_mul_cancel ?_
  have hc1 : X * shiftX (log R) = log R :=
    X_mul_shiftX_of_constantCoeff_eq_zero constantCoeff_log
  have hc2 : X * shiftX (exp R - 1) = exp R - 1 :=
    X_mul_shiftX_of_constantCoeff_eq_zero (by simp)
  have hsub : (X * shiftX (exp R - 1)).subst (log R) =
      (log R) * (shiftX (exp R - 1)).subst (log R) := by
    rw [subst_mul HasSubst.log, subst_X HasSubst.log]
  calc
    X * (shiftX (log R) * (shiftX (exp R - 1)).subst (X * shiftX (log R)))
        = log R * (shiftX (exp R - 1)).subst (log R) := by rw [← mul_assoc, hc1]
    _ = (X * shiftX (exp R - 1)).subst (log R) := hsub.symm
    _ = X := by
          rw [hc2, subst_sub HasSubst.log, subst_exp_log R,
            ← coe_substAlgHom HasSubst.log (R := R), map_one, add_sub_cancel_left]
    _ = X * 1 := (mul_one X).symm

/-- Riordan group product of the unsigned Stirling first-kind step series and the Stirling
second-kind step series yields `(invOneSubPow R 1).val` (the Lah array step series). -/
theorem shiftX_neg_log_subst_neg_X_mul_shiftX_exp_sub_one_subst :
    shiftX (-(log R).subst (-X)) *
        (shiftX (exp R - 1)).subst (X * shiftX (-(log R).subst (-X))) =
      (invOneSubPow R 1).val := by
  refine X_mul_cancel ?_
  let f : R⟦X⟧ := -(log R).subst (-X : R⟦X⟧)
  have hf0 : constantCoeff f = 0 := constantCoeff_neg_log_subst_neg_X
  have hf_sub : HasSubst f := HasSubst.of_constantCoeff_zero' hf0
  have hneg_sub : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hmul : (exp R).subst (-(log R)) * (1 + X) = 1 := by
    have hconst : constantCoeff (-(log R) : R⟦X⟧) = 0 := by simp
    have hcc : constantCoeff ((exp R).subst (-(log R)) * (1 + X)) = 1 := by
      rw [map_mul, constantCoeff_subst_exp hconst]
      simp
    refine (logOf_inj hcc constantCoeff_one).mp ?_
    rw [logOf_mul (constantCoeff_subst_exp hconst) (by simp), logOf_subst_exp hconst,
      logOf_one_add_X, logOf_one, neg_add_cancel]
  have hmul_neg : (exp R).subst f * (1 - X) = 1 := by
    have hsub := congrArg (subst (-X : R⟦X⟧)) hmul
    have h1x : (1 + X : R⟦X⟧).subst (-X : R⟦X⟧) = 1 - X := by
      rw [subst_add hneg_sub, ← coe_substAlgHom hneg_sub, map_one, coe_substAlgHom,
        subst_X hneg_sub, sub_eq_add_neg]
    have hone : (1 : R⟦X⟧).subst (-X : R⟦X⟧) = 1 := by
      rw [← coe_substAlgHom hneg_sub, map_one]
    rw [subst_mul hneg_sub, subst_comp_subst_apply HasSubst.log.neg hneg_sub,
      ← coe_substAlgHom hneg_sub, map_neg, coe_substAlgHom, h1x, hone] at hsub
    exact hsub
  have h1 : (1 - X : R⟦X⟧) * (invOneSubPow R 1).val = 1 := by
    simpa only [invOneSubPow_inv_eq_one_sub_pow, pow_one] using (invOneSubPow R 1).inv_val
  have hexp_f : (exp R).subst f = (invOneSubPow R 1).val := by
    calc
      (exp R).subst f = (exp R).subst f * ((1 - X) * (invOneSubPow R 1).val) := by
            rw [h1, mul_one]
      _ = ((exp R).subst f * (1 - X)) * (invOneSubPow R 1).val := by rw [mul_assoc]
      _ = (invOneSubPow R 1).val := by rw [hmul_neg, one_mul]
  have hX_inv : X * (invOneSubPow R 1).val = (invOneSubPow R 1).val - 1 := by
    rw [sub_mul, one_mul] at h1
    linear_combination -h1
  have hc1 : X * shiftX f = f := X_mul_shiftX_of_constantCoeff_eq_zero hf0
  have hc2 : X * shiftX (exp R - 1) = exp R - 1 :=
    X_mul_shiftX_of_constantCoeff_eq_zero (by simp)
  have hsub : (X * shiftX (exp R - 1)).subst f =
      f * (shiftX (exp R - 1)).subst f := by
    rw [subst_mul hf_sub, subst_X hf_sub]
  calc
    X * (shiftX f * (shiftX (exp R - 1)).subst (X * shiftX f))
        = f * (shiftX (exp R - 1)).subst f := by rw [← mul_assoc, hc1]
    _ = (X * shiftX (exp R - 1)).subst f := hsub.symm
    _ = (exp R).subst f - 1 := by
          rw [hc2, subst_sub hf_sub, ← coe_substAlgHom hf_sub, map_one]
    _ = X * (invOneSubPow R 1).val := by rw [hexp_f, hX_inv]

end StirlingAndLah

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness on `ℚ⟦X⟧`: exhibits concrete off-diagonal nonzero Riordan entries, the
Fundamental Theorem of Riordan Arrays against `exp ℚ`, and the Riordan group product of the
unsigned Stirling first-kind and second-kind arrays producing the Lah array. -/
private theorem exists_riordanEntry_witness :
    Nontrivial ℚ⟦X⟧ ∧
      ∃ b₁ c₁ b₂ c₂ g : ℚ⟦X⟧,
        riordanEntry b₁ c₁ 3 2 = 1 ∧
        riordanEntry b₂ c₂ 3 2 = 1 ∧
        (∀ n, ∑ k ∈ Finset.range (n + 1), riordanEntry b₁ c₁ n k * coeff k g =
          coeff n (b₁ * g.subst (X * c₁))) ∧
        (∀ n k, ∑ j ∈ Finset.range (n + 1), riordanEntry b₁ c₁ n j * riordanEntry b₂ c₂ j k =
          riordanEntry (b₁ * b₂.subst (X * c₁)) (c₁ * c₂.subst (X * c₁)) n k) ∧
        riordanEntry (b₁ * b₂.subst (X * c₁)) (c₁ * c₂.subst (X * c₁)) 3 2 = 2 := by
  let b₁ : ℚ⟦X⟧ := 1
  let c₁ : ℚ⟦X⟧ := shiftX (-(_root_.PowerSeries.log ℚ).subst (-X))
  let b₂ : ℚ⟦X⟧ := 1
  let c₂ : ℚ⟦X⟧ := shiftX (_root_.PowerSeries.exp ℚ - 1)
  let g : ℚ⟦X⟧ := _root_.PowerSeries.exp ℚ
  refine ⟨inferInstance, b₁, c₁, b₂, c₂, g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [riordanEntry_one_shiftX_neg_log_subst_neg_X]
    simp [Nat.stirlingFirst]
    norm_num
  · rw [riordanEntry_one_shiftX_exp_sub_one]
    simp [Nat.stirlingSecond]
    norm_num
  · exact fun n ↦ sum_riordanEntry_mul_coeff b₁ c₁ g n
  · exact fun n k ↦ sum_riordanEntry_mul_riordanEntry b₁ c₁ b₂ c₂ n k
  · have hprod_b : b₁ * b₂.subst (X * c₁) = 1 := by
      have hs : HasSubst (X * c₁) := HasSubst.of_constantCoeff_zero' (by simp)
      dsimp only [b₁, b₂]
      rw [one_mul, ← coe_substAlgHom hs, map_one]
    have hprod_c : c₁ * c₂.subst (X * c₁) = (invOneSubPow ℚ 1).val := by
      dsimp only [c₁, c₂]
      exact shiftX_neg_log_subst_neg_X_mul_shiftX_exp_sub_one_subst
    rw [hprod_b, hprod_c, riordanEntry_one_invOneSubPow_one,
      Nat.lahNumber_succ_succ, Nat.lahNumber_self, Nat.lahNumber_succ_one]
    norm_num

end Witness

end PaperLib.PowerSeries
